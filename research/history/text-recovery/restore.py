#!/usr/bin/env python3
"""Recover exact historic paper text into a NEW output directory only."""
from pathlib import Path
import argparse, hashlib, json, subprocess, lzma
p=argparse.ArgumentParser();p.add_argument('--release-root',required=True);p.add_argument('--output',required=True);args=p.parse_args()
A=Path(__file__).resolve().parent;R=Path(args.release_root).resolve();O=Path(args.output).resolve()
if O==R or R in O.parents or O==A or A in O.parents:raise SystemExit('output must be independent of release/payload trees')
# Validate all manifest paths before creating the output directory.
import re

def contained(base, relative):
    path = Path(relative)
    if path.is_absolute() or '..' in path.parts:
        raise SystemExit('manifest path must be repository-relative')
    resolved = (base / path).resolve()
    if not resolved.is_relative_to(base):
        raise SystemExit('manifest path escapes its input root')
    return resolved

def valid_hash(value):
    if not isinstance(value, str) or re.fullmatch(r'[0-9a-f]{64}', value) is None:
        raise SystemExit('invalid SHA256 identifier')

m=json.loads((A/'manifest.json').read_text())
if m.get('schema') != 'q2-paper-text-recovery-v1':
    raise SystemExit('unsupported manifest schema')
contained(A, m['payload_archive']['path'])
valid_hash(m['payload_archive']['sha256'])
for h, relative in m['anchors'].items():
    valid_hash(h)
    contained(R, relative)
seen = set()
for row in m['objects']:
    valid_hash(row['sha256'])
    if row['sha256'] in seen:
        raise SystemExit('duplicate recovery object')
    seen.add(row['sha256'])
    if row['suffix'] not in {'.tex', '.md', '.txt'}:
        raise SystemExit('unsupported recovery suffix')
    if row['kind'] not in {'full_text', 'line_delta', 'reverse_existing_patch'}:
        raise SystemExit('unsupported recovery operation')
    if row['kind'] != 'full_text':
        valid_hash(row['base_sha256'])
    if row['kind'] == 'reverse_existing_patch':
        contained(R, row['patch'])
        valid_hash(row['patch_sha256'])
O.mkdir(parents=True,exist_ok=False)
data={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
packed=(A/m['payload_archive']['path']).read_bytes();assert sha(packed)==m['payload_archive']['sha256'];payloads=json.loads(lzma.decompress(packed))
for h,rel in m['anchors'].items():
 raw=(R/rel).read_bytes();assert sha(raw)==h,(rel,'anchor mismatch');data[h]=raw
for row in m['objects']:
 h=row['sha256'];target=O/(h+row['suffix'])
 if row['kind']=='full_text':target.write_bytes(payloads[h].encode())
 elif row['kind']=='line_delta':
  lines=data[row['base_sha256']].decode().splitlines(True);parts=[]
  for op in payloads[h]:
   if 'copy' in op:
    i,j=op['copy'];assert 0<=i<=j<=len(lines);parts.append(''.join(lines[i:j]))
   else:parts.append(op['text'])
  target.write_bytes(''.join(parts).encode())
 else:
  assert row['kind']=='reverse_existing_patch'
  target.write_bytes(data[row['base_sha256']]);raw=(R/row['patch']).read_bytes();assert sha(raw)==row['patch_sha256']
  raw=('\n'.join(s for s in raw.decode().splitlines() if s!='')+'\n').encode()
  result=subprocess.run(['patch','--batch','--fuzz=0','--reverse',str(target)],input=raw,capture_output=True,cwd=O)
  checks.append({'sha256':h,'exit_code':result.returncode,'stdout':result.stdout.decode(),'stderr':result.stderr.decode()});assert result.returncode==0,(h,result.stdout,result.stderr)
 raw=target.read_bytes();assert sha(raw)==h,(h,'restored SHA mismatch');assert len(raw)==row['bytes'];data[h]=raw
receipt={'anchors_checked':len(m['anchors']),'objects_restored':len(m['objects']),'all_sha256_match':True,'patch_checks':checks}
(O/'RESTORE_VERIFICATION.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n');print(json.dumps({k:v for k,v in receipt.items() if k!='patch_checks'}))
