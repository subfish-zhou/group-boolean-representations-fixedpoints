#!/usr/bin/env python3
"""Build three actual PDFs; check logs, extract text, and record results.
No Lean commands, network, or source audit writes are performed.
"""
from pathlib import Path
import subprocess, json, re, hashlib, shutil
OUT=Path(__file__).resolve().parent
BUILD=OUT/'build'; BUILD.mkdir(exist_ok=True)
records=[]
subprocess.run(['python3','assemble_sources.py'],cwd=OUT,check=True)
for name,source in [('P1','../core/P1.tex'),('P5b','../core/P5b.tex'),('report','report.tex')]:
 log=''
 for run in range(1,5):
  cmd=['xelatex','-interaction=nonstopmode','-halt-on-error','-output-directory=build',source]
  with (BUILD/f'{name}-pass{run}.log').open('w') as f:
   p=subprocess.run(cmd,cwd=OUT,stdout=f,stderr=subprocess.STDOUT)
  records.append({'target':name,'pass':run,'command':cmd,'exit_code':p.returncode})
  if p.returncode: raise SystemExit(f'{name} compilation failed; read build log')
  log=(BUILD/f'{name}.log').read_text(errors='replace')
  if run>=2 and not re.search(r'Rerun|Label\(s\) may have changed|undefined',log):break
 warnings=[l for l in log.splitlines() if any(x in l for x in ['Missing character:','Overfull \\hbox','undefined','LaTeX Warning:','Package hyperref Warning:'])]
 if warnings:
  print(name,'remaining warnings:',warnings)
  raise SystemExit('Unresolved PDF warnings')
 info=subprocess.run(['pdfinfo',str(BUILD/f'{name}.pdf')],capture_output=True,text=True,check=True).stdout
 (BUILD/f'{name}-pdfinfo.txt').write_text(info)
 subprocess.run(['pdftotext','-layout',str(BUILD/f'{name}.pdf'),str(BUILD/f'{name}.txt')],check=True)
 page_match=re.search(r'^Pages:\s+(\d+)',info,re.M)
 assert page_match is not None
 records.append({'target':name,'pages':int(page_match[1]),'sha256':hashlib.sha256((BUILD/f'{name}.pdf').read_bytes()).hexdigest(),'warnings':warnings})
shutil.copyfile(BUILD/'report.pdf',OUT/'report.pdf')
text=(BUILD/'report.txt').read_text()
checks={
 'route_ids':sorted(set(re.findall(r'R(?:0[1-9]|1[0-9]|2[0-8])(?=：)',text))),
 'note_ids':sorted(set(re.findall(r'A(?:0[1-9]|1[0-9]|2[0-3])(?=：)',text))),
 'no_literal_unresolved_marks':'??' not in text,
 'p1_title_present':'Cao–Hsiung' in text or 'Cao--Hsiung' in text,
 'noncoprime_present':'非互素阿贝尔仿射相对三色' in text,
 'baseline_verification_visible':'工程核验状态' in text and '45' in text and '1181' in text,
 'trust_boundary_visible':'HB' in text and 'DVS' in text and '未闭' in text,
 'extra_source_selection_visible':'主研究域之外的补充来源' in text,
 'extra_topics_complete':all('X'+str(i).zfill(2) in text for i in range(1,12)),
 'no_old_build_dependencies':'../audits/' not in text and '等待父级最后更新' not in text,
 'nul_absent':'\x00' not in text,
 'replacement_char_absent':'\ufffd' not in text,
}
checks['route_count_ok']=len(checks['route_ids'])==28
checks['note_count_ok']=len(checks['note_ids'])==23
result={'builds':records,'text_checks':checks,'scope':'PDF artifact verification only; no new mathematical or Lean acceptance','visual_review':'pending parent'}
(BUILD/'BUILD_VERIFICATION.json').write_text(json.dumps(result,ensure_ascii=False,indent=2))
print(json.dumps(result,ensure_ascii=False,indent=2))
if not all(v for v in checks.values() if isinstance(v,bool)):raise SystemExit('Text validation failure; inspect actual extracted text')
