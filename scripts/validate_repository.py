#!/usr/bin/env python3
"""Check the curated source tree; never print matched credential values."""
from pathlib import Path
from urllib.parse import unquote
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SECRET_RULES = {
    'secret-private-key': re.compile(r'-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----'),
    'secret-github-token': re.compile(r'(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,})'),
    'secret-provider-token': re.compile(r'\bsk-(?:proj-)?[A-Za-z0-9_-]{32,}'),
    'secret-aws-key': re.compile(r'\bAKIA[A-Z0-9]{16}\b'),
    'secret-url-password': re.compile(r'https?://[^\s/:]+:[^\s/@]{8,}@'),
}
GENERATED_SUFFIXES = {'.olean', '.ilean', '.pyc', '.aux', '.toc', '.synctex', '.o'}
SENSITIVE_NAMES = {'.env', '.git-credentials', 'id_rsa', 'id_ed25519'}


def source_paths(root):
    if (root / '.git').exists():
        result = subprocess.run(['git', 'ls-files', '-z'], cwd=root, check=True, capture_output=True)
        return sorted(x.decode() for x in result.stdout.split(b'\0') if x)
    paths = []
    for base, directories, names in os.walk(root, followlinks=False):
        directories[:] = [x for x in directories if x not in ['.git', '.lake', '__pycache__', 'build']]
        for name in names:
            if name == 'report.pdf':
                continue
            paths.append(str((Path(base) / name).relative_to(root)))
    return sorted(paths)


def inspect_files(root, paths):
    root = root.resolve()
    listed = {str(Path(x)) for x in paths}
    review_path = 'provenance/REVIEWED_BINARY_PAYLOADS.json'
    reviewed = {}
    if review_path in listed and (root / review_path).is_file():
        reviewed = json.loads((root / review_path).read_text()).get('files', {})
    findings = []
    for relative in paths:
        path = root / relative
        def issue(rule, **metadata):
            findings.append({'path': relative, 'rule': rule, **metadata})
        if any(part in ['.lake', '__pycache__', '.git'] for part in Path(relative).parts) or path.suffix in GENERATED_SUFFIXES:
            issue('generated-file')
            continue
        if path.name in SENSITIVE_NAMES or path.suffix in {'.pem', '.key'}:
            issue('sensitive-filename')
            continue
        if path.is_symlink():
            issue('symlink-not-portable')
            continue
        if not path.is_file():
            issue('missing-tracked-file')
            continue
        if path.stat().st_size > 20_000_000:
            issue('large-file-review-required', bytes=path.stat().st_size)
        data = path.read_bytes()
        if relative in reviewed:
            # This is a pin to prior plaintext review, not approval by suffix.
            if path.suffix not in {'.xz', '.gz'}:
                issue('reviewed-binary-suffix-not-allowed')
            elif hashlib.sha256(data).hexdigest() != reviewed[relative]['sha256']:
                issue('reviewed-binary-hash-mismatch')
            continue
        if b'\x00' in data:
            if path.suffix not in {'.png', '.jpg', '.jpeg', '.webp', '.woff2'}:
                issue('binary-file-review-required')
            continue
        try:
            text = data.decode('utf-8')
        except UnicodeDecodeError:
            issue('non-utf8-review-required')
            continue
        for rule, pattern in SECRET_RULES.items():
            if pattern.search(text):
                issue(rule)
        if path.suffix in {'.py', '.sh', '.yml', '.yaml'} and re.search(r'/(?:home/azureuser|dev/shm/q2)[^\s]*', text):
            issue('machine-bound-executable-path')
        if path.suffix == '.md':
            prose = re.sub(r'```.*?```', '', text, flags=re.S)
            # TeX group indices followed by factors are not Markdown links.
            prose = re.sub(r'\\\[.*?\\\]|\\\(.*?\\\)', '', prose, flags=re.S)
            for link in re.findall(r'\[[^\]]*\]\(([^\s)]+)(?:\s+"[^"]*")?\)', prose):
                if re.match(r'^(?:https?://|mailto:|#)', link):
                    continue
                target = unquote(link.split('#', 1)[0])
                if not target:
                    continue
                resolved = (path.parent / target).resolve()
                if not resolved.is_relative_to(root):
                    issue('escaping-link')
                elif not resolved.exists():
                    issue('missing-link', target=target)
                elif resolved.is_file() and str(resolved.relative_to(root)) not in listed:
                    issue('unlisted-link-target', target=target)
                elif resolved.is_dir() and not any(name.startswith(str(resolved.relative_to(root)).rstrip('.') + '/') for name in listed):
                    if resolved != root:
                        issue('unlisted-link-directory', target=target)
    return findings


def check_baseline(root):
    pins = json.loads((root / 'verification/baseline/source-pins.json').read_text())
    findings = []
    for relative, expected in pins.items():
        path = root / relative
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            findings.append({'path': relative, 'rule': 'baseline-source-mismatch'})
    return findings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline', action='store_true', help='For the migration checkpoint only: require original accepted Lean bytes.')
    args = parser.parse_args()
    paths = source_paths(ROOT)
    findings = inspect_files(ROOT, paths)
    if args.baseline:
        findings += check_baseline(ROOT)
    required = ['README.md', 'START_HERE.md', 'AGENTS.md', 'research/STATUS.md',
                'research/SOURCES.md', 'research/SOURCE_SELECTION.json',
                'Lean/lean-toolchain', 'Lean/lake-manifest.json',
                'Lean/scripts/verify_closeout.py', 'papers/core/P1.tex',
                'papers/core/P5b.tex', 'papers/report/build_report.py']
    for relative in required:
        if not (ROOT / relative).is_file() or relative not in paths:
            findings.append({'path': relative, 'rule': 'missing-handoff-entry'})
    print(json.dumps({'files_checked': len(paths), 'findings': findings}, ensure_ascii=False, indent=2))
    return 1 if findings else 0


if __name__ == '__main__':
    sys.exit(main())
