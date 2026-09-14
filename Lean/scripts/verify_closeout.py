#!/usr/bin/env python3
"""Build the Q2 package and audit its selected public interface (Linux)."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads', type=int, choices=range(1, 5), default=1,
                        help='Maximum compiler threads/CPUs (default: 1; range: 1-4).')
    args = parser.parse_args()
    if not hasattr(os, 'sched_getaffinity'):
        parser.error('This verifier currently supports Linux with taskset.')
    root = Path(__file__).resolve().parents[1]
    logs = root / '.lake' / 'build' / 'closeout-verification'
    logs.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    env.pop('LEAN_SYSROOT', None)
    cpus = sorted(os.sched_getaffinity(0))[:args.threads]
    env['LEAN_NUM_THREADS'] = str(len(cpus))
    prefix = ['taskset', '-c', ','.join(map(str, cpus))]
    commands = [
        ('lake', prefix + ['lake', 'build', 'PermGroupBoolean',
            'PermGroupBoolean.CloseoutAxiomCheck',
            'PermGroupBoolean.PublishedAxiomCheck',
            'PermGroupBoolean.Legacy.ClassifierBoundary',
            'PermGroupBoolean.TopLevelAxiomCheck']),
        ('axioms', prefix + ['lake', 'env', 'lean',
            '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3',
            '-DwarningAsError=true', '-o', str(logs / 'PublicAudit.olean'),
            'PermGroupBoolean/CloseoutAxiomCheck.lean']),
    ]
    receipts = []
    for label, command in commands:
        print(f'Running {label}; CPUs={cpus}; log={logs / (label + ".log")}', flush=True)
        with (logs / (label + '.log')).open('wb') as stream:
            process = subprocess.Popen(command, cwd=root, env=env,
                stdout=stream, stderr=subprocess.STDOUT)
            while True:
                try:
                    code = process.wait(timeout=60)
                    break
                except subprocess.TimeoutExpired:
                    print(f'{label} still running (PID {process.pid}); full output is in its log.', flush=True)
        receipts.append({'command': command, 'exit_code': code})
        (logs / 'commands.json').write_text(json.dumps(receipts, indent=2) + '\n')
        if code:
            print(f'{label} failed: {logs / (label + ".log")}')
            return code
    text = (logs / 'axioms.log').read_text()
    source = (root / 'PermGroupBoolean/CloseoutAxiomCheck.lean').read_text()
    expected = set(re.findall(r'^#print axioms (\S+)', source, re.M))
    actual = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text):
        actual[match[1]] = {x.strip() for x in (match[2] or '').split(',') if x.strip()}
    assert expected == actual.keys(), 'Axiom declaration coverage mismatch'
    standard = {'propext', 'Classical.choice', 'Quot.sound'}
    assert all(axioms <= standard for axioms in actual.values()), actual
    assert 'QUARANTINE_CHECK_PASS' in text, 'Legacy declaration leaked'
    git = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=root,
                         text=True, capture_output=True)
    pins = {}
    for base, directories, names in os.walk(root):
        directories[:] = [x for x in directories if x not in ['.lake', '.git', '__pycache__']]
        for name in sorted(names):
            file = Path(base, name)
            if file.suffix == '.lean' or name in ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml']:
                pins[str(file.relative_to(root))] = hashlib.sha256(file.read_bytes()).hexdigest()
    result = {'status': 'PASS', 'commit': git.stdout.strip() if git.returncode == 0 else None,
              'selected_declarations': len(expected), 'quarantine_check': 'PASS',
              'standard_axioms_only_for_selected_declarations': True,
              'public_axioms': {key: sorted(value) for key, value in sorted(actual.items())},
              'source_pins': pins, 'cpus': cpus,
              'leanchecker_replay': 'not performed',
              'scope': 'Configured Lake targets and selected public audit; explicit theorem parameters remain.'}
    (logs / 'verification-result.json').write_text(json.dumps(result, indent=2) + '\n')
    print(f'PASS: integrated Lake targets; {len(expected)} selected public declarations; quarantine checks.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
