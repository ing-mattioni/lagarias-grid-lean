#!/usr/bin/env python3
"""Stage and replay the proof in a fresh pinned Formal Conjectures tree."""
from pathlib import Path
import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import tarfile
import urllib.request

HERE = Path(__file__).resolve().parent
REV = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
FC_URL = 'https://codeload.github.com/google-deepmind/formal-conjectures/tar.gz/' + REV
FC_HASH = 'a853653cae107906c4828962888cc7ae974ad13d7af8e8ce7e2743ef029f2850'
INPUTS = json.loads((HERE / 'inputs.json').read_text(encoding='utf-8'))
REDUCTION = 'OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H3_R1'
MODULES = ['LagariasBase', 'WeightedBounds', 'CriticalZeros', 'Loss',
           'Sharpened', 'ExplicitMesh', 'LagariasProof']
GOALS = ['strengthened', 'shorter_grid', 'explicit_grid', 'h2', 'prime_benchmark']

def fetch(url, digest):
    print('Fetching', url, flush=True)
    with urllib.request.urlopen(url, timeout=120) as conn:
        data = conn.read()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'Unexpected SHA-256 for {url}')
    return data

def prepare(work):
    folder = work / ('formal-conjectures-' + REV)
    if not folder.exists():
        data = fetch(FC_URL, FC_HASH)
        work.mkdir(parents=True, exist_ok=True)
        with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as arc:
            arc.extractall(work, filter='data')
        with (folder / 'lakefile.toml').open('a', encoding='utf-8') as fp:
            fp.write('\n[[lean_lib]]\nname = "OMAReductions"\n'
                     'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
        (folder / '.grid-replay').write_text(REV, encoding='ascii')
    if (folder / '.grid-replay').read_text(encoding='ascii') != REV:
        raise RuntimeError('Use a new empty --work directory')
    for item in INPUTS:
        path = folder / item['path']
        sha = item['sha256']
        if not path.exists():
            url = 'https://raw.githubusercontent.com/{repo}/{rev}/{name}'.format(**item)
            data = fetch(url, sha)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
            raise RuntimeError(f'Unexpected input file {path}')
    for mod in MODULES[1:]:
        name = mod + '.lean'
        source = (HERE / name).read_bytes()
        dest = folder / name
        if dest.exists() and dest.read_bytes() != source:
            raise RuntimeError(f'Changed source {name}. Use a fresh --work directory.')
        dest.write_bytes(source)
    return folder

def check_log(log):
    for goal in GOALS:
        pattern = rf"'LagariasGrid\.{goal}' depends on axioms:\s*\[([^\]]*)\]"
        match = re.search(pattern, log)
        if match is None or set(match[1].replace(' ', '').replace('\n', '').split(',')) != {
            'propext', 'Classical.choice', 'Quot.sound'
        }:
            raise RuntimeError('Unexpected axiom report for LagariasGrid.' + goal)

def build(folder):
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '3')
    env['LEAN_PATH'] = str(folder)
    def run(*cmd):
        print('Running', *cmd, flush=True)
        subprocess.run(cmd, check=True, cwd=folder, env=env)
    run('lake', 'exe', 'cache', 'get')
    run('lake', 'build', REDUCTION)
    for mod in MODULES:
        cmd = ['lake','env','lean','-o',mod + '.olean',mod + '.lean']
        if mod != MODULES[-1]:
            run(*cmd)
        else:
            result = subprocess.run(cmd, cwd=folder, env=env, encoding='utf-8',
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout)
            (folder / 'axioms.txt').write_text(result.stdout, encoding='utf-8')
            result.check_returncode()
            check_log(result.stdout)
    print('Five axiom checks passed.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, default=HERE / 'build')
    parser.add_argument('--prepare-only', action='store_true')
    args = parser.parse_args()
    root = prepare(args.work.resolve())
    print('Prepared', root, flush=True)
    if not args.prepare_only:
        build(root)
