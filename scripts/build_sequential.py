#!/usr/bin/env python3
"""Build project modules in dependency order to bound peak memory use."""
from pathlib import Path
import argparse, json, re, subprocess, sys, time

root=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser()
ap.add_argument('--checked-only',action='store_true',help='Development checkpoint: only modules with current olean files.')
a=ap.parse_args()
sources={f'TwoP3Formal.{p.stem}':p for p in sorted((root/'TwoP3Formal').glob('*.lean'))}
if not a.checked_only:
 sources['TwoP3Formal']=root/'TwoP3Formal.lean'
selected=set(sources)
if a.checked_only:
 selected={m for m,p in sources.items() if (root/'.lake/build/lib/lean'/Path(*m.split('.'))).with_suffix('.olean').exists() and (root/'.lake/build/lib/lean'/Path(*m.split('.'))).with_suffix('.olean').stat().st_mtime>=p.stat().st_mtime}
order=[]; seen=set(); active=set()
def visit(m):
 if m in seen: return
 if m in active: raise RuntimeError('Cyclic project imports: '+m)
 active.add(m)
 for dep in re.findall(r'^import\s+(TwoP3Formal(?:\.[A-Za-z0-9_]+)?)\s*$',sources[m].read_text(encoding="utf-8"),re.M):
  if dep in sources: visit(dep)
 active.remove(m); seen.add(m); order.append(m)
for m in sorted(selected): visit(m)
logdir=root/'build_logs'; logdir.mkdir(exist_ok=True)
report=[]
for i,m in enumerate(order,1):
 start=time.monotonic()
 cmd=['lake','build','+'+m+':olean']
 result=subprocess.run(cmd,cwd=root,text=True,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 duration=round(time.monotonic()-start,2)
 (logdir/(m+'.log')).write_text(result.stdout,encoding="utf-8")
 report.append({'module':m,'exit_code':result.returncode,'seconds':duration})
 (root/'build_modules.json').write_text(json.dumps(report,indent=2)+'\n',encoding="utf-8")
 print(f'[{i}/{len(order)}] {m}: {result.returncode} ({duration}s)',flush=True)
 if result.returncode:
  print(result.stdout[-10000:],flush=True)
  sys.exit(result.returncode)
print(f'PASS: {len(order)} modules built in dependency order.',flush=True)
