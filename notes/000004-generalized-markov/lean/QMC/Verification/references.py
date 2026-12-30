"""Find every named Lean result in the standalone TeX and generate #check commands."""
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
out = Path(sys.argv[2]) if len(sys.argv)>2 else root/'Verification'
declarations={}
files=set()
spaces=set()
for line in Path(sys.argv[1]).read_text(encoding='utf-8').splitlines():
    if not line.startswith('QMC.'):
        continue
    mod,kind,decl=line.split()
    declarations[decl]=(mod,kind)
    spaces.add('.'.join(decl.split('.')[:2]))
    files.add(mod)

tex=(root/'Paper/QMC.tex').read_text(encoding='utf-8')
refs={}
section=0
namespace=''
for num,line in enumerate(tex.splitlines(),1):
    if line.startswith(r'\section{'):
        section+=1
    for name in re.findall(r'\\path\{([^}]+)\}',line):
        if name in spaces:
            namespace=name
            continue
        if name in files and name not in declarations:
            continue
        if name in declarations:
            full=name
            namespace='.'.join(name.split('.')[:2])
        elif namespace+'.'+name in declarations:
            full=namespace+'.'+name
        else:
            options=[s for s in declarations if s.endswith('.'+name)]
            if len(options)!=1:
                raise ValueError(f'Cannot resolve line {num} / {name} / {options}')
            full=options[0]
        refs.setdefault(full,[]).append((section,num))
if not refs:
    raise ValueError('Expected named Lean results in the TeX source.')
checks=['import QMC', '', '/- The public declarations cited by the paper, in their first citation order. -/']
guide=['# Manuscript references', '',
       'The section and line numbers refer to the standalone source in `Paper/QMC.tex`. The last column names the source module. The same declarations appear in `References.lean`.', '',
       '| Section | TeX lines | Declaration | Lean module |',
       '|---|---|---|---|']
for full,loc in refs.items():
    sections=', '.join(str(s) for s in sorted(set(v[0] for v in loc)))
    lines=', '.join(str(n) for _,n in loc)
    mod,kind=declarations[full]
    checks.append(f'#check {full}')
    fn=mod.replace('.','/')+'.lean'
    guide.append(f'| {sections} | {lines} | ~{full}~ | [{mod}](../{fn}) |'.replace('~',chr(96)))
(out/'References.lean').write_text('\n'.join(checks)+'\n',encoding='utf-8')
(out/'References.md').write_text('\n'.join(guide)+'\n',encoding='utf-8')
print(f"PASS  {len(refs)} distinct named definitions and results in the manuscript")

