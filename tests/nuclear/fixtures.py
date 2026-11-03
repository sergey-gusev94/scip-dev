"""Independent small literal F1 sources and mutations; usage: fixtures.py OUTPUT.
Only native readers consume these files. Production receives no fixture or role map.
"""
from pathlib import Path
import random,sys,json
P=Path(sys.argv[1]);P.mkdir(exist_ok=True)
variables=[];rows=[]
def var(name,typ='continuous',lb=0,ub='+inf',obj=0):
 variables.append(f'  [{typ}] <{name}>: obj={obj}, original bounds=[{lb},{ub}]')
def row(name,expr,side='== 0'):rows.append(f'  [nonlinear] <{name}>: {expr} {side};')
for i in range(3):
 for t in range(2):var(f'k{i}{t}');var(f'p{i}{t}')
 for ty in range(3):var(f'y{i}{ty}','integer',0,1)
for t in range(2):var(f'l{t}',obj=-1 if t==1 else 0)
var('kap',lb='-inf')
for i in range(3):
 row(f'burn{i}',f'<k{i}1>-<k{i}0>+0.125*<p{i}0>*<k{i}0>')
 row(f'reload{i}',f'<k{i}0>-1.25*<y{i}0>-1.25*<y{i}1>-<y{i}2>*<kap>')
 row(f'node{i}','+'.join(f'<y{i}{ty}>' for ty in range(3)),'== 1')
 for t in range(2):
  row(f'eigen{i}{t}',f'0.75*<p{i}{t}>*<k{i}{t}>+0.125*<p{(i+1)%3}{t}>*<k{(i+1)%3}{t}>-<l{t}>*<p{i}{t}>')
  row(f'peak{i}{t}',f'<p{i}{t}>*<k{i}{t}>','<= 0.5')
for t in range(2):row(f'norm{t}','+'.join(f'<p{i}{t}>*<k{i}{t}>' for i in range(3)),'== 1')
for ty in range(3):row(f'type{ty}','+'.join(f'<y{i}{ty}>' for i in range(3)),'== 1')
row('average','<kap>-'+'-'.join(f'<y{i}0>*<k{i}1>' for i in range(3)))
def write(name,vs=variables,rs=rows,sense='minimize',accept=False):
 (P/(name+'.cip')).write_text('STATISTICS\nOBJECTIVE\n  Sense : '+sense+'\nVARIABLES\n'+'\n'.join(vs)+'\nCONSTRAINTS\n'+'\n'.join(rs)+'\nEND\n');return dict(name=name,accept=accept)
cases=[write('literal',accept=True)]
for i,r in enumerate(rows):
 # Every row in this independent small source is necessary.
 cases.append(write('delete-'+str(i),rs=rows[:i]+rows[i+1:]))
 cases.append(write('constant-'+str(i),rs=rows[:i]+[r.replace(': ',': 1.0+',1)]+rows[i+1:]))
mutations={
 'cycle':lambda r:r.replace('<y00>*<k01>','<y02>*<k01>').replace('<y10>*<k11>','<y12>*<k11>').replace('<y20>*<k21>','<y22>*<k21>') if '<average>' in r else r,
 'wrong-K':lambda r:r.replace('1.25','1.5',1) if '<reload0>' in r else r,
 'wrong-burn':lambda r:r.replace('0.125','0.25') if '<burn0>' in r else r,
 'negative-G':lambda r:r.replace('0.75','-0.75') if '<eigen00>' in r else r,
 'type-weight':lambda r:r.replace('<y00>','0.5*<y00>') if '<type0>' in r else r,
 'predecessor-node':lambda r:r.replace('<y00>*<k01>','<y00>*<k11>') if '<average>' in r else r,
 'alias':lambda r:r.replace('<y02>','<y12>') if '<reload0>' in r else r,
}
for name,f in mutations.items():cases.append(write(name,rs=list(map(f,rows))))
for name,old,new in [('selector-integrality','[integer] <y00>','[continuous] <y00>'),('selector-domain','<y00>: obj=0, original bounds=[0,1]','<y00>: obj=0, original bounds=[0,2]'),('negative-physical','<p00>: obj=0, original bounds=[0,+inf]','<p00>: obj=0, original bounds=[-1,+inf]'),('objective-sign','obj=-1','obj=1'),('objective-residual','<kap>: obj=0','<kap>: obj=0.125')]:cases.append(write(name,vs=[v.replace(old,new) for v in variables]))
vs=variables.copy();rs=rows.copy();rng=random.Random(801);rng.shuffle(vs);rng.shuffle(rs)
renames={v.split('<')[1].split('>')[0]:'z'+str(i*17+4) for i,v in enumerate(vs)}
def rename(x):
 import re
 return re.sub(r'<([^>]+)>',lambda m:'<'+renames.get(m[1],'row'+str(sum(map(ord,m[1])))) +'>',x)
cases.append(write('rename-permute',vs=list(map(rename,vs)),rs=list(map(rename,rs)),accept=True))
cases.append(write('harmless-extra',rs=rows+['  [nonlinear] <extra>: <k00>^2 <= 100;'],accept=True))
cases.append(write('scaled-K',rs=[r.replace('1.25','1.5') for r in rows],accept=True))
cases.append(write('wrong-sense',sense='maximize'))
(P/'fixtures.json').write_text(json.dumps(cases,indent=2))
