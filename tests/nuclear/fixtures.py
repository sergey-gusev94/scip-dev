"""Generate small original-row models; no MINLPLib files are required."""
import sys
from pathlib import Path
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
for kind in (1,2,3):
 for duplicate in ([False,True] if kind==3 else [False]):
  vs=[];rs=[]
  def var(name,lb=0,ub='+inf',obj=0,typ='continuous'):
   vs.append(f'  [{typ}] <{name}>: obj={obj}, original bounds=[{lb},{ub}]')
  def row(name,body,sense='== 0',linear=False):
   rs.append(f'  [{"linear" if linear else "nonlinear"}] <{name}>: {body} {sense};')
  var('lambda',obj=-1)
  for i in range(2):
   for t in range(3):var(f'k{i}{t}',0 if kind==1 else .12);var(f'p{i}{t}',0 if kind==1 else .01)
  for t in range(3):
   for i in range(2):
    row(f'e{i}{t}',f'<lambda>*<p{i}{t}>-0.5*<p0{t}>*<k0{t}>-0.5*<p1{t}>*<k1{t}>')
    row(f'peak{i}{t}',f'<p{i}{t}>*<k{i}{t}>','<= 0.6')
    if t<2:row(f'b{i}{t}',f'<k{i}{t+1}>-<k{i}{t}>+0.125*<p{i}{t}>*<k{i}{t}>')
   row(f'n{t}',f'<p0{t}>*<k0{t}>+<p1{t}>*<k1{t}>','== 1')
  if kind==1:var('average',-10,10)
  for i in range(2):
   var(f'f{i}',0,1,typ='integer')
   donors=range(1) if kind==1 else range(2)
   for j in donors:var(f'y{i}{j}',0,1,typ='integer')
   row(f'assign{i}',f'<f{i}>+'+'+'.join(f'<y{i}{j}>' for j in donors),'== 1',True)
   if kind==1:amount=f'<y{i}0>*<average>'
   elif kind==2:amount='+'.join(f'<y{i}{j}>*<k{j}2>' for j in donors)
   else:
    for j in donors:
     var(f'z{i}{j}')
     row(f'cap{i}{j}',f'<z{i}{j}>-1.2*<y{i}{0 if duplicate else j}>','<= 0',True)
     row(f'donor{i}{j}',f'<z{i}{j}>-<k{j}2>','<= 0',True)
    amount='+'.join(f'<z{i}{j}>' for j in donors)
   row(f'reload{i}',f'<k{i}0>-1.2*<f{i}>-('+amount+')')
  if kind==1:
   row('fresh','<f0>+<f1>','== 1',True)
   row('old','<y00>+<y10>','== 1',True)
   row('average','<average>-<f0>*<k02>-<f1>*<k12>')
  name=f'f{kind}'+('-duplicate' if duplicate else '')
  (out/(name+'.cip')).write_text('STATISTICS\nOBJECTIVE\n  Sense : minimize\nVARIABLES\n'+'\n'.join(vs)+'\nCONSTRAINTS\n'+'\n'.join(rs)+'\nEND\n')
