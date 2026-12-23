"""k=3, small n: moment relaxation (words <=4, A_a-localiser words <=3, (I-R)-localiser words <=1), R = sum A_c A_b A_a^2 A_b A_c <= I.
maximise L(D_3), D_3 = sum over distinct triples; the inequality holds at n if the value is (n)_3/n^3. Numerical only. usage: n"""
import sys,time; sys.path.insert(0,"src"); t0=time.time()
import ncsos_lib as NL; from ncsos_lib import *
import pickle
o=NL.middle_terms; NL.middle_terms=lambda X:[(1,()),(-1,('m0','m1','m2','m2','m1','m0'))] if X=='1-R' else o(X)
n=int(sys.argv[1]); B=[b for b in cached('wv_L4',None)]; L4=[b for b in B if b[1] in ('1','Ak')]; print(sorted(set(b[1] for b in B)),len(L4),flush=True)
loc=build([('R','1-R',1,False)]); print("built",round(time.time()-t0,1),flush=True)
blk=at_n(L4+loc,n); print("blocks",[(b[0],len(b[2])) for b in blk],round(time.time()-t0,1),flush=True)
tg=n*(n-1)*(n-2)/n**3
r=solve_moment(blk,n,{(0,1,2,2,1,0):n*(n-1)*(n-2)},1e-8,scale=lambda p,f:f**(-len(p)/2),time_limit=50)
print("n",n,"value",r['primal'],"dual",r['dual'],"target",tg,"excess %.3e"%(r['primal']-tg),r['status'],round(time.time()-t0,1),flush=True)
