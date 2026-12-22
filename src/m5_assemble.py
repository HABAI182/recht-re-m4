"""merge the two verified signs into workspace/m5_certificate_exact.json and workspace/m5_ldlt_exact.json"""
import json
F={s:json.load(open('workspace/logs/m5_full_%s.json'%v)) for s,v in (('U','U_v1'),('L','L_v2'))}
doc={'statement':'for all integers n>=6, A_i>=0, sum_{i=1}^n A_i<=I, A_0=I-sum A_i, c=n(n-1)(n-2)(n-3)(n-4)/n^5: c*I-eps*S_5 = sum_{k=0}^n w_k [triv + 1/(N-1) std + q/(N)_4 sym2]; eps=+1 (U), -1 (L)',
 'conventions':'w_0=1,w_k=1/n; O_k={1..n}\\{k}, N=|O_k|; triv: sum_ij G_ij e_i^* A_k e_j, e_T=sum over injective assignments of letters of T to O_k, letter 1 is k; std: sum_x sum_ij G_ij h_i(x)^* A_k h_j(x), h=e(x)-mean_x, y summed over O_k\\{x}; sym2: sum over distinct (x,y,z,w) in O_k of f^* A_k f, f=(A_x-A_z)(A_y-A_w)+(A_y-A_w)(A_x-A_z)',
 'free_coefficients':{s:json.load(open('workspace/m5_cert_%s.json'%s)) for s in 'UL'},'gram':{s:F[s]['gram'] for s in 'UL'}}
json.dump(doc,open('workspace/m5_certificate_exact.json','w'),indent=1)
json.dump({s:F[s]['ldl'] for s in 'UL'},open('workspace/m5_ldlt_exact.json','w'),indent=1)
