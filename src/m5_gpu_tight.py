"""tighter GPU lower bound for R_-(m=5,n=6,7); usage: m5_gpu_tight.py d r n"""
import sys; d,r,nn=map(int,sys.argv[1:4]); sys.argv=["x",str(nn)]
src=open('src/m5_gpu_check.py').read().split('best={1')[0]; exec(src)
v,A=run(d,r,1,-1,48,50); print('n=%d R- d=%d r=%d C best=%.8f'%(nn,d,r,v)); torch.save(A,'workspace/logs/m5_gpu_tight_n%d_d%dr%d.pt'%(nn,d,r))
