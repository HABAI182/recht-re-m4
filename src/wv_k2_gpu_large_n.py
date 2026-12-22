"""k=2, large n, generic tuples: maximise lam_max(T-Q)/lam_max(T) (O(n) evaluation). usage: seconds"""
import os, sys, time, torch
torch.set_default_dtype(torch.float64); dev = 'cuda' if torch.cuda.is_available() else 'cpu'; TL = float(sys.argv[1]); cfg = [(n, d, r) for n in (30, 60, 100) for d, r in ((2, 1), (3, 1), (3, 3), (5, 2), (8, 2))]; g = torch.Generator(device=dev).manual_seed(7); per = TL/len(cfg)
for n, d, r in cfg:
    t0 = time.time(); B = 48; L = (torch.randn(B, n, d, r, generator=g, device=dev)*torch.exp(torch.randn(B, n, 1, 1, generator=g, device=dev))*torch.exp(torch.randn(B, 1, d, 1, generator=g, device=dev))).requires_grad_(True); opt = torch.optim.Adam([L], lr=.05); best = 0; st = 0
    while time.time()-t0 < per:
        A = L@L.mT; A2 = A@A; Pm = A2.sum(1, keepdim=True); T = (A@Pm@A).sum(1); W = T-(A2@A2).sum(1); q = torch.linalg.eigvalsh(W)[:, -1]/torch.linalg.eigvalsh(T)[:, -1]; best = max(best, float(q.detach().max())); opt.zero_grad(); (-q.sum()).backward(); opt.step(); st += 1
    print('n %d d %d r %d steps %d best %.8f target %.8f excess %.2e' % (n, d, r, st, best, 1-1/n, best-1+1/n), flush=True)
