"""Independent check. No imports from verify.py. Run with OPENBLAS_NUM_THREADS=1."""
from functools import reduce
import numpy as np
from scipy.optimize import brentq
from scipy.special import xlogy

rng = np.random.default_rng(20261218)
def h(t):
    return -xlogy(t, t) - xlogy(1-t, 1-t)

def site(p):
    # Solve directly in m. The equation is nonsingular at p near 1.
    if p == 1:
        return 1., .5, np.log(2.)
    u = lambda m: p+(1-p)*m
    f = lambda m: np.exp(h(p))*u(m)**(p-1)*m - (1-p)**(p-1)*(1-m)**p
    m = brentq(f, 0., 1., xtol=1e-15)
    q = h(m)+(1-m)*h(p)-h(u(m))
    return u(m), m, q

def V(p):
    v = np.zeros((6,3))
    v[0,0], v[3,0], v[4,1], v[5,2] = np.sqrt(p), np.sqrt(1-p), 1., 1.
    return v

def S(a):
    ev = np.linalg.eigvalsh(a)
    if ev.min() < -1e-12 or abs(ev.sum()-1) > 1e-12:
        raise ArithmeticError(ev)
    t = ev.clip(0)
    return -xlogy(t,t).sum()

def check(ps):
    sites = list(map(site, ps))
    cap = sum(q for _,_,q in sites)
    # Explicit Stinespring map. Keep complex off-sector coherences.
    n = len(ps)
    b, e = 3**n, 2**n
    w = reduce(np.kron, map(V, ps)).reshape((3,2)*n+(b,))
    w = w.transpose((*range(0,2*n,2),*range(1,2*n,2),2*n)).reshape(b,e,b)
    def ic(a):
        z = (w @ a).reshape(b,e,-1)
        r = z.reshape(b,-1)
        t = z.transpose(1,0,2).reshape(e,-1)
        return S(r @ r.conj().T) - S(t @ t.conj().T)
    opt = reduce(np.kron, (np.diag(np.sqrt([1-m,m,0])) for _,m,_ in sites))
    residual = abs(ic(opt)-cap)
    slack = np.inf
    for rank in (2,7,b):
        for _ in range(24):
            a = rng.normal(size=(b,rank))+1j*rng.normal(size=(b,rank))
            a /= np.linalg.norm(a)
            slack = min(slack, cap-ic(a))
    print(ps, 'attainment error %.3g, min random slack %.6g' % (residual,slack))
    if residual > 1e-11 or slack < -1e-11:
        raise ArithmeticError(ps)

if __name__ == '__main__':
    for p in (.5,.6,.7,.8,.9,.99):
        x,m,q = site(p)
        print(f'{p:.2f} {x:.6f} {m:.6f} {np.exp(q):.10f} {q/np.log(2):.10f}')
    for ps in ((.5,.7,.9),(.5,.95,1.),(.5,1.-1e-9,1.),(1.,1.,1.)):
        check(ps)
