"""Numerical falsification controls for "Additivity of coherent information for heterogeneous platypus channels".
These checks do not prove anything; each tests one displayed statement of the paper on random
or adversarially optimised instances. Natural logarithms throughout.
Run: python3 verify.py [--quick]
"""
import sys, itertools
import numpy as np
from scipy.linalg import logm, expm
from scipy.integrate import quad
from scipy.optimize import minimize, minimize_scalar, brentq

QUICK = '--quick' in sys.argv
rng = np.random.default_rng(20261212)
h = lambda x: 0.0 if x <= 0 or x >= 1 else -x*np.log(x) - (1-x)*np.log(1-x)

def S(r):
    w = np.linalg.eigvalsh((r + r.conj().T)/2); w = w[w > 1e-14]
    return float(-(w*np.log(w)).sum())

def rstate(d, rank=None, eps=1e-7):
    k = rank or d
    X = rng.normal(size=(d, k)) + 1j*rng.normal(size=(d, k)); R = X @ X.conj().T
    R /= np.trace(R).real
    return (R + eps*np.eye(d))/(1 + eps*d)

def qubit(p):
    U = np.linalg.qr(rng.normal(size=(2, 2)) + 1j*rng.normal(size=(2, 2)))[0]
    return U @ np.diag([p, 1-p]) @ U.conj().T

def posTr(X):
    w = np.linalg.eigvalsh((X + X.conj().T)/2); return float(w[w > 0].sum())

def Ct(t, A, B):
    return posTr(A - t*B) - (np.trace(A - t*B).real if t < 1 else 0.0)

def b_p(p, x): return x**p*(1-x)**(1-p)

def Cval(p, d=None):
    d = np.exp(h(p)) if d is None else d
    return -minimize_scalar(lambda x: -(x + d*b_p(p, x)), bounds=(0.5, 1), method='bounded',
                            options={'xatol': 1e-14}).fun

def f_p(p, G):
    top = np.exp(-h(p)); hi = 1 - 1e-15
    if G >= top*(1 - 1e-13): return h(p)
    if G <= b_p(p, hi): return 0.0
    return h(brentq(lambda x: b_p(p, x) - G, p, hi))

def E(i, H, tau, k):
    """E_i H = Tr_i[(tau (x) 1) H] for H on k qubits (site i), returns operator on the other k-1 qubits."""
    T = H.reshape([2]*(2*k))
    return np.tensordot(tau, T, axes=([1, 0], [i, i+k])).reshape(2**(k-1), 2**(k-1))

def report(name, value, ok):
    print(f"{'PASS' if ok else 'FAIL'}  {name}: {value}")
    return ok

ok = True
N = 300 if QUICK else 2000

# 0. constants
ok &= report("C(1/2) equals the golden ratio", f"{Cval(0.5):.15f}", abs(Cval(0.5) - (1+5**.5)/2) < 1e-12)
ok &= report("C(1-1e-9) near 2", f"{Cval(1-1e-9):.9f}", abs(Cval(1-1e-9) - 2) < 1e-6)

# 1. integral formulas D(A||B)=int C_t dt/t, D(B||A)=int C_t dt/t^2 (unnormalised positive definite inputs)
def Dun(A, B): return np.trace(A @ (logm(A) - logm(B))).real - np.trace(A).real + np.trace(B).real
worst = 0
for _ in range(20 if QUICK else 60):
    d = int(rng.integers(2, 4)); A = rstate(d, eps=1e-2)*rng.uniform(.5, 2); B = rstate(d, eps=1e-2)*rng.uniform(.5, 2)
    ev = np.linalg.eigvals(np.linalg.solve(B, A)).real; lo, hi = min(ev.min(), 1.0)*0.999, max(ev.max(), 1.0)*1.001
    pts = sorted(set(ev.tolist() + [1.0]))
    I1 = quad(lambda t: Ct(t, A, B)/t, lo, hi, points=pts, limit=400)[0]
    I2 = quad(lambda t: Ct(t, A, B)/t**2, lo, hi, points=pts, limit=400)[0]
    worst = max(worst, abs(I1 - Dun(A, B)), abs(I2 - Dun(B, A)))
ok &= report("integral formulas for D(A||B) and D(B||A), max abs error", f"{worst:.2e}", worst < 1e-6)

# 2. hockey-stick triangle C_{s^2}(A,B) <= C_s(A,T) + s C_s(T,B)
worst = 1e9
for _ in range(N):
    d = int(rng.integers(2, 5)); A, B = rstate(d, int(rng.integers(1, d+1))), rstate(d, int(rng.integers(1, d+1)))
    T = rstate(d)*rng.uniform(.3, 2)
    for s in rng.uniform(.01, 4, size=3):
        worst = min(worst, Ct(s, A, T) + s*Ct(s, T, B) - Ct(s*s, A, B))
ok &= report("triangle inequality (3.3), min slack", f"{worst:.2e}", worst > -1e-12)

# 3. Proposition 3.4: J(A,B) <= log 2 - f(Tr exp((log A + log B)/2)/2)
f = lambda x: h((1 - np.sqrt(max(0.0, 1 - 4*x*x)))/2)
worst = 1e9
for _ in range(N):
    d = int(rng.integers(2, 5)); A, B = rstate(d, int(rng.integers(1, d+1))), rstate(d, int(rng.integers(1, d+1)))
    J = S((A+B)/2) - (S(A) + S(B))/2
    worst = min(worst, np.log(2) - f(min(.5, np.trace(expm((logm(A)+logm(B))/2)).real/2)) - J)
ok &= report("Proposition 3.4, min slack", f"{worst:.2e}", worst > -1e-9)

# 4. convexity of f_p (second differences on a grid)
worst = 1e9
for p in np.linspace(.5, .99, 25):
    top = np.exp(-h(p)); g = np.linspace(1e-4, top*(1-1e-6), 400); v = np.array([f_p(p, x) for x in g])
    worst = min(worst, (v[2:] - 2*v[1:-1] + v[:-2]).min())
ok &= report("convexity of f_p (min second difference)", f"{worst:.2e}", worst > -1e-10)

# 5. Theorem 4.2: S(rho) >= sum_i f_{p_i}(G_i(rho))
def G(i, L, tau, k): return np.trace(expm(E(i, L, tau, k))).real if k > 1 else float(np.exp(np.trace(tau @ L).real))
worst = 1e9
for _ in range(N):
    k = int(rng.integers(1, 4)); ps = rng.uniform(.5, .999, size=k); taus = [qubit(p) for p in ps]
    rho = rstate(2**k, int(rng.integers(1, 2**k+1))); L = logm(rho)
    worst = min(worst, S(rho) - sum(f_p(ps[i], G(i, L, taus[i], k)) for i in range(k)))
ok &= report("Theorem 4.2, min slack (random states)", f"{worst:.2e}", worst > -1e-9)

# 6. Theorem 2.4: sum_S prod_{i notin S} d_i exp(lmax H_S) <= prod C_i Tr e^H, random d_i included
def lhs(H, taus, ds, n):
    tot = 0.0
    for mask in range(2**n):
        X = H; k = n; w = 1.0
        for i in reversed(range(n)):
            if not (mask >> i) & 1:
                X = E(i, X, taus[i], k) if k > 1 else np.array([[np.trace(taus[i] @ X)]]); k -= 1; w *= ds[i]
        tot += w*np.exp(np.linalg.eigvalsh(X).max() if X.shape[0] > 1 else X[0, 0].real)
    return tot
worst = 1e9
for _ in range(N):
    n = int(rng.integers(1, 4)); ps = rng.uniform(.5, .999, size=n); taus = [qubit(p) for p in ps]
    ds = np.where(rng.random(n) < .5, np.exp([h(p) for p in ps]), rng.uniform(.05, 5, size=n))
    A = rng.normal(size=(2**n, 2**n)) + 1j*rng.normal(size=(2**n, 2**n)); H = (A + A.conj().T)*rng.uniform(.1, 3)
    worst = min(worst, np.prod([Cval(ps[i], ds[i]) for i in range(n)])*np.trace(expm(H)).real/lhs(H, taus, ds, n))
ok &= report("Theorem 2.4, min RHS/LHS (random Hermitian H)", f"{worst:.6f}", worst > 1 - 1e-9)

# 7. Corollary 6.2: product-law entropy alignment with arbitrary entangled sector states
worst = 1e9
for _ in range(N):
    n = int(rng.integers(1, 4)); ps = rng.uniform(.5, 1.0, size=n); ms = rng.uniform(0, 1, size=n); taus = [qubit(p) for p in ps]
    rho = np.zeros((2**n, 2**n), complex)
    for mask in itertools.product([0, 1], repeat=n):
        act = [i for i in range(n) if mask[i]]; mS = np.prod([ms[i] if mask[i] else 1-ms[i] for i in range(n)])
        full = rstate(2**len(act), eps=0) if act else np.ones((1, 1))
        for i in range(n):
            if not mask[i]: full = np.kron(full, taus[i])
        order = act + [i for i in range(n) if not mask[i]]; perm = list(np.argsort(order))
        rho += mS*full.reshape([2]*(2*n)).transpose(perm + [n+q for q in perm]).reshape(2**n, 2**n)
    worst = min(worst, S(rho) - sum(h(ps[i] + (1-ps[i])*ms[i]) for i in range(n)))
ok &= report("Corollary 6.2, min slack", f"{worst:.2e}", worst > -1e-9)

# 8. the channel: single-use attainment and two-use optimisation
def V(p):
    W = np.zeros((6, 3)); W[0, 0] = np.sqrt(p); W[3, 0] = np.sqrt(1-p); W[4, 1] = 1; W[5, 2] = 1; return W  # index 2b+e
def Ic1(rho, p):
    T = (V(p) @ rho @ V(p).T).reshape(3, 2, 3, 2)
    return S(np.einsum('aebe->ab', T)) - S(np.einsum('aeaf->ef', T))
worst = 0
for p in np.linspace(.5, .99, 12):
    x0 = minimize_scalar(lambda x: -(x + np.exp(h(p))*b_p(p, x)), bounds=(.5, 1), method='bounded', options={'xatol': 1e-14}).x
    m = (x0 - p)/(1 - p); rho = np.diag([1-m, m, 0])
    worst = max(worst, abs(Ic1(rho, p) - np.log(Cval(p))))
ok &= report("Proposition 6.1 attainment I_c = log C(p), max error over 12 biases", f"{worst:.2e}", worst < 1e-9)
def Ic2(rho, p1, p2):
    W = np.kron(V(p1), V(p2)); T = (W @ rho @ W.T).reshape(3, 2, 3, 2, 3, 2, 3, 2)
    return S(np.einsum('aebfcegf->abcg', T).reshape(9, 9)) - S(np.einsum('aebfaxbz->efxz', T).reshape(4, 4))
for (p1, p2) in ([(.5, .5)] if QUICK else [(.5, .5), (.7, .55), (.9, .6)]):
    best = -9
    for _ in range(4 if QUICK else 20):
        r = minimize(lambda v: -Ic2((lambda X: X @ X.conj().T/np.trace(X @ X.conj().T).real)((v[:81] + 1j*v[81:]).reshape(9, 9)), p1, p2),
                     rng.normal(size=162), method='L-BFGS-B', options={'maxiter': 3000})
        best = max(best, -r.fun)
    target = np.log(Cval(p1)) + np.log(Cval(p2))
    ok &= report(f"two-use coherent information never exceeds the bound, p=({p1},{p2})", f"best {best:.10f}, bound {target:.10f}", best <= target + 1e-8)

print("ALL PASS" if ok else "SOME CHECK FAILED")
sys.exit(0 if ok else 1)
