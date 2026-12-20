"""Numerical search only. Every proposed witness requires independent Arb checks."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
from scipy.optimize import minimize
from scipy.special import eval_hermitenorm, factorial


class Loss:
    """Precompute Gaussian derivatives and posterior moments on fixed grids.

    For an even measure x starts at zero. Each subsequent weight is the
    combined mass at a pair of opposite sites. The total heat time is 1/2.
    """
    def __init__(self, x, m, h, hc, even, cap):
        self.m, self.cap = m, cap
        z = np.arange(0 if even else x.min()-11, x.max()+11, h)
        zc = np.arange(0 if even else x.min()-3, x.max()+3, hc)
        self.wt = np.full(len(z), h/np.sqrt(2*np.pi))
        if even:
            self.wt[1:] *= 2
        self.K = np.zeros((m+1, len(z), len(x)))
        self.Q = np.zeros_like(self.K[0])
        self.C = np.zeros((3, len(zc), len(x)))
        for sign in ([-1, 1] if even else [1]):
            y = z[:, None] - sign*x
            g = np.exp(-y*y/2)/(2 if even else 1)
            prev, u = 0, g
            for j in range(m+1):
                self.K[j] += u
                prev, u = u, ((4*j+1-y*y)*u - (2*j-1)*prev)/(2*j+2)
            self.Q += g*eval_hermitenorm(m, y)/np.sqrt(2*factorial(m))
            d = zc[:, None] - sign*x
            t = np.exp(-d*d/2)/(2 if even else 1)
            for j in range(3):
                self.C[j] += t*d**j

    def lc(self, p):
        d0, d1, d2 = self.C @ p
        u = d1/d0
        v = d2/d0-u*u
        jac = ((v-u*u)[:, None]*self.C[0] + (2*u)[:, None]*self.C[1] - self.C[2])
        return self.cap-v, jac/d0[:, None]

    def energy(self, p, order=12):
        # K[j] gives the signed Taylor coefficient of each component.
        # Differentiate g log g with respect to the weights as (1+log g) dg.
        k = self.K @ p
        g = k[0].copy()
        k /= g
        ell = np.empty_like(k)
        ell[0] = np.log(g)+1
        for j in range(1, len(k)):
            cross = np.einsum('i,ij,ij->j', np.arange(j), ell[:j], k[j:0:-1])
            ell[j] = k[j] - cross/j

        def grad(j):
            return np.einsum('ij,ijk->k', ell[j::-1]*self.wt, self.K[:j+1])

        df, dn = grad(self.m), grad(order)
        return df @ p, df, dn @ p, dn

    def solve(self, seed, order, maxiter):
        # A quadratic derivative norm preconditions the weight variables.
        g = self.K[0] @ seed
        B = self.Q.T @ (self.Q*(self.wt/g)[:, None])
        B += 1e-5*np.diag(1/np.maximum(seed, 1e-11))
        power = self.m/order
        scale = self.energy(seed, order)[2]**power
        A = np.linalg.inv(np.linalg.cholesky(B)).T*np.sqrt(scale)
        d = np.maximum(np.linalg.norm(A, axis=1), 1e-16)

        def ratio(u):
            p = seed + A @ u
            if min(p) < -1e-9:
                return 1e4-1e6*min(p), -1e6*A[p.argmin()]
            f, df, n, dn = self.energy(np.maximum(p, 1e-26), order)
            return f/n**power, ((df-power*f/n*dn)/n**power) @ A

        def constraints(u, jac=False):
            p = seed + A @ u
            v, G = self.lc(np.maximum(p, 1e-26))
            if jac:
                return np.vstack((A/d[:, None], G @ A))
            return np.r_[p/d, v]

        sa = A.sum(axis=0)
        result = minimize(
            ratio, np.zeros(len(seed)), method='SLSQP', jac=True,
            constraints=[dict(type='eq', fun=lambda u: sa @ u, jac=lambda u: sa),
                         dict(type='ineq', fun=constraints, jac=lambda u: constraints(u, True))],
            options=dict(maxiter=maxiter, ftol=1e-10))
        y = np.maximum(seed + A @ result.x, 0)
        return y/y.sum()


def explore():
    """Try Gaussian envelopes with two harmonics and varying phases."""
    rng = np.random.default_rng(237)
    for i in range(50):
        even = i % 3 != 0
        x = .48*np.arange(0 if even else -27, 28)
        variance = rng.uniform(3.8, 9.)
        k = rng.uniform(1.35, 2.35)
        amp = .87/(variance*k*k)
        q = k*(1+1/variance)
        a = min(.85, amp*np.exp(k*q/2))
        b = .25*amp**2*(.75)**14*np.exp(2*k*q)
        phase = rng.choice([0, np.pi]) if even else rng.uniform(-np.pi, np.pi)
        u = x*q+phase
        p = np.exp(-x*x/(2*variance))*np.maximum(.001, 1+a*np.cos(u)+b*np.cos(2*u))
        if even:
            p[1:] *= 2
        p /= p.sum()
        model = Loss(x, 14, .19, .11, even, .9988)
        for order in [12, 13]:
            p = model.solve(p, order, 150)
            f = model.energy(p)[0]
            slack = min(model.lc(p)[0])
            print(i, order, 'scaled derivative', f, 'grid slack', slack, flush=True)
            if f < 0:
                if slack >= model.cap - 1:
                    print('Check with Arb', x.tolist(), p.tolist())
                else:
                    print('Rejected by the posterior variance grid')
                break


if __name__ == '__main__':
    explore()
