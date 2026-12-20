"""Optional numerical derivation of the dyadic parameters from the Phase 1 seed."""
from itertools import product
from refine import Loss, minimize, np


def hunt():
    # The compact seed in compute/compact15.json, recorded here for portability.
    sites = np.array([0, 505, 934, 1432, 1961, 2375, 2874, 3512])/500
    seed = np.array([857, 1148, 869, 293, 185, 69, 6, 1])/5999
    seed[1:] *= 2
    sites = np.rint(sites*128).astype(int)
    print('Positions over 128', sites)
    model = Loss(sites/128, 15, .17, .02, True, .9997)
    q = model.solve(seed, order=12, maxiter=50)
    den = 16384
    best = 0
    # Fix the smallest masses first. Reoptimize the five interior pairs,
    # then enumerate a small integer neighborhood of that optimum.
    for shift in range(-2, 3):
        v = np.rint(q*den/2)
        v[-2] += shift
        v *= 2/den

        def expand(z):
            p = np.r_[0, z, v[-2:]]
            p[0] = 1 - sum(p[1:])
            return p

        def fun(z):
            f, g = model.energy(expand(z))[:2]
            return f*3000, (g[1:-2]-g[0])*3000

        def cons(z, jac=False):
            f, g = model.lc(expand(z))
            return g[:, 1:-2]-g[:, 0:1] if jac else f

        result = minimize(
            fun, v[1:-2], jac=True, method='SLSQP',
            bounds=[(t*.85, t*1.15) for t in v[1:-2]],
            constraints=[dict(type='ineq', fun=cons, jac=lambda u: cons(u, True))],
            options=dict(maxiter=25, ftol=1e-12))
        if result.fun > 2e-4:
            continue
        center = np.rint(result.x*den/2).astype(int)
        offsets = np.asarray(list(product(range(-3, 4), repeat=5)))
        z = (center+offsets)*2/den
        candidates = np.column_stack((1-z.sum(axis=1)-sum(v[-2:]), z,
                                      np.broadcast_to(v[-2:], (len(z), 2))))
        idx = np.where(cons(result.x) < .006)[0]
        g0, g1, g2 = model.C[:, idx, :] @ candidates.T
        ok = np.all(g2/g0-(g1/g0)**2 < model.cap, axis=0)
        for p in candidates[ok]:
            f = model.energy(p)[0]
            if f < best and min(model.lc(p)[0]) > 0:
                best = f
                weights = np.rint(p*den/2).astype(int)
                weights[0] *= 2
                print('Masses over', den, weights, 'estimated score', f)


if __name__ == '__main__':
    hunt()
