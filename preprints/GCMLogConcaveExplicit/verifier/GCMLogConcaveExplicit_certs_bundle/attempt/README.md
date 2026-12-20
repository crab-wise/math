# A log-concave counterexample at order 15

The exact witness is in [boxes.json](boxes.json). Use the heat kernel
\(p_t(x)=(4\pi t)^{-1/2}\exp(-x^2/(4t))\). Define
\[
\mu = \frac{2320\,\delta_0+\sum_{j=1}^7 b_j
(\delta_{a_j/128}+\delta_{-a_j/128})}{16384}.
\]

| \(j\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(a_j\) | 129 | 239 | 367 | 502 | 608 | 736 | 899 |
| \(b_j\) | 3089 | 2364 | 821 | 535 | 203 | 17 | 3 |

The numerator has mass \(2320+2\cdot7032=16384\). Set
\(t_1=8191/16384\), \(\nu=p_{t_1}*\mu\) and \(s_0=1/16384\).
The frozen verifier proves that \(\nu\) is log-concave and that
\[
(-1)^{15}H_\nu^{(15)}(s_0)<-20\,853\,478\,613.
\]

## Reproduction

Run from the problem root with Python and python-flint. The 256-bit check
produces [receipt.json](receipt.json). The bound in the receipt is a **lower**
bound on \(H_\nu^{(15)}(s_0)\), since 15 is odd.

```sh
ASTRA_ARB_PREC=256 python3 -B spec_encoder.py --verify-arb attempt/boxes.json
```

To rebuild the partition and repeat the derivative audit, run

```sh
python3 -B attempt/search.py
python3 -B attempt/audit.py
```

The first command regenerates the certificate after verification. The second
prints [derivatives.json](derivatives.json), with both endpoints rounded
outward after multiplication by \(10^6\). All signed derivatives at orders
6 through 14 are positive for this particular measure at this time.
The minimum over all log-concave measures and times remains unresolved.

## How the bounds work

For each real \(x\), give an atom at \(a\) posterior mass proportional to
\(\mu(\{a\})\exp(-(x-a)^2/(4t_1))\). Differentiating the finite sum gives
\[
(\log\nu)''(x)=\frac{\operatorname{Var}_x(a)-2t_1}{4t_1^2}.
\]
On each of 614 intervals covering \([-12,12]\), Arb bounds the second
moment around a fixed center chosen near the midpoint posterior mean.
This bounds the variance from above. For \(x\ge12\), take the rightmost
atom as center \(c\). The derivative of the second moment is
\(\operatorname{Cov}_x((a-c)^2,a)/(2t_1)\le0\), since the squared
distance decreases with \(a\). The endpoint check therefore covers the
right tail. Reflection gives the left tail, which the verifier also checks.

By the heat semigroup law the required derivative equals
\(H_\mu^{(15)}(1/2)\). For \(g_t=p_t*\mu\), the verifier evaluates the
degree-15 Taylor coefficient of \(g_{t(1+z)}\log g_{t(1+z)}\) in \(z\)
at \(t=1/2\) by the Hermite and logarithm recurrences. Differentiation
under the integral is valid since each time derivative on a compact
positive time interval is bounded by a polynomial times a Gaussian.
Indeed each derivative of \(g_t\) divided by \(g_t\) is a posterior
average of polynomials with bounded coefficients, and \(|\log g_t|\)
grows at most quadratically.

Acb integrates over 48 unit panels in \([-24,24]\), pairing reflected
panels by exact symmetry. A Gaussian moment bound controls both omitted
tails. After multiplying by \(2^{15}15!\), the finite contribution lies
between \(20853478613.0361\) and \(20853478613.0362\), and the total
absolute tail error is below \(4\cdot10^{-6}\).

## Numerical search

The optional scripts use NumPy and SciPy. `dyad.py` rounds the Phase 1
compact support to multiples of \(1/128\), optimizes the masses with
sampled posterior variance constraints, and enumerates nearby integer
weights over \(16384\). `refine.py` explores order 14 using two Fourier
modes under Gaussian envelopes and both symmetric and asymmetric initial
weights. These searches supply candidates only. All certified inequalities
use the frozen verifier and exact input.
