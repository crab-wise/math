module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Depth two versus polynomial depth for separation on the sphere

Wang, Buchanan, Gilboa and Wright, *Deep Networks Provably Classify Data on
Curves* (2021), §5, https://arxiv.org/abs/2107.14324.

We state the question for unit-margin RKHS separators. The geometry here uses
the minimum angle between classes on the full sphere. There is no additional
spherical-cap condition or bound on near self-intersections.
-/

@[expose] public noncomputable section

namespace BuchananDepth2NTKCurves

open Filter Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Sphere (d : ℕ) := ↥(Metric.sphere (0 : Ambient d) 1)

variable {d : ℕ}

/-- Great-circle distance on the unit sphere. -/
def geodesicDist (x y : Sphere d) : ℝ :=
  Real.arccos ⟪x.val, y.val⟫

/-- An arc-length parametrization on a compact interval, with a smooth
extension for taking derivatives at the endpoints. Simple closed curves
use a periodic parametrization, injective over one half-open period. -/
structure Curve (d : ℕ) where
  length : ℝ
  length_pos : 0 < length
  γ : ℝ → Ambient d
  smooth : ContDiff ℝ ∞ γ
  onSphere : ∀ s ∈ Icc 0 length, γ s ∈ Metric.sphere (0 : Ambient d) 1
  unitSpeed : ∀ s ∈ Icc 0 length, ‖deriv γ s‖ = 1
  simple : InjOn γ (Icc 0 length) ∨
    (Function.Periodic γ length ∧ InjOn γ (Ico 0 length))

def Curve.points (M : Curve d) : Set (Sphere d) :=
  {x | x.val ∈ M.γ '' Icc 0 M.length}

/-- For a unit-speed spherical curve the normal component of acceleration
is `-γ(s)`, so the tangential component is `γ''(s) + γ(s)`. -/
def Curve.curvatures (M : Curve d) : Set ℝ :=
  (fun s => ‖deriv (deriv M.γ) s + M.γ s‖) '' Icc 0 M.length

/-- The separation and curvature are the actual extrema for this pair.
The ambient dimension can vary while both classes are one-dimensional. -/
structure CurvePair where
  d : ℕ
  plus : Curve d
  minus : Curve d
  disjoint : Disjoint plus.points minus.points
  Δ : ℝ
  Δ_pos : 0 < Δ
  min_dist : IsLeast (image2 geodesicDist plus.points minus.points) Δ
  κ : ℝ
  max_curvature : IsGreatest (plus.curvatures ∪ minus.curvatures) κ

def CurvePair.length (P : CurvePair) : ℝ := P.plus.length + P.minus.length

/-! ## Infinite-width homogeneous ReLU NTK

We count the linear readout in the depth and use the variance-preserving
ReLU scaling of Bietti and Bach, *Deep Equals Shallow for ReLU Networks
in Kernel Regimes*, equations (4) and (7), https://arxiv.org/abs/2009.14397.
-/

def reluCov (t : ℝ) : ℝ :=
  (Real.sqrt (1 - t ^ 2) + (Real.pi - Real.arccos t) * t) / Real.pi

def reluDerivCov (t : ℝ) : ℝ :=
  (Real.pi - Real.arccos t) / Real.pi

/-- Covariance and tangent kernel after `h` hidden ReLU layers, starting
with the linear kernel for both entries. All weight matrices are trained. -/
def kernelRec (t : ℝ) : ℕ → ℝ × ℝ
  | 0 => (t, t)
  | h + 1 =>
    let (q, θ) := kernelRec t h
    (reluCov q, reluCov q + θ * reluDerivCov q)

/-- At depth two this gives `reluCov t + t * reluDerivCov t`. -/
def theta (L : ℕ) (x y : Sphere d) : ℝ :=
  (kernelRec ⟪x.val, y.val⟫ (L - 1)).2

/-! ## Unit-margin separator cost -/

/-- The closed RKHS ball criterion. The kernel `r² Θ - f ⊗ f` is positive
semidefinite exactly when `f ∈ H(Θ)` and `‖f‖ ≤ r`. Mathlib tests all finitely
supported coefficients on the entire sphere. Equivalently, evaluation
`∑ aᵢ Θ(·, xᵢ) ↦ ∑ aᵢ f(xᵢ)` has operator norm at most `r` on the span of
the kernel sections, and hence extends to its Hilbert completion. -/
def inRKHSBall (L : ℕ) (f : Sphere d → ℝ) (r : ℝ≥0) : Prop :=
  (Matrix.of fun x y : Sphere d => (r : ℝ) ^ 2 * theta L x y - f x * f y).PosSemidef

/-- The RKHS norm, extended by infinity off the RKHS. -/
def rkhsNorm (L : ℕ) (f : Sphere d → ℝ) : ℝ≥0∞ :=
  ⨅ r : ℝ≥0, ⨅ _ : inRKHSBall L f r, (r : ℝ≥0∞)

def Separates (P : CurvePair) (f : Sphere P.d → ℝ) : Prop :=
  (∀ x ∈ P.plus.points, 1 ≤ f x) ∧ (∀ x ∈ P.minus.points, f x ≤ -1)

/-- Infimum over all unit-margin separators, equal to infinity if none
belongs to the depth-`L` RKHS. -/
def CurvePair.cost (P : CurvePair) (L : ℕ) : ℝ≥0∞ :=
  ⨅ f : Sphere P.d → ℝ, ⨅ _ : Separates P f, rkhsNorm L f

/-! ## Polynomial comparison

On nonnegative parameters every polynomial is majorized by some
`C * (1 + sum of parameters)^k`, itself a polynomial. -/

def CurvePair.depthScale (P : CurvePair) : ℝ := 1 + P.Δ⁻¹ + P.κ

def CurvePair.size (P : CurvePair) : ℝ := P.depthScale + P.length

/-- The uniform sufficiency alternative. For each polynomial depth budget,
one polynomial factor works for all curve pairs, dimensions and allowed depths. -/
def DepthTwoSuffices : Prop :=
  ∀ (A : ℝ) (m : ℕ), 0 < A →
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (P : CurvePair) (L : ℕ), 2 ≤ L → (L : ℝ) ≤ A * P.depthScale ^ m →
        P.cost 2 ≤ ENNReal.ofReal (C * P.size ^ k) * P.cost L

/-- The separation side of the open question. Along one family with
uniformly bounded length and curvature and with Δ tending to zero, a
polynomially bounded depth has polynomial separator cost. The depth-two
cost eventually exceeds every polynomial in 1/Δ times that deep cost.
Multiplication avoids division of extended reals. -/
def TargetConjecture : Prop :=
  ∃ (P : ℕ → CurvePair) (L : ℕ → ℕ),
    (∃ B : ℝ, ∀ n, (P n).length ≤ B ∧ (P n).κ ≤ B) ∧
    Tendsto (fun n => (P n).Δ) atTop (𝓝 0) ∧
    (∃ (A : ℝ) (m : ℕ), 0 < A ∧ ∀ n,
      2 ≤ L n ∧ (L n : ℝ) ≤ A * (P n).depthScale ^ m ∧
      0 < (P n).cost (L n) ∧
      (P n).cost (L n) ≤ ENNReal.ofReal (A * (P n).size ^ m)) ∧
    ∀ (C : ℝ) (k : ℕ), 0 < C → ∀ᶠ n in atTop,
      ENNReal.ofReal (C * ((P n).Δ⁻¹) ^ k) * (P n).cost (L n) < (P n).cost 2

end BuchananDepth2NTKCurves

end
