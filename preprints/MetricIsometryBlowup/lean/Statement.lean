import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Finset.Basic

namespace MetricIsometryBlowup

/-- A partial isometry on a finite metric space `(Fin n, M)` is a function `f` defined on a
subset `A : Finset (Fin n)` that preserves distances between all pairs of points in `A`. -/
def IsPartialIsometry {n : ℕ} (M : MetricSpace (Fin n)) (A : Finset (Fin n))
    (f : Fin n → Fin n) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, M.dist (f a) (f b) = M.dist a b

/-- A finite metric space `(Fin m, Mhat)` together with an isometric embedding `ι : Fin n → Fin m`
is a weakly ultrahomogeneous (EPPA) extension of `(Fin n, M)` if every partial isometry on `M`
extends to a global isometry (automorphism) of `(Fin m, Mhat)`. -/
def IsWeaklyUltrahomogeneousExtension {n m : ℕ}
    (M : MetricSpace (Fin n)) (Mhat : MetricSpace (Fin m)) (ι : Fin n → Fin m) : Prop :=
  (∀ x y : Fin n, Mhat.dist (ι x) (ι y) = M.dist x y) ∧
  ∀ (A : Finset (Fin n)) (f : Fin n → Fin n),
    IsPartialIsometry M A f →
    ∃ φ : Fin m ≃ Fin m,
      (∀ u v : Fin m, Mhat.dist (φ u) (φ v) = Mhat.dist u v) ∧
      (∀ a ∈ A, φ (ι a) = ι (f a))

/-- Bubeck, Buchbinder, Coester, and Sellke (ITCS 2021 / arXiv:2009.08266, Section 5 / Open Problem 2):
Does the minimum cardinality of a finite weakly ultrahomogeneous extension of an `n`-point finite
metric space admit an upper bound `f n` depending only on `n` (independent of the aspect ratio `R`)?
A proof of `TargetConjecture` shows the blow-up for general metrics is finite as a function of `n`;
a proof of `¬ TargetConjecture` shows the blow-up is infinite (forcing extension size to grow with
aspect ratio even at a fixed number of points `n`). -/
def TargetConjecture : Prop :=
  ∃ f : ℕ → ℕ, ∀ (n : ℕ) (M : MetricSpace (Fin n)),
    ∃ (m : ℕ) (Mhat : MetricSpace (Fin m)) (ι : Fin n → Fin m),
      m ≤ f n ∧ IsWeaklyUltrahomogeneousExtension M Mhat ι

end MetricIsometryBlowup
