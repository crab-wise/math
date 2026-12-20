module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Alternating projections between the Stiefel manifold and its tangent space

Franz Louis Cesista, [Heuristic Solutions for Steepest Descent on the Stiefel Manifold](https://leloykun.github.io/ponder/steepest-descent-stiefel/)
(2025).
-/

@[expose] public section

namespace CesistaStiefelAltProj

noncomputable section

open Filter
open scoped Matrix MatrixOrder Topology

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- The real Stiefel manifold of matrices with orthonormal columns. -/
def stiefel (m n : ℕ) : Set (Mat m n) := {X | Xᵀ * X = 1}

variable {m n : ℕ}

/-- The tangent space at a Stiefel point `W`. -/
def tangentSpace (W : Mat m n) : Set (Mat m n) :=
  {A | Wᵀ * A + Aᵀ * W = 0}

/-- Frobenius-orthogonal projection onto the tangent space at `W`. -/
def tangentProj (W A : Mat m n) : Mat m n :=
  A - (1 / 2 : ℝ) • (W * (Wᵀ * A + Aᵀ * W))

/-- The unique polar factor for full column rank `X`, using the positive Gram square root. -/
def msign (X : Mat m n) : Mat m n :=
  X * (CFC.sqrt (Xᵀ * X))⁻¹

/-- Starting at `A₀`, apply the tangent projection followed by the polar factor `k` times. -/
def iterate (W A₀ : Mat m n) (k : ℕ) : Mat m n :=
  (fun A => msign (tangentProj W A))^[k] A₀

/-- Every orbit with full column rank at each polar step converges to a single point
of the intersection. A counterexample to the proposed convergence is exactly a
negation of this proposition. -/
def TargetConjecture : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → 2 * n ≤ m →
    ∀ W ∈ stiefel m n, ∀ A₀ ∈ stiefel m n,
      (∀ k : ℕ, (tangentProj W (iterate W A₀ k)).rank = n) →
      ∃ L ∈ stiefel m n ∩ tangentSpace W, Tendsto (iterate W A₀) atTop (𝓝 L)

end

end CesistaStiefelAltProj
