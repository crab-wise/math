import Problems.CesistaStiefelAltProj.Length
import Problems.CesistaStiefelAltProj.Excess
import Problems.CesistaStiefelAltProj.Protection
import Problems.CesistaStiefelAltProj.Traces
import Problems.CesistaStiefelAltProj.Scalar

/-!
# Global convergence of the Stiefel alternating projections

Write the tangent projection as `Y = B * H` with B the next iterate. The
operator norm of the discarded normal component cannot increase. Its initial
value ρ is strictly below one, so every H has spectrum in [1 - ρ, 1 + ρ].

The key estimate is `polar_excess`. On an eigenvector with eigenvalue t > 1,
the component of B perpendicular to the columns of W has squared length at
least (t - 1)/4. On that component, the step acts by a factor of 1 - t.
Thus the step squared controls (t - 1)³. The trace identity then also controls
the eigenvalues below one. This gives a finite-length estimate by telescoping
the fourth root of the squared distance to the tangent space.
-/

namespace CesistaStiefelAltProj

open Matrix
open scoped MatrixOrder

variable {m n : ℕ}

section
open scoped Matrix.Norms.L2Operator

/-- One uniform interval bounds the spectra along the entire orbit. -/
theorem orbit_bounds (W A₀ : Mat m n) (hw : W ∈ stiefel m n) (h₀ : A₀ ∈ stiefel m n)
    (hr : ∀ k, (tangentProj W (iterate W A₀ k)).rank = n) :
    let a := iterate W A₀
    (∀ k, a k ∈ stiefel m n) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ k, ∃ H : Mat n n, ∃ hh : H.PosDef,
      tangentProj W (a k) = a (k+1) * H ∧
      δ • (1 : Mat n n) ≤ H ∧ H ≤ (2:ℝ) • (1 : Mat n n) ∧
      (∀ i, δ ≤ hh.isHermitian.eigenvalues i) ∧
      (∀ i, hh.isHermitian.eigenvalues i ≤ 2) ∧
      (∀ i, (hh.isHermitian.eigenvalues i - 1)^3 ≤
        4 * ((a (k+1) - a k)ᵀ * (a (k+1) - a k)).trace) := by
  let a := iterate W A₀
  have hstep (k : ℕ) : a (k+1) ∈ stiefel m n ∧
      ∃ H : Mat n n, H.PosDef ∧ tangentProj W (a k) = a (k+1) * H := by
    have he : a (k+1) = msign (tangentProj W (a k)) :=
      Function.iterate_succ_apply' _ _ _
    rw [he]
    exact polar_spec _ (hr k)
  have ha (k : ℕ) : a k ∈ stiefel m n := by
    cases k with
    | zero => exact h₀
    | succ k => exact (hstep k).1
  let ρ := ‖A₀ - tangentProj W A₀‖
  have hp : ρ < 1 := initial_protection W A₀ hw h₀ (hr 0)
  have hbound (k : ℕ) : ‖a k - tangentProj W (a k)‖ ≤ ρ := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      obtain ⟨hb,H,hh,hy⟩ := hstep k
      refine (next_protection _ _ _ _ hw hb hy).trans
        ((polar_bound _ _ _ (ha k) hb hh).trans ?_)
      rwa [← hy]
  refine ⟨ha, 1-ρ, sub_pos.mpr hp, ?_⟩
  intro k
  obtain ⟨hb,H,hh,hy⟩ := hstep k
  have hnorm : ‖(1 : Mat n n) - H‖ ≤ ρ := by
    refine (polar_bound _ _ _ (ha k) hb hh).trans ?_
    rw [← hy]
    exact hbound k
  obtain ⟨hl,hu⟩ := polar_order H hh ρ hnorm hp
  have he i := (polar_eigen H hh i).trans hnorm
  exact ⟨H,hh,hy,hl,hu,fun i => by linarith [(abs_le.mp (he i)).2],
    fun i => by linarith [(abs_le.mp (he i)).1],
    fun i => polar_excess W _ _ H hw hb hh hy (skew_bound W _ hw (ha k)) i
      ((he i).trans hp.le)⟩

end

open scoped Matrix.Norms.Frobenius

/-- The squared distance to the tangent space decreases sufficiently fast
to force convergence to a single feasible point. -/
theorem solved_positive : TargetConjecture := by
  intro m n _ _ _ W hw A₀ h₀ hr
  obtain ⟨ha,δ,hδ,hs⟩ := orbit_bounds W A₀ hw h₀ hr
  obtain ⟨C,hC,hscalar⟩ := scalar_estimate (n := n) δ hδ
  refine convergence_of_estimates W (iterate W A₀) δ C hw ha hδ hC ?_
  intro k
  let A := iterate W A₀ k
  let B := iterate W A₀ (k+1)
  obtain ⟨H,hh,hy,hl,hu,hlo,hhi,hex⟩ := hs k
  constructor
  · rw [sq_frob]
    exact sufficient_decrease W A B H δ hw (ha k) (ha _) hh hy hl
  obtain ⟨he,ht⟩ := energy_eq_trace W A B H hw (ha k) (ha _) hh hy
  obtain ⟨he',ht'⟩ := spectral_sums H hh
  apply hscalar hh.isHermitian.eigenvalues (energy W A) ‖B-A‖
    (energy_nonneg W A) (norm_nonneg _) hlo hhi
  · rw [sq_frob]
    exact hex
  · rw [← ht', sq_frob]
    linarith only [ht, trace_upper (B-A) H hu]
  · rw [he, he', ht']

end CesistaStiefelAltProj
