module

public import Problems.BernsteinStiefelDualRate.Base
public import Problems.BernsteinStiefelDualRate.Sharp
public import Problems.BernsteinStiefelDualRate.Hessian
public import Problems.BernsteinStiefelDualRate.Plane

@[expose] public section

namespace BernsteinStiefelDualRate
noncomputable section
open scoped Matrix MatrixOrder RealInnerProductSpace
open Matrix

theorem minimizer_hessian_bound {n : ℕ} {A B : Mat n n} {Z : SymMat n}
    (h : Admissible A B) (hz : IsMinOn (objective A B) Set.univ Z) (H : SymMat n) :
    curvatureBound (sigma B) (beta B) (opNorm A) * ‖H‖ ^ 2 ≤ ⟪H, hessian A B Z H⟫ := by
  let q := Real.sqrt (sigma B ^ 2 + opNorm A ^ 2)
  let r := sigma B / q
  have hs := sigma_positive h
  have hq : 0 < q := by unfold q; positivity
  have hr : 0 < r := div_pos hs hq
  have hb := beta_positive h
  obtain ⟨hk, hk'⟩ := stationary_defect h hz
  have hu := rad_bound h hr hk
  have he : curvatureBound (sigma B) (beta B) (opNorm A) = 4 * r ^ 2 / (beta B / r) := by
    change 4 * sigma B ^ 3 / (beta B * q ^ 3) = _
    unfold r
    field_simp
  rw [he]
  exact hessian_lower h (div_pos hb hr) hu hk' H

theorem minimizer_sharp_modulus {n : ℕ} {A B : Mat n n} {Z : SymMat n}
    (h : Admissible A B) (hz : IsMinOn (objective A B) Set.univ Z) :
    ∃ μ : ℝ, curvatureBound (sigma B) (beta B) (opNorm A) ≤ μ ∧ SharpLocalModulus A B Z μ :=
  sharp_of_hessian h.1 (objective_contDiff h) (minimizer_hessian_bound h hz)

theorem no_singular_example : ¬ SingularExample := by
  rintro ⟨n, A, B, Z, H, h, hz, hn, he⟩
  have hl := minimizer_hessian_bound h hz H
  rw [he, inner_zero_right] at hl
  exact (mul_pos (curvatureBound_pos h) (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hl

theorem solved_positive : BernsteinStiefelDualRate.TargetConjecture :=
  target_of_local_modulus fun _ _ _ h _ hz => minimizer_sharp_modulus h hz

theorem positive_curvature : PositiveCurvature :=
  solved_positive.2.2.resolve_right no_singular_example

end
end BernsteinStiefelDualRate
