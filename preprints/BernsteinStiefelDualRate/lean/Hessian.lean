module

public import Problems.BernsteinStiefelDualRate.Base
public import Mathlib.Analysis.Calculus.LHopital

@[expose] public section

namespace BernsteinStiefelDualRate
noncomputable section
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace ContDiff
open Matrix Filter Topology

private theorem tendsto_second_gap {f g : ℝ → ℝ} {u : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g u 0) :
    Tendsto (fun t => 2 * (f t - f 0 - t * g 0) / t ^ 2) (𝓝[≠] 0) (𝓝 u) := by
  have hd (t : ℝ) : HasDerivAt (fun s => 2 * (f s - f 0 - s * g 0)) (2 * (g t - g 0)) t := by
    simpa only [one_mul] using!
      (((hf t).sub_const (f 0)).sub ((hasDerivAt_id' t).mul_const (g 0))).const_mul 2
  have hs (t : ℝ) : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hd)
    (Eventually.of_forall hs) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero ht
  · apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (hd 0).continuousAt.tendsto
  · apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (hs 0).continuousAt.tendsto
  · refine hg.tendsto_slope.congr' (Eventually.of_forall fun t => ?_)
    simp only [slope_def_field, sub_zero, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

variable {n : ℕ} {A B : Mat n n} {Z : SymMat n} {d c : ℝ}

private theorem rad_upper_delta (h : Admissible A B)
    (hr : rad A B Z ≤ c • (1 : Mat n n)) (T : SymMat n) :
    rad A B T ≤ (c + ‖rad A B T - rad A B Z‖) • (1 : Mat n n) := by
  have hs : IsSelfAdjoint (rad A B T - rad A B Z) :=
    (IsSelfAdjoint.of_nonneg (rad_pos h T).posSemidef.nonneg).sub
      (IsSelfAdjoint.of_nonneg (rad_pos h Z).posSemidef.nonneg)
  have hu : rad A B T - rad A B Z ≤
      algebraMap ℝ (Mat n n) ‖rad A B T - rad A B Z‖ :=
    le_algebraMap_of_spectrum_le (fun x hx =>
      (Real.le_norm_self x).trans (spectrum.norm_le_norm_of_mem hx)) hs
  rw [Algebra.algebraMap_eq_smul_one] at hu
  rw [add_smul, add_comm]
  exact (sub_le_iff_le_add.mp hu).trans (add_le_add le_rfl hr)

private theorem trace_projection_lower (K : Mat n n)
    (hk : d • (1 : Mat n n) ≤ 1 - K * Kᵀ) (X : SymMat n) :
    d * ‖X‖ ^ 2 ≤ ((entries X)ᵀ * entries X).trace -
      ((Kᵀ * entries X)ᵀ * (Kᵀ * entries X)).trace := by
  have hl := weighted_trace_lower (entries X)ᵀ _ d hk
  rw [transpose_transpose, Matrix.mul_sub, Matrix.mul_one, trace_sub,
    trace_mul_comm (entries X) (entries X)ᵀ, Matrix.mul_assoc (entries X),
    trace_mul_comm (entries X)] at hl
  rw [← real_inner_self_eq_norm_sq, entries_inner, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc] at hl ⊢
  exact hl

private theorem projected_gap (h : Admissible A B)
    (hc : 0 < c)
    (hk : let K := arg A Z * (rad A B Z)⁻¹; d • (1 : Mat n n) ≤ 1 - K * Kᵀ)
    (T : SymMat n) (hr : rad A B T ≤ c • (1 : Mat n n)) :
    4 * d * ‖T - Z‖ ^ 2 ≤ c * (2 * (objective A B T - objective A B Z -
      ⟪gradForm A B Z, T - Z⟫)) := by
  have hg := projected_lower h Z T c hc hr
  have he : stack A B T - stack A B Z =
      fromRows ((2 : ℝ) • entries (T - Z)) (0 : Mat n n) := by
    ext i j
    cases i <;> simp [stack, arg, entries, sub_eq_add_neg, mul_add]
    ring
  dsimp only at hg
  rw [he] at hg
  unfold frame stack at hg
  simp only [fromRows_mul, transpose_fromRows, fromCols_mul_fromRows,
    Matrix.mul_zero, add_zero, transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul] at hg
  linarith only [hg, trace_projection_lower _ hk (T - Z)]

private theorem line_limit (h : Admissible A B) (Z H : SymMat n) :
    Tendsto (fun t : ℝ => 2 * (objective A B (Z + t • H) - objective A B Z -
      t * ⟪gradForm A B Z, H⟫) / t ^ 2) (𝓝[≠] 0) (𝓝 ⟪H, hessian A B Z H⟫) := by
  let l := fun t : ℝ => Z + t • H
  have hl (t : ℝ) : HasDerivAt l H t := by
    simpa only [l, one_smul] using! (((hasDerivAt_id' t).smul_const H).const_add Z)
  have h0 : l 0 = Z := by simp [l]
  have hf := objective_contDiff h
  have hd (t : ℝ) : HasDerivAt (objective A B ∘ l)
      ⟪gradient (objective A B) (l t), H⟫ t := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    exact (hf.differentiable (by simp) (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hg := (gradient_derivative_symmetric hf (l 0)).1.comp_hasDerivAt 0 (hl 0)
  have hh := HasDerivAt.inner ℝ hg (hasDerivAt_const (0 : ℝ) H)
  simp only [Function.comp_apply, h0, inner_zero_right, zero_add] at hh
  have hu := tendsto_second_gap (g := fun t => ⟪gradient (objective A B) (l t), H⟫) hd hh
  simp only [Function.comp_apply, h0, (objective_gradient h Z).gradient] at hu
  rw [real_inner_comm (hessian A B Z H) H]
  exact hu

/-- The part of a perturbation orthogonal to the stacked frame controls its
second variation, with the radius and frame bounds needed only at the base point. -/
theorem hessian_lower (h : Admissible A B) (hc : 0 < c)
    (hr : rad A B Z ≤ c • (1 : Mat n n))
    (hk : let K := arg A Z * (rad A B Z)⁻¹; d • (1 : Mat n n) ≤ 1 - K * Kᵀ)
    (H : SymMat n) : 4 * d / c * ‖H‖ ^ 2 ≤ ⟪H, hessian A B Z H⟫ := by
  let p := fun t : ℝ => c + ‖rad A B (Z + t • H) - rad A B Z‖
  have hr0 : Continuous (rad A B) := (contDiff_dual_sqrt A h.2.2).continuous
  have hp : Continuous p := by
    unfold p
    exact continuous_const.add (((hr0.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).norm)
  have ht : Tendsto p (𝓝[≠] 0) (𝓝 c) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [show p 0 = c by simp [p]] using hp.continuousAt (x := 0) |>.tendsto
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ c]
  apply ge_of_tendsto (ht.mul (line_limit h Z H))
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht0 : t ≠ 0 := ht'
  have hpc : 0 < p t := add_pos_of_pos_of_nonneg hc (norm_nonneg _)
  have u := projected_gap h hpc hk (Z + t • H) (rad_upper_delta h hr _)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right (gradForm A B Z) H t] at u
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_ne_zero ht0)]
  linarith only [u]

end
end BernsteinStiefelDualRate
