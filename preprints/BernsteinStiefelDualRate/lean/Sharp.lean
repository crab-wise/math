module

public import Problems.BernsteinStiefelDualRate.Rate
public import Problems.BernsteinStiefelDualRate.Growth
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

@[expose] public section

namespace BernsteinStiefelDualRate

noncomputable section

open scoped RealInnerProductSpace ContDiff
open Filter Topology

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ}

/-- Along a line, subtracting the quadratic shifts the second derivative by the
    proposed modulus times the squared speed. -/
private theorem line_second (hf : ContDiff ℝ ∞ f) (c : ℝ) (x y : E) :
    let l := AffineMap.lineMap (k := ℝ) x y
    let g := (fun u => f u - c / 2 * ‖u‖ ^ 2) ∘ l
    Differentiable ℝ g ∧ ∀ t : ℝ, HasDerivAt (deriv g)
      (⟪y - x, fderiv ℝ (gradient f) (l t) (y - x)⟫ - c * ‖y - x‖ ^ 2) t := by
  intro l g
  let v := y - x
  have hl (t : ℝ) : HasDerivAt l v t := by
    rw [show ⇑l = fun a : ℝ => a • v + x by ext; simp [l, v, AffineMap.lineMap_apply_module']]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).add_const x
  have hd (t : ℝ) : HasDerivAt g
      (⟪gradient f (l t), v⟫ - c * ⟪l t, v⟫) t := by
    have hd' : HasDerivAt (f ∘ l) ⟪gradient f (l t), v⟫ t := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      exact (hf.differentiable (by simp) (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
    rw [show c * ⟪l t, v⟫ = c / 2 * (2 * ⟪l t, v⟫) by ring]
    exact hd'.sub ((hl t).norm_sq.const_mul (c / 2))
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  rw [show deriv g = _ from funext (fun t => (hd t).deriv)]
  intro t
  have hg := (gradient_derivative_symmetric hf (l t)).1.comp_hasDerivAt t (hl t)
  have h := (HasDerivAt.inner ℝ hg (hasDerivAt_const t v)).sub
    ((HasDerivAt.inner ℝ (hl t) (hasDerivAt_const t v)).const_mul c)
  simp only [Function.comp_apply, inner_zero_right, zero_add, real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm v (fderiv ℝ (gradient f) (l t) v)] at h
  exact h

private theorem strong_iff_hessian (hf : ContDiff ℝ ∞ f) {s : Set E}
    (hs : Convex ℝ s) (ho : IsOpen s) (c : ℝ) :
    StrongConvexOn s c f ↔
    ∀ x ∈ s, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient f) x v⟫ := by
  rw [strongConvexOn_iff_convex]
  constructor
  · intro hc x hx v
    let l := AffineMap.lineMap (k := ℝ) x (v + x)
    have hl : (0 : ℝ) ∈ l ⁻¹' s := by simpa [l] using hx
    have hn : l ⁻¹' s ∈ 𝓝 (0 : ℝ) := (ho.preimage AffineMap.lineMap_continuous).mem_nhds hl
    obtain ⟨hd, hd'⟩ := line_second hf c x (v + x)
    have h := ((hc.comp_affineMap l).monotoneOn_deriv
      (fun t _ => hd t)).derivWithin_nonneg (x := 0)
    rw [derivWithin_of_mem_nhds hn, (hd' 0).deriv] at h
    simpa [l, sub_nonneg] using h
  · intro hc
    refine ⟨hs, ?_⟩
    intro x hx y hy a b ha hb hab
    let l := AffineMap.lineMap (k := ℝ) x y
    let g := (fun u => f u - c / 2 * ‖u‖ ^ 2) ∘ l
    obtain ⟨hd, hd'⟩ := line_second hf c x y
    have hg : ConvexOn ℝ (l ⁻¹' s) g := by
      refine convexOn_of_deriv2_nonneg' (hs.affine_preimage l) hd.differentiableOn
        (fun t _ => (hd' t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      change 0 ≤ deriv (deriv g) t
      rw [(hd' t).deriv]
      exact sub_nonneg.mpr (hc (l t) ht (y - x))
    have h0 : (0 : ℝ) ∈ l ⁻¹' s := by simpa [l] using hx
    have h1 : (1 : ℝ) ∈ l ⁻¹' s := by simpa [l] using hy
    have h := hg.2 h0 h1 ha hb hab
    simp only [g, Function.comp_apply, Convex.combo_affine_apply hab] at h
    simpa only [l, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using h

omit [CompleteSpace E] in
private theorem lower_of_unit {D : E →L[ℝ] E} {c : ℝ}
    (h : ∀ u : E, ‖u‖ = 1 → c ≤ ⟪u, D u⟫) (v : E) :
    c * ‖v‖ ^ 2 ≤ ⟪v, D v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hvu : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  calc
    _ ≤ ⟪u, D u⟫ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (h u hu) (sq_nonneg _)
    _ = ⟪‖v‖ • u, D (‖v‖ • u)⟫ := by
      conv_rhs => rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    _ = _ := by rw [hvu]

private theorem local_strong_of_lt (hf : ContDiff ℝ ∞ f) {z : E} {c μ : ℝ}
    (hμ : ∀ u : E, ‖u‖ = 1 → μ ≤ ⟪u, fderiv ℝ (gradient f) z u⟫)
    (hc : c < μ) : ∃ r : ℝ, 0 < r ∧ StrongConvexOn (Metric.ball z r) c f := by
  let e : StrongDual ℝ E ≃L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have hg : ContDiff ℝ 1 (gradient f) :=
    e.contDiff.comp (hf.fderiv_right (m := 1) (by simp))
  let D := fderiv ℝ (gradient f)
  have hD : Continuous D := hg.continuous_fderiv one_ne_zero
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x := z))
    (μ - c) (sub_pos.mpr hc)
  refine ⟨r, hr, (strong_iff_hessian hf (convex_ball _ _) Metric.isOpen_ball c).mpr ?_⟩
  intro x hx
  apply lower_of_unit
  intro u hu
  have hnorm : ‖D z - D x‖ < μ - c := by
    rw [← dist_eq_norm, dist_comm]
    exact h hx
  have he : ⟪u, D z u⟫ - ⟪u, D x u⟫ ≤ μ - c := calc
    _ = ⟪u, (D z - D x) u⟫ := by rw [← inner_sub_right]; rfl
    _ ≤ ‖u‖ * ‖(D z - D x) u‖ := real_inner_le_norm _ _
    _ ≤ μ - c := by
      rw [hu, one_mul]
      exact ((D z - D x).le_opNorm u).trans (by rw [hu, mul_one]; exact hnorm.le)
  change c ≤ ⟪u, D x u⟫
  have hm : μ ≤ ⟪u, D z u⟫ := hμ u hu
  linarith

end

theorem sharp_of_hessian {n : ℕ} {A B : Mat n n} {Z : SymMat n} {b : ℝ}
    (hn : 1 ≤ n) (hf : ContDiff ℝ ∞ (objective A B))
    (hl : ∀ H : SymMat n, b * ‖H‖ ^ 2 ≤ ⟪H, hessian A B Z H⟫) :
    ∃ μ : ℝ, b ≤ μ ∧ SharpLocalModulus A B Z μ := by
  have hnt : Nontrivial (SymMat n) := by
    let i : Fin n := ⟨0, hn⟩
    refine ⟨⟨symSum (1 : Mat n n), 0, fun h => ?_⟩⟩
    have hh := congrArg (fun X : SymMat n => X.val (i,i)) h
    change (1 : Mat n n) i i + (1 : Mat n n) i i = (0 : ℝ) at hh
    norm_num at hh
  obtain ⟨v, hv⟩ := exists_norm_eq (SymMat n) (zero_le_one : (0 : ℝ) ≤ 1)
  let q (u : SymMat n) := ⟪u, hessian A B Z u⟫
  have hq : Continuous q := continuous_id.inner (hessian A B Z).continuous
  obtain ⟨w, hw, hwq⟩ := (isCompact_sphere (0 : SymMat n) 1).exists_isMinOn
    ⟨v, by simpa [Metric.mem_sphere] using hv⟩ hq.continuousOn
  have hw' : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
  have hm (u : SymMat n) (hu : ‖u‖ = 1) : q w ≤ q u :=
    hwq (by simpa [Metric.mem_sphere] using hu)
  refine ⟨q w, ?_, ⟨⟨w, hw', rfl⟩, ?_⟩, ?_, ?_⟩
  · simpa [hw', q] using hl w
  · rintro _ ⟨u, hu, rfl⟩
    exact hm u hu
  · rintro c ⟨r, hr, hc⟩
    have h := (strong_iff_hessian hf (convex_ball _ _) Metric.isOpen_ball c).mp hc
      Z (Metric.mem_ball_self hr) w
    simpa [hw', q, hessian] using h
  · intro a ha
    exact le_of_forall_lt_imp_le_of_dense fun c hc =>
      ha (local_strong_of_lt hf (z := Z) hm hc)

end
end BernsteinStiefelDualRate
