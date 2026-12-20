module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Problems.BernsteinStiefelDualRate.Statement
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BernsteinStiefelDualRate

noncomputable section

open scoped RealInnerProductSpace ContDiff
open Filter Topology

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E → E} {D : E →L[ℝ] E} {z : E}

theorem step_bound_eventually (hd : HasFDerivAt T D z) (hz : T z = z)
    {c : ℝ} (hc : ‖D‖ < c) :
    ∀ᶠ x in 𝓝 z, ‖T x - z‖ ≤ c * ‖x - z‖ := by
  filter_upwards [hd.isLittleO.def (sub_pos.mpr hc)] with x hx
  rw [hz] at hx
  calc
    ‖T x - z‖ ≤ ‖D (x - z)‖ + ‖D (x - z) - (T x - z)‖ := norm_le_insert _ _
    _ ≤ ‖D‖ * ‖x - z‖ + (c - ‖D‖) * ‖x - z‖ := by
      rw [norm_sub_rev (D _)]
      exact add_le_add (D.le_opNorm _) hx
    _ = c * ‖x - z‖ := by ring

theorem sharp_step_norm (hd : HasFDerivAt T D z) (hz : T z = z)
    (hw : ∃ w : E, ‖w‖ = 1) :
    IsGLB {c : ℝ | ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball z r,
      ‖T x - z‖ ≤ c * ‖x - z‖} ‖D‖ := by
  constructor
  · rintro c ⟨r, hr, h⟩
    obtain ⟨w, hw⟩ := hw
    have hdw : ‖z + (r/2) • w - z‖ = r/2 := by
      rw [add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
    have hpos := h (z + (r/2) • w) (by
      rw [Metric.mem_ball, dist_eq_norm, hdw]
      exact half_lt_self hr)
    rw [hdw] at hpos
    have hc := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hpos) (half_pos hr)
    apply hd.le_of_lip' hc
    rw [hz]
    exact Metric.eventually_nhds_iff.mpr ⟨r, hr, fun {x} hx => h x hx⟩
  · intro b hb
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
      (step_bound_eventually hd hz (lt_add_of_pos_right ‖D‖ hε))
    exact hb ⟨r, hr, fun _ hx => h hx⟩

theorem geometric_tail (hd : HasFDerivAt T D z) (hz : T z = z)
    {u : ℕ → E} (hs : ∀ k, u (k+1) = T (u k)) (hu : Tendsto u atTop (𝓝 z))
    {c : ℝ} (hc : ‖D‖ < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖u k - z‖ ≤ C * c ^ k := by
  have hc0 := (norm_nonneg _).trans_lt hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (step_bound_eventually hd hz hc))
  let a (k : ℕ) := ‖u k - z‖ / c ^ k
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.range (N+1)) a
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  refine ⟨max 1 (a m), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hfirst (k : ℕ) (hk : k ≤ N) : ‖u k - z‖ ≤ max 1 (a m) * c ^ k :=
    (div_le_iff₀ (pow_pos hc0 k)).mp
      ((hm k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _))
  intro k
  induction k with
  | zero => exact hfirst 0 (Nat.zero_le _)
  | succ k ih =>
    rcases le_or_gt N k with h | h
    · rw [hs, pow_succ, ← mul_assoc]
      exact (hN k h).trans (by rw [mul_comm c]; exact mul_le_mul_of_nonneg_right ih hc0.le)
    · exact hfirst _ h

theorem norm_gradient_step_le {μ L α : ℝ} (ha : 0 < α)
    (hD : D.toLinearMap.IsSymmetric) (hL : ‖D‖ ≤ L)
    (hμ : ∀ x : E, ‖x‖ = 1 → μ ≤ ⟪x, D x⟫) :
    ‖ContinuousLinearMap.id ℝ E - α • D‖ ≤ max |1 - α * μ| |1 - α * L| := by
  let U := ContinuousLinearMap.id ℝ E - α • D
  have hU : U.toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.id.sub (LinearMap.IsSymmetric.smul (c := α) rfl hD)
  rw [U.norm_eq_iSup_rayleighQuotient hU]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx, ContinuousLinearMap.rayleighQuotient, le_max_of_le_left (abs_nonneg _)]
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  have h1 := hμ y hy
  have h2 : ⟪y, D y⟫ ≤ L := calc
    _ ≤ ‖y‖ * ‖D y‖ := real_inner_le_norm _ _
    _ ≤ L := by simpa [hy] using (D.le_opNorm y).trans (mul_le_mul_of_nonneg_right hL
      (norm_nonneg y))
  rw [← U.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hx))]
  change |U.rayleighQuotient y| ≤ _
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    hy, one_pow, div_one]
  change |⟪y - α • D y, y⟫| ≤ _
  rw [inner_sub_left, real_inner_smul_left (D y) y α, real_inner_self_eq_norm_sq, hy, one_pow,
    real_inner_comm y (D y)]
  apply abs_le.mpr
  constructor
  · have hl := (neg_le_abs (1 - α * L)).trans (le_max_right |1 - α * μ| _)
    linarith [mul_le_mul_of_nonneg_left h2 ha.le]
  · have hr := (le_abs_self (1 - α * μ)).trans (le_max_left _ |1 - α * L|)
    linarith [mul_le_mul_of_nonneg_left h1 ha.le]

theorem gradient_derivative_symmetric [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (z : E) :
    HasFDerivAt (gradient f) (fderiv ℝ (gradient f) z) z ∧
    (fderiv ℝ (gradient f) z).toLinearMap.IsSymmetric := by
  have hfd := ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z).hasFDerivAt
  let e : StrongDual ℝ E ≃L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have hg : HasFDerivAt (gradient f) (e.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ f) z)) z := e.hasFDerivAt.comp z hfd
  rw [hg.fderiv]
  refine ⟨hg, ?_⟩
  intro x y
  have hs : IsSymmSndFDerivAt ℝ f z :=
    hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) z x), y⟫ =
    ⟪x, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) z y)⟫
  rw [real_inner_comm _ x, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply, hs]

theorem convex_gradient_derivative_nonneg [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : ConvexOn ℝ Set.univ f) (z v : E) :
    0 ≤ ⟪v, fderiv ℝ (gradient f) z v⟫ := by
  let l := AffineMap.lineMap (k := ℝ) z (v + z)
  have hl (t : ℝ) : HasDerivAt l v t := by
    rw [show ⇑l = fun x : ℝ => x • v + z by ext; simp [l, AffineMap.lineMap_apply_module']]
    simpa [l, AffineMap.lineMap_apply_module', Function.comp_def] using
      (((hasDerivAt_id' t).smul_const v).add_const z)
  have hf' (t : ℝ) : HasDerivAt (f ∘ l) ⟪gradient f (l t), v⟫ t := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    exact (hf.differentiable (by simp) (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hd : Monotone (deriv (f ∘ l)) := fun _ _ h =>
    (hc.comp_affineMap l).monotoneOn_deriv (fun x _ => (hf' x).differentiableAt)
      (Set.mem_univ _) (Set.mem_univ _) h
  rw [show deriv (f ∘ l) = fun t => ⟪gradient f (l t), v⟫ from
    funext (fun t => (hf' t).deriv)] at hd
  have hg := ((gradient_derivative_symmetric hf (l 0)).1.comp_hasDerivAt 0 (hl 0))
  have hh := (HasDerivAt.inner ℝ hg (hasDerivAt_const (0 : ℝ) v)).deriv
  have h := hd.deriv_nonneg (x := 0)
  simp only [Function.comp_apply] at hh
  rw [hh] at h
  simpa [l, real_inner_comm v] using h

theorem tendsto_of_nonexpanding (hd : HasFDerivAt T D z) (hz : T z = z)
    (hD : ‖D‖ < 1) (hlip : LipschitzWith 1 T)
    {u : ℕ → E} (hs : ∀ k, u (k+1) = T (u k)) : Tendsto u atTop (𝓝 z) := by
  obtain ⟨c, hc, hc1⟩ := exists_between hD
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (step_bound_eventually hd hz hc)
  let R := ‖u 0 - z‖
  let t := min 1 (r / (R + 1))
  have hR : 0 ≤ R := norm_nonneg _
  have ht : 0 < t := lt_min zero_lt_one (div_pos hr (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htr : t * R < r := by
    have hh : t * (R + 1) ≤ r := (le_div_iff₀ (by linarith : 0 < R + 1)).mp (min_le_right _ _)
    linarith
  let q := 1 - t + c*t
  have hq : 0 ≤ q := add_nonneg (sub_nonneg.mpr ht1)
    (mul_nonneg ((norm_nonneg _).trans hc.le) ht.le)
  have hq1 : q < 1 := by unfold q; linarith [mul_lt_mul_of_pos_right hc1 ht]
  have he (x y : E) : ‖T x - T y‖ ≤ ‖x - y‖ := by simpa using hlip.norm_sub_le x y
  have hb (k : ℕ) : ‖u k - z‖ ≤ R := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hs]
      exact (show ‖T (u k) - z‖ ≤ ‖u k - z‖ by simpa [hz] using he (u k) z).trans ih
  have hstep (k : ℕ) : ‖u (k+1) - z‖ ≤ q * ‖u k - z‖ := by
    let y := t • (u k - z) + z
    have hy : ‖y - z‖ = t * ‖u k - z‖ := by
      rw [show y = _ from rfl, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hy' : dist y z < r := by
      rw [dist_eq_norm, hy]
      exact (mul_le_mul_of_nonneg_left (hb k) ht.le).trans_lt htr
    have hxy : ‖u k - y‖ = (1-t) * ‖u k - z‖ := by
      rw [show u k - y = (1-t) • (u k - z) by unfold y; rw [sub_smul, one_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
    rw [hs]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T y) _).trans
      ((add_le_add (he _ _) (h hy')).trans ?_)
    rw [hxy, hy]
    unfold q
    exact le_of_eq (by ring)
  have hpow (k : ℕ) : ‖u k - z‖ ≤ q ^ k * R := by
    induction k with
    | zero => simp [R]
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep k).trans (mul_le_mul_of_nonneg_left ih hq)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) hpow
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const R)

end

theorem step_nonexpanding {n : ℕ} {A B : Mat n n} (hg : GlobalBounds A B)
    {α : ℝ} (ha : 0 < α) (haL : α < 2 / smoothness B) :
    LipschitzWith 1 (step A B α) := by
  obtain ⟨_, hL, hf, hc, hlip, _⟩ := hg
  have hstep (x : SymMat n) : HasFDerivAt (step A B α)
      (ContinuousLinearMap.id ℝ (SymMat n) - α • hessian A B x) x :=
    (hasFDerivAt_id x).sub ((gradient_derivative_symmetric hf x).1.const_smul α)
  apply lipschitzWith_of_nnNorm_fderiv_le (fun x => (hstep x).differentiableAt)
  intro x
  rw [(hstep x).fderiv]
  change ‖ContinuousLinearMap.id ℝ (SymMat n) - α • hessian A B x‖ ≤ (1 : ℝ)
  obtain ⟨hd, hsymm⟩ := gradient_derivative_symmetric hf x
  have hbound : ‖hessian A B x‖ ≤ smoothness B := by
    simpa [hessian, Real.coe_toNNReal _ hL.le] using hd.le_of_lipschitz hlip
  apply (norm_gradient_step_le (μ := 0) ha hsymm hbound
    (fun v _ => convex_gradient_derivative_nonneg hf hc x v)).trans
  have h2 := (lt_div_iff₀ hL).mp haL
  rw [max_le_iff, abs_le, abs_le]
  have hp := mul_pos ha hL
  constructor <;> constructor <;> linarith

theorem linearRate_of_sharp {n : ℕ} {A B : Mat n n} {Z : SymMat n} {μ : ℝ}
    (hg : GlobalBounds A B) (hz : IsMinOn (objective A B) Set.univ Z) (hμ : 0 < μ)
    (hsharp : SharpLocalModulus A B Z μ) : LinearRate A B Z μ := by
  have hg' := hg
  obtain ⟨_, hL, hf, _, hlip, _⟩ := hg'
  obtain ⟨hd, hsymm⟩ := gradient_derivative_symmetric hf Z
  have hbound : ‖hessian A B Z‖ ≤ smoothness B := by
    simpa [hessian, Real.coe_toNNReal _ hL.le] using hd.le_of_lipschitz hlip
  obtain ⟨w, hw, hwμ⟩ := hsharp.1.1
  have hμL : μ ≤ smoothness B := calc
    _ = ⟪w, hessian A B Z w⟫ := hwμ
    _ ≤ ‖w‖ * ‖hessian A B Z w‖ := real_inner_le_norm _ _
    _ ≤ smoothness B := by
      simpa [hw] using ((hessian A B Z).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hbound (norm_nonneg w))
  intro α ha haL
  have hfix : step A B α Z = Z := by
    have hzero : gradient (objective A B) Z = 0 := by
      apply (InnerProductSpace.toDual ℝ (SymMat n)).injective
      rw [toDual_gradient, (hz.isLocalMin Filter.univ_mem).fderiv_eq_zero]
      ext v
      change (0 : ℝ) = ⟪(0 : SymMat n), v⟫
      rw [inner_zero_left]
    simp [step, hzero]
  have hstep : HasFDerivAt (step A B α)
      (ContinuousLinearMap.id ℝ (SymMat n) - α • hessian A B Z) Z :=
    (hasFDerivAt_id Z).sub (hd.const_smul α)
  have hρ := norm_gradient_step_le (μ := μ) ha hsymm hbound
    (fun x hx => hsharp.1.2 ⟨x, hx, rfl⟩)
  have hq : max |1 - α * μ| |1 - α * smoothness B| < 1 := by
    have h2 := (lt_div_iff₀ hL).mp haL
    rw [max_lt_iff, abs_lt, abs_lt]
    have h1 := mul_le_mul_of_nonneg_left hμL ha.le
    have hp := mul_pos ha hμ
    constructor <;> constructor <;> linarith
  refine ⟨hρ, hq, sharp_step_norm hstep hfix ⟨w, hw⟩, ?_⟩
  intro c hc _
  have hs (k : ℕ) : iterate A B α (k+1) = step A B α (iterate A B α k) :=
    Function.iterate_succ_apply' _ _ _
  exact geometric_tail hstep hfix hs (tendsto_of_nonexpanding hstep hfix
    (hρ.trans_lt hq) (step_nonexpanding hg ha haL) hs) hc

end
end BernsteinStiefelDualRate
