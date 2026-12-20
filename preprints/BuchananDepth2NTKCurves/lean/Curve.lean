module
public import Problems.BuchananDepth2NTKCurves.Point
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace BuchananDepth2NTKCurves

open Set Real
open scoped ContDiff

private lemma point_norm_sq (a b t : ℝ) : ‖point a b t‖^2 = a^2 + b^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp [point]
  linear_combination a^2 * Real.sin_sq_add_cos_sq t + b^2 * Real.sin_sq_add_cos_sq (2*t)

private lemma point_inj {a b : ℝ} (ha : a ≠ 0) :
    InjOn (point a b) (Icc 0 (3 * π / 2)) := by
  intro x hx y hy he
  have hc : a * cos x = a * cos y := congrArg (fun z : Ambient 4 => z 0) he
  have hs : a * sin x = a * sin y := congrArg (fun z : Ambient 4 => z 1) he
  apply Circle.exp_injOn_Icc (by linarith [Real.pi_pos] : 3 * π / 2 - 0 < 2 * π) hx hy
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_exp, Complex.ext_iff,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
  exact ⟨mul_left_cancel₀ ha hc, mul_left_cancel₀ ha hs⟩

private lemma hasDeriv_coords {f : ℝ → Ambient 4} {w : Ambient 4} {s : ℝ}
    (h : ∀ i, HasDerivAt (fun x => f x i) (w i) s) : HasDerivAt f w s := by
  have H : HasDerivAt (fun x => (f x).ofLp) w.ofLp s := hasDerivAt_pi.mpr h
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt s H

private def arc (a b v s : ℝ) := point a b (s/v)

private def vel (a b v s : ℝ) : Ambient 4 :=
  !₂[(-a/v) * sin (s/v), (a/v) * cos (s/v),
    (-2*b/v) * sin (2*(s/v)), (2*b/v) * cos (2*(s/v))]

private lemma arc_smooth (a b v : ℝ) : ContDiff ℝ ∞ (arc a b v) := by
  apply (contDiff_piLp _).mpr
  intro i
  fin_cases i <;> simp [arc, point] <;> fun_prop

private lemma arc_deriv (a b v : ℝ) : deriv (arc a b v) = vel a b v := by
  funext s
  apply HasDerivAt.deriv
  apply hasDeriv_coords
  intro i
  have h := (hasDerivAt_id' s).div_const v
  have h' := h.const_mul 2
  fin_cases i <;> simp [arc, point, vel]
  · exact (h.cos.const_mul a).congr_deriv (by ring)
  · exact (h.sin.const_mul a).congr_deriv (by ring)
  · exact (h'.cos.const_mul b).congr_deriv (by ring)
  · exact (h'.sin.const_mul b).congr_deriv (by ring)

private lemma vel_deriv (a b v s : ℝ) :
    deriv (vel a b v) s = point (-a/v^2) (-4*b/v^2) (s/v) := by
  apply HasDerivAt.deriv
  apply hasDeriv_coords
  intro i
  have h := (hasDerivAt_id' s).div_const v
  have h' := h.const_mul 2
  fin_cases i <;> simp [vel, point]
  · exact (h.sin.const_mul (-a/v)).congr_deriv (by ring)
  · exact (h.cos.const_mul (a/v)).congr_deriv (by ring)
  · exact (h'.sin.const_mul (-(2*b)/v)).congr_deriv (by ring)
  · exact (h'.cos.const_mul (2*b/v)).congr_deriv (by ring)

private lemma arc_speed (a b v s : ℝ) (hv : 0 < v) (h : v^2 = a^2 + 4*b^2) :
    ‖deriv (arc a b v) s‖ = 1 := by
  rw [arc_deriv, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  simp [vel]
  field_simp
  linear_combination a^2 * Real.sin_sq_add_cos_sq (s/v) +
    4*b^2 * Real.sin_sq_add_cos_sq (s*2/v) - h

private lemma arc_on_sphere {a b : ℝ} (hab : a^2+b^2=1) (v s : ℝ) :
    ‖arc a b v s‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, arc, point_norm_sq, hab, one_pow]

private lemma point_add (a b c d t : ℝ) :
    point a b t + point c d t = point (a+c) (b+d) t := by
  ext i
  fin_cases i <;> simp [point, add_mul]

private lemma arc_curv_const (a b v s : ℝ) :
    ‖deriv (deriv (arc a b v)) s + arc a b v s‖ =
    ‖deriv (deriv (arc a b v)) 0 + arc a b v 0‖ := by
  rw [arc_deriv, vel_deriv, vel_deriv]
  unfold arc
  rw [point_add, point_add, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), point_norm_sq,
    point_norm_sq]

private lemma arc_curv_bound (a b v : ℝ) (hab : a^2+b^2=1) (hv : 1 ≤ v) :
    ‖deriv (deriv (arc a b v)) 0 + arc a b v 0‖ ≤ 10 := by
  apply (norm_add_le _ _).trans
  rw [arc_on_sphere hab, arc_deriv, vel_deriv]
  have hv4 : 1 ≤ v^4 := one_le_pow₀ hv
  have H : ‖point (-a / v ^ 2) (-4 * b / v ^ 2) (0/v)‖ ≤ 4 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4), point_norm_sq]
    have hvp : 0 < v := by linarith
    field_simp
    nlinarith [sq_nonneg a]
  linarith

/-- A simple arc traversing three quarters of the two-frequency curve.
The rescaling of the angle gives speed one, and the curvature is constant. -/
theorem arc_exists (a b : ℝ) (ha : a ≠ 0) (hab : a^2+b^2=1) :
    ∃ M : Curve 4, M.length ≤ 8*Real.pi ∧ (∃ k ≤ (10:ℝ), M.curvatures = {k}) ∧
      ∀ x : Sphere 4, x ∈ M.points ↔ ∃ t ∈ Set.Icc 0 (3*Real.pi/2), x.val = point a b t := by
  let v := Real.sqrt (a^2 + 4*b^2)
  have hv2 : v^2 = a^2 + 4*b^2 := Real.sq_sqrt (by positivity)
  have hv₀ : 0 ≤ v := Real.sqrt_nonneg _
  have hv₁ : 1 ≤ v := by nlinarith [sq_nonneg b]
  have hv : 0 < v := by linarith
  have hv₂ : v ≤ 2 := by nlinarith [sq_nonneg a]
  let T := 3*Real.pi/2
  have hT : 0 < T := by unfold T; positivity
  have hL := mul_pos hT hv
  have ht : ∀ s ∈ Icc 0 (T*v), s/v ∈ Icc 0 T :=
    fun _ hs => ⟨div_nonneg hs.1 hv.le, (div_le_iff₀ hv).mpr hs.2⟩
  let M : Curve 4 := {
    length := T*v
    length_pos := hL
    γ := arc a b v
    smooth := arc_smooth a b v
    onSphere := by
      intro s _
      rw [Metric.mem_sphere, dist_zero_right]
      exact arc_on_sphere hab v s
    unitSpeed := fun s _ => arc_speed a b v s hv hv2
    simple := Or.inl (by
      intro x hx y hy hxy
      exact (div_left_inj₀ hv.ne').mp (point_inj ha (ht x hx) (ht y hy) hxy))
  }
  refine ⟨M, ?_, ?_, ?_⟩
  · change T*v ≤ 8*π
    apply (mul_le_mul_of_nonneg_left hv₂ hT.le).trans
    unfold T
    linarith [Real.pi_pos]
  · refine ⟨_, arc_curv_bound a b v hab hv₁, ?_⟩
    ext k
    constructor
    · rintro ⟨s, _, rfl⟩
      exact Set.mem_singleton_iff.mpr (arc_curv_const a b v s)
    · rintro hk
      exact ⟨0, ⟨le_rfl, hL.le⟩, (Set.mem_singleton_iff.mp hk).symm⟩
  · intro x
    constructor
    · rintro ⟨s, hs, he⟩
      exact ⟨s/v, ht s hs, he.symm⟩
    · rintro ⟨t, ht', he⟩
      refine ⟨t*v, ⟨mul_nonneg ht'.1 hv.le, mul_le_mul_of_nonneg_right ht'.2 hv.le⟩, ?_⟩
      change point a b (t*v/v) = x.val
      rw [mul_div_cancel_right₀ _ hv.ne', he]

end BuchananDepth2NTKCurves
end
