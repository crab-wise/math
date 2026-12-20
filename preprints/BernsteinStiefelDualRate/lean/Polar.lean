module

public import Problems.BernsteinStiefelDualRate.Statement

@[expose] public section

namespace BernsteinStiefelDualRate
noncomputable section
open scoped Matrix MatrixOrder RealInnerProductSpace
open Matrix
variable {n : ℕ}

theorem sigma_positive {A B : Mat n n} (h : Admissible A B) : 0 < sigma B := by
  have : Nonempty (Fin n) := ⟨⟨0,h.1⟩⟩
  apply Real.sqrt_pos.mpr
  apply h.2.2.isStrictlyPositive.spectrum_pos
  rw [h.2.2.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).isCompact.sInf_mem (Set.range_nonempty _)

theorem root_lower {B C : Mat n n} (hb : B.PosDef) (hc : B ≤ C) :
    sigma B • (1 : Mat n n) ≤ CFC.sqrt C := by
  have hb' := hb.posSemidef.nonneg
  have cc := hb'.trans hc
  have low : algebraMap ℝ (Mat n n) (sInf (spectrum ℝ B)) ≤ B := by
    apply algebraMap_le_of_le_spectrum _ (IsSelfAdjoint.of_nonneg hb')
    intro x hx
    apply csInf_le _ hx
    rw [hb.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).bddBelow
  rw [← Algebra.algebraMap_eq_smul_one]
  apply algebraMap_le_of_le_spectrum _ (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg C))
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ C cc, cfc_map_spectrum (fun x : ℝ => ((NNReal.sqrt x.toNNReal : NNReal) : ℝ)) C (IsSelfAdjoint.of_nonneg cc) (NNReal.continuous_coe.comp (NNReal.continuous_sqrt.comp continuous_real_toNNReal)).continuousOn]
  rintro _ ⟨x,hx,rfl⟩
  have l := (algebraMap_le_iff_le_spectrum (IsSelfAdjoint.of_nonneg cc)).mp (low.trans hc) x hx
  simp only [Real.coe_sqrt]
  exact Real.sqrt_le_sqrt (l.trans (Real.le_coe_toNNReal _))

theorem gram_psd {ι : Type} [Fintype ι] (X : Matrix ι (Fin n) ℝ) :
    (Xᵀ * X).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X

theorem root_symm (C : Mat n n) : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (CFC.sqrt_nonneg C).posSemidef.isHermitian.eq

variable {ι : Type} [Fintype ι]

theorem polar_orth (X : Matrix ι (Fin n) ℝ) (P : Mat n n)
    (hp : P.PosDef) (hs : Xᵀ * X = P * P) :
    (X * P⁻¹)ᵀ * (X * P⁻¹) = 1 ∧ X * P⁻¹ * P = X := by
  have t : Pᵀ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq
  have u := (isUnit_iff_isUnit_det P).mp hp.isStrictlyPositive.isUnit
  constructor
  · rw [transpose_mul, transpose_nonsing_inv, t, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ Xᵀ, hs, ← Matrix.mul_assoc, nonsing_inv_mul P u, one_mul,
        mul_nonsing_inv P u]
  · rw [Matrix.mul_assoc, nonsing_inv_mul P u, Matrix.mul_one]

theorem weighted_trace_lower (D : Matrix ι (Fin n) ℝ) (P : Mat n n) (s : ℝ)
    (h : s • (1 : Mat n n) ≤ P) :
    s * (Dᵀ * D).trace ≤ (Dᵀ * D * P).trace := by
  have e := ((sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same D).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, trace_mul_cycle, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul] at e
  exact sub_nonneg.mp e

/-- Exact remainder of the supporting affine functional at a polar factor U. -/
theorem polar_gap (U V : Matrix ι (Fin n) ℝ) (P : Mat n n)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) (hp : Pᵀ = P) :
    ((V - U)ᵀ * (V - U) * P).trace =
      2 * (P.trace - (Uᵀ * (V * P)).trace) := by
  have e : (Vᵀ * U * P).trace = (Uᵀ * V * P).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hp, trace_mul_comm]
  simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hu, hv, one_mul, trace_sub,
    e, ← Matrix.mul_assoc]
  ring

theorem entries_inner (X Y : SymMat n) :
    ⟪X, Y⟫ = ((entries X)ᵀ * entries Y).trace := by
  rw [Submodule.coe_inner, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [trace, diag, Matrix.mul_apply, entries, mul_comm]

theorem entries_trans (X : SymMat n) : (entries X)ᵀ = entries X :=
  Matrix.ext fun i j => X.property j i

theorem entries_symSum (M : Mat n n) : entries (symSum M) = M + Mᵀ := rfl

theorem symSum_inner (M : Mat n n) (X : SymMat n) :
    ⟪symSum M, X⟫ = 2 * (Mᵀ * entries X).trace := by
  rw [entries_inner, entries_trans, entries_symSum, Matrix.add_mul, trace_add, two_mul]
  conv => lhs; lhs; rw [← trace_transpose, transpose_mul, entries_trans, trace_mul_comm]

theorem symSum_bound (M : Mat n n) :
    ‖symSum M‖ ^ 2 ≤ 4 * (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, entries_inner, entries_symSum]
  have e := (gram_psd (M - Mᵀ)).trace_nonneg
  simp only [transpose_sub, transpose_add, transpose_transpose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, trace_add, trace_sub, trace_mul_comm M Mᵀ] at e ⊢
  linarith

def arg (A : Mat n n) (Z : SymMat n) := A + (2 : ℝ) • entries Z
def rad (A B : Mat n n) (Z : SymMat n) := CFC.sqrt ((arg A Z)ᵀ * arg A Z + B)
def gradForm (A B : Mat n n) (Z : SymMat n) :=
  symSum (arg A Z * (rad A B Z)⁻¹)
def stack (A B : Mat n n) (Z : SymMat n) := fromRows (arg A Z) (CFC.sqrt B)
def frame (A B : Mat n n) (Z : SymMat n) := stack A B Z * (rad A B Z)⁻¹

variable {A B : Mat n n}

theorem rad_pos (h : Admissible A B) (Z : SymMat n) : (rad A B Z).PosDef := by
  apply IsStrictlyPositive.posDef
  apply IsStrictlyPositive.sqrt
  rw [add_comm]
  exact (h.2.2.add_posSemidef (gram_psd _)).isStrictlyPositive

theorem frame_orth (h : Admissible A B) (Z : SymMat n) :
    (frame A B Z)ᵀ * frame A B Z = 1 ∧ frame A B Z * rad A B Z = stack A B Z := by
  apply polar_orth _ _ (rad_pos h Z)
  unfold stack rad
  rw [transpose_fromRows, fromCols_mul_fromRows, root_symm,
    CFC.sqrt_mul_sqrt_self _ h.2.2.posSemidef.nonneg,
    CFC.sqrt_mul_sqrt_self _ (add_nonneg (gram_psd _).nonneg h.2.2.posSemidef.nonneg)]

theorem frame_bound (A B : Mat n n) (Z T : SymMat n) :
    ‖gradForm A B T - gradForm A B Z‖ ^ 2 ≤
      4 * ((frame A B T - frame A B Z)ᵀ * (frame A B T - frame A B Z)).trace := by
  let D := arg A T * (rad A B T)⁻¹ - arg A Z * (rad A B Z)⁻¹
  let E := CFC.sqrt B * (rad A B T)⁻¹ - CFC.sqrt B * (rad A B Z)⁻¹
  have e : frame A B T - frame A B Z = fromRows D E := by
    unfold frame stack
    rw [fromRows_mul, fromRows_mul]
    ext i j
    cases i <;> rfl
  have g : gradForm A B T - gradForm A B Z = symSum D := by
    apply Subtype.ext
    ext ⟨i,j⟩
    simp only [gradForm, symSum, D, Submodule.coe_sub, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.sub_apply]
    ring
  rw [e, g, transpose_fromRows, fromCols_mul_fromRows, trace_add]
  exact (symSum_bound D).trans (by linarith [(gram_psd E).trace_nonneg])

theorem frame_pair (A B : Mat n n) (Z T : SymMat n) :
    ((frame A B Z)ᵀ * (stack A B T - stack A B Z)).trace =
    ⟪gradForm A B Z, T - Z⟫ := by
  have d : stack A B T - stack A B Z =
      fromRows ((2 : ℝ) • entries (T - Z)) (0 : Mat n n) := by
    ext i j
    cases i <;> simp [stack, arg, entries, sub_eq_add_neg, mul_add]
    ring
  unfold gradForm frame stack at *
  rw [d, fromRows_mul, transpose_fromRows, fromCols_mul_fromRows, Matrix.mul_zero,
    add_zero, Matrix.mul_smul, trace_smul, smul_eq_mul, symSum_inner]

theorem objective_gap (h : Admissible A B) (Z T : SymMat n) :
    sigma B / 8 * ‖gradForm A B T - gradForm A B Z‖ ^ 2 ≤
    objective A B T - objective A B Z - ⟪gradForm A B Z, T - Z⟫ := by
  have low := root_lower h.2.2 (le_add_of_nonneg_left (gram_psd (arg A T)).nonneg)
  have w := weighted_trace_lower (frame A B T - frame A B Z) (rad A B T) _ low
  obtain ⟨hz,ez⟩ := frame_orth h Z
  obtain ⟨ht,et⟩ := frame_orth h T
  rw [polar_gap _ _ (rad A B T) hz ht (root_symm _), et] at w
  have eq : (frame A B Z)ᵀ * stack A B Z = rad A B Z := by
    rw [← ez, ← Matrix.mul_assoc, hz, one_mul]
  rw [← frame_pair, Matrix.mul_sub, eq, trace_sub]
  change _ ≤ (rad A B T).trace - (rad A B Z).trace - _
  linarith only [w, mul_le_mul_of_nonneg_left (frame_bound A B Z T) (sigma_positive h).le]

theorem support (h : Admissible A B) (Z T : SymMat n) :
    0 ≤ objective A B T - objective A B Z - ⟪gradForm A B Z, T - Z⟫ :=
  le_trans (mul_nonneg (div_nonneg (sigma_positive h).le (by norm_num)) (sq_nonneg _))
    (objective_gap h Z T)

theorem gradForm_lip (h : Admissible A B) (Z T : SymMat n) :
    ‖gradForm A B T - gradForm A B Z‖ ≤ smoothness B * ‖T - Z‖ := by
  have u := objective_gap h T Z
  rw [norm_sub_rev, ← neg_sub T Z, inner_neg_right] at u
  have v := (le_abs_self _).trans (Real.norm_eq_abs _ ▸
    (norm_inner_le_norm (𝕜 := ℝ) (gradForm A B T - gradForm A B Z) (T - Z)))
  rw [inner_sub_left] at v
  have hs := sigma_positive h
  unfold smoothness
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  rcases (norm_nonneg (gradForm A B T - gradForm A B Z)).eq_or_lt with e|e
  · rw [← e, zero_mul]
    positivity
  apply le_of_mul_le_mul_left _ e
  linarith only [v, u, objective_gap h Z T]

theorem objective_gradient (h : Admissible A B) (Z : SymMat n) :
    HasGradientAt (objective A B) (gradForm A B Z) Z := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro c hc
  have hl : 0 < smoothness B := div_pos (by norm_num) (sigma_positive h)
  refine Metric.eventually_nhds_iff.mpr ⟨c / smoothness B, div_pos hc hl, ?_⟩
  intro H hH
  rw [dist_zero_right, lt_div_iff₀ hl, mul_comm] at hH
  have p := support h Z (Z + H)
  have q := support h (Z + H) Z
  have e := gradForm_lip h Z (Z + H)
  rw [add_sub_cancel_left] at p e
  rw [← neg_sub (Z + H) Z, add_sub_cancel_left, inner_neg_right] at q
  have v := (norm_inner_le_norm (𝕜 := ℝ) (gradForm A B (Z + H) - gradForm A B Z) H).trans
    (mul_le_mul_of_nonneg_right (e.trans hH.le) (norm_nonneg _))
  rw [inner_sub_left, Real.norm_eq_abs] at v
  simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_of_nonneg p]
  linarith only [q, (le_abs_self _).trans v]

theorem objective_lipschitz (h : Admissible A B) :
    LipschitzWith (smoothness B).toNNReal (gradient (objective A B)) := by
  apply LipschitzWith.of_dist_le_mul
  intro T Z
  rw [dist_eq_norm, dist_eq_norm, (objective_gradient h T).gradient,
    (objective_gradient h Z).gradient, Real.coe_toNNReal (smoothness B) (div_pos (by norm_num) (sigma_positive h)).le]
  exact gradForm_lip h Z T

theorem objective_convex (h : Admissible A B) : ConvexOn ℝ Set.univ (objective A B) := by
  refine ⟨convex_univ, ?_⟩
  intro X _ Y _ a b ha hb hab
  let T := a • X + b • Y
  have p := support h T X
  have q := support h T Y
  rw [inner_sub_right] at p q
  have e : ⟪gradForm A B T, T⟫ = a * ⟪gradForm A B T, X⟫ + b * ⟪gradForm A B T, Y⟫ := by
    conv => lhs; arg 2; unfold T
    rw [inner_add_right]
    exact congrArg₂ (· + ·) (real_inner_smul_right (gradForm A B T) X a) (real_inner_smul_right (gradForm A B T) Y b)
  simp only [smul_eq_mul]
  change objective A B T ≤ _
  linarith only [mul_nonneg ha p, mul_nonneg hb q, e,
    congrArg (fun r => r * objective A B T) hab, congrArg (fun r => r * ⟪gradForm A B T, T⟫) hab]

end
end BernsteinStiefelDualRate
