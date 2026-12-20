module

public import Problems.BernsteinStiefelDualRate.Rate
public import Problems.BernsteinStiefelDualRate.Smooth
public import Problems.BernsteinStiefelDualRate.Polar
public import Problems.BernsteinStiefelDualRate.Growth

@[expose] public section

namespace BernsteinStiefelDualRate
noncomputable section
open scoped Matrix MatrixOrder RealInnerProductSpace ContDiff
open Matrix
variable {m n : ℕ}

theorem objective_min {A B : Mat n n} (h : Admissible A B) :
    ∃ Z : SymMat n, IsMinOn (objective A B) Set.univ Z :=
  exists_min_of_continuous h (continuous_iff_continuousAt.mpr
    fun Z => (objective_gradient h Z).continuousAt)

theorem global_bounds {A B : Mat n n} (h : Admissible A B)
    : GlobalBounds A B :=
  ⟨sigma_positive h, div_pos (by norm_num) (sigma_positive h), objective_contDiff h, objective_convex h,
    objective_lipschitz h, objective_min h⟩

variable {W G : Mat m n}

theorem translated_parallel (hw : Wᵀ * W = 1) (Z : SymMat n) :
    Wᵀ * shifted W G (initial W G + Z) = arg (skewPart W G) Z := by
  have e : entries (initial W G + Z) =
      (-1/4 : ℝ) • (Wᵀ * G + (Wᵀ * G)ᵀ) + entries Z := rfl
  unfold shifted arg skewPart
  rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hw, Matrix.one_mul, e,
    transpose_mul, transpose_transpose]
  module

theorem normal_invariant (hw : Wᵀ * W = 1) (L : SymMat n) :
    normalGram W (shifted W G L) = normalGram W G := by
  have e : (1 - W * Wᵀ) * W = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hw, Matrix.mul_one, sub_self]
  have e' : Wᵀ * (1 - W * Wᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hw, Matrix.one_mul, sub_self]
  unfold normalGram shifted
  rw [transpose_add, transpose_smul, transpose_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_assoc _ Wᵀ, e', Matrix.mul_zero, smul_zero, add_zero, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_assoc Gᵀ _ (W * _), ← Matrix.mul_assoc _ W, e,
    Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero]

theorem translated_gram (hw : Wᵀ * W = 1) (Z : SymMat n) :
    let Y := shifted W G (initial W G + Z)
    let X := arg (skewPart W G) Z
    Yᵀ * Y = Xᵀ * X + normalGram W G := by
  dsimp only
  rw [← translated_parallel hw, ← normal_invariant (G := G) hw (initial W G + Z)]
  unfold normalGram
  rw [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    ← Matrix.mul_assoc _ W, ← Matrix.mul_assoc, add_sub_cancel]

theorem stiefel_reduction : StiefelReduction := by
  intro m n hn _ W G hw hb
  dsimp only
  have ha : Admissible (skewPart W G) (normalGram W G) := by
    refine ⟨hn, ?_, hb⟩
    unfold skewPart
    rw [transpose_smul, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, ← neg_sub (Wᵀ * G), smul_neg]
  have fe (Z : SymMat n) : dualObjective W G (initial W G + Z) =
      objective (skewPart W G) (normalGram W G) Z := by
    unfold dualObjective nuclearNorm
    rw [translated_gram hw]
    rfl
  have ge (Z : SymMat n) : gradient (objective (skewPart W G) (normalGram W G)) Z =
      dualGradient W G (initial W G + Z) := by
    rw [(objective_gradient ha Z).gradient]
    unfold dualGradient msign
    rw [← Matrix.mul_assoc, translated_parallel hw, translated_gram hw]
    rfl
  refine ⟨ha, fun Z => ⟨fe Z, ?_, ge Z⟩, ?_⟩
  · rw [← ge, (objective_gradient ha Z).gradient]
    have hg := objective_gradient ha Z
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero] at hg ⊢
    simp only [add_assoc (initial W G), fe]
    exact hg
  · intro α k
    unfold dualIterate iterate
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      unfold step
      rw [ge, add_sub_assoc]


variable {A B : Mat n n}

theorem beta_positive (h : Admissible A B) : 0 < beta B := by
  have : Nonempty (Fin n) := ⟨⟨0,h.1⟩⟩
  apply Real.sqrt_pos.mpr
  apply h.2.2.isStrictlyPositive.spectrum_pos
  rw [h.2.2.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).isCompact.sSup_mem (Set.range_nonempty _)

theorem curvatureBound_pos (h : Admissible A B) :
    0 < curvatureBound (sigma B) (beta B) (opNorm A) := by
  have hs := sigma_positive h
  have hb := beta_positive h
  unfold curvatureBound
  positivity

/-- It remains to identify and lower-bound the local strong convexity modulus. -/
theorem target_of_local_modulus
    (local_bound : ∀ (n : ℕ) (A B : Mat n n), Admissible A B →
      ∀ Z : SymMat n, IsMinOn (objective A B) Set.univ Z →
      ∃ μ : ℝ, curvatureBound (sigma B) (beta B) (opNorm A) ≤ μ ∧
        SharpLocalModulus A B Z μ) : TargetConjecture := by
  refine ⟨stiefel_reduction, fun _ _ _ h => global_bounds h, Or.inl ?_⟩
  intro n A B h
  refine ⟨curvatureBound_pos h, fun Z hz => ⟨noGlobalGrowth h Z, ?_⟩⟩
  obtain ⟨μ,hμ,hs⟩ := local_bound n A B h Z hz
  exact ⟨μ,hμ,hs,linearRate_of_sharp (global_bounds h) hz
    (lt_of_lt_of_le (curvatureBound_pos h) hμ) hs⟩


section Normal
variable {ι : Type} [Fintype ι]

theorem polar_test (D E : Matrix ι (Fin n) ℝ) (P : Mat n n) (hp : P.PosDef) :
    2 * (Eᵀ * (D * P)).trace - (Eᵀ * E * P).trace ≤ (Dᵀ * D * P).trace := by
  have tp : Pᵀ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq
  have e : (Dᵀ * E * P).trace = (Eᵀ * D * P).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, tp, trace_mul_comm]
  have u := (hp.posSemidef.mul_mul_conjTranspose_same (D - E)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, trace_mul_cycle] at u
  simp only [transpose_sub, Matrix.mul_sub, Matrix.sub_mul, trace_sub, e] at u
  rw [← Matrix.mul_assoc]
  linarith

/-- For the Hessian lower bound take E proportional to the orthogonal projection of
the stacked increment off the column space of the base frame. -/
theorem normal_lower (h : Admissible A B) (Z T : SymMat n)
    (E : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (he : Eᵀ * frame A B Z = 0) :
    2 * (Eᵀ * (stack A B T - stack A B Z)).trace - (Eᵀ * E * rad A B T).trace ≤
    2 * (objective A B T - objective A B Z - ⟪gradForm A B Z, T - Z⟫) := by
  obtain ⟨hz,ez⟩ := frame_orth h Z
  obtain ⟨ht,et⟩ := frame_orth h T
  have w := polar_test (frame A B T - frame A B Z) E _ (rad_pos h T)
  rw [polar_gap _ _ (rad A B T) hz ht (root_symm _), et, Matrix.sub_mul, et,
    Matrix.mul_sub, ← Matrix.mul_assoc Eᵀ, he, Matrix.zero_mul, sub_zero] at w
  have eq : (frame A B Z)ᵀ * stack A B Z = rad A B Z := by
    rw [← ez, ← Matrix.mul_assoc, hz, one_mul]
  have en : Eᵀ * stack A B Z = 0 := by rw [← ez, ← Matrix.mul_assoc, he, Matrix.zero_mul]
  rw [Matrix.mul_sub, en, sub_zero, ← frame_pair, Matrix.mul_sub, eq, trace_sub]
  change _ ≤ 2 * ((rad A B T).trace - (rad A B Z).trace - _)
  linarith only [w]


theorem projected_lower (h : Admissible A B) (Z T : SymMat n)
    (c : ℝ) (hc : 0 < c) (hr : rad A B T ≤ c • (1 : Mat n n)) :
    let K := stack A B T - stack A B Z
    let U := frame A B Z
    (Kᵀ * K).trace - ((Uᵀ * K)ᵀ * (Uᵀ * K)).trace ≤
      c * (2 * (objective A B T - objective A B Z - ⟪gradForm A B Z, T - Z⟫)) := by
  intro K U
  let D := K - U * (Uᵀ * K)
  have hu : Uᵀ * U = 1 := (frame_orth h Z).1
  have e : Dᵀ * U = 0 := by
    unfold D
    rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, hu,
      Matrix.mul_one, transpose_mul, transpose_transpose, sub_self]
  have eq : Dᵀ * D = Dᵀ * K := by
    conv => lhs; rhs; unfold D
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.zero_mul, sub_zero]
  have v := normal_lower h Z T (c⁻¹ • D) (by rw [transpose_smul, Matrix.smul_mul]; exact
    (show c⁻¹ • (Dᵀ * U) = 0 by rw [e, smul_zero]))
  have w := ((sub_nonneg.mpr hr).posSemidef.mul_mul_conjTranspose_same D).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, trace_mul_cycle, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, eq] at w
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, eq] at v
  have a : (Dᵀ * K).trace = (Kᵀ * K).trace - ((Uᵀ * K)ᵀ * (Uᵀ * K)).trace := by
    unfold D
    rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, trace_sub]
  rw [← a]
  field_simp at v
  apply le_of_mul_le_mul_left _ hc
  unfold K at *
  linarith only [v,w]

end Normal
end
end BernsteinStiefelDualRate
