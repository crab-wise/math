module

public import Problems.BernsteinStiefelDualRate.Statement

@[expose] public section

namespace BernsteinStiefelDualRate

open scoped Matrix MatrixOrder
open Matrix Unitary

variable {n : ℕ} {A B : Mat n n}

private lemma growth_trace_bounds (h : B.PosSemidef) :
    B.trace ≤ (CFC.sqrt B).trace ^ 2 ∧
    (CFC.sqrt B).trace ^ 2 ≤ (n : ℝ) * B.trace := by
  let P := CFC.sqrt B
  have hP : P.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have h₁ : P.trace = ∑ i, hP.1.eigenvalues i := by
    simpa using hP.1.trace_eq_sum_eigenvalues
  have h₂ : B.trace = ∑ i, hP.1.eigenvalues i ^ 2 := by
    calc
      B.trace = (P ^ 2).trace := by rw [CFC.sq_sqrt B h.nonneg]
      _ = _ := by
        conv_lhs => rw [hP.1.spectral_theorem, ← map_pow, conjStarAlgAut_apply,
          trace_mul_cycle, coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
        simp
  change B.trace ≤ P.trace ^ 2 ∧ P.trace ^ 2 ≤ (n : ℝ) * B.trace
  rw [h₁, h₂]
  refine ⟨Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hP.eigenvalues_nonneg i), ?_⟩
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) hP.1.eigenvalues

private lemma growth_entries_trace (Z : SymMat n) :
    ((entries Z)ᵀ * entries Z).trace = ‖Z‖ ^ 2 := by
  change _ = ‖Z.val‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, entries, of_apply,
    Real.norm_eq_abs, sq_abs]
  simp only [sq]
  rw [Finset.sum_comm]

private lemma growth_gram_trace (h : Aᵀ = -A) (Z : SymMat n) :
    (((A + (2 : ℝ) • entries Z)ᵀ * (A + (2 : ℝ) • entries Z)) + B).trace =
      (Aᵀ * A + B).trace + 4 * ‖Z‖ ^ 2 := by
  have ht : (entries Z)ᵀ = entries Z := by ext i j; exact Z.property j i
  have ht' : ((entries Z)ᵀ * A).trace = (A * entries Z).trace := by
    rw [ht, trace_mul_comm]
  simp only [transpose_add, transpose_smul, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, growth_entries_trace, ht']
  rw [h, neg_mul, trace_neg, neg_mul, trace_neg]
  ring

private lemma growth_gram_pos (h : B.PosDef) (X : Mat n n) :
    (Xᵀ * X + B).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_conjTranspose_mul_self X).add h.posSemidef

lemma objective_sq_bounds (h : Admissible A B) (Z : SymMat n) :
    (Aᵀ * A + B).trace + 4 * ‖Z‖ ^ 2 ≤ objective A B Z ^ 2 ∧
    objective A B Z ^ 2 ≤ (n : ℝ) * ((Aᵀ * A + B).trace + 4 * ‖Z‖ ^ 2) := by
  have hh := growth_trace_bounds (growth_gram_pos h.2.2 (A + (2 : ℝ) • entries Z))
  rw [growth_gram_trace h.2.1] at hh
  exact hh

lemma growth_objective_nonneg (A B : Mat n n) (Z : SymMat n) :
    0 ≤ objective A B Z :=
  (CFC.sqrt_nonneg _).posSemidef.trace_nonneg

lemma objective_coercive_bound (h : Admissible A B) (Z : SymMat n) :
    2 * ‖Z‖ ≤ objective A B Z := by
  apply le_of_sq_le_sq _ (growth_objective_nonneg A B Z)
  calc
    _ = 4 * ‖Z‖ ^ 2 := by ring
    _ ≤ _ := (le_add_of_nonneg_left (growth_gram_pos h.2.2 A).trace_nonneg).trans
      (objective_sq_bounds h Z).1

lemma exists_min_of_continuous (h : Admissible A B) (hf : Continuous (objective A B)) :
    ∃ Z : SymMat n, IsMinOn (objective A B) Set.univ Z := by
  let K := Metric.closedBall (0 : SymMat n) (objective A B 0)
  have h0 : 0 ∈ K := Metric.mem_closedBall_self (growth_objective_nonneg A B 0)
  obtain ⟨Z, _, hZ⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_, h0⟩ hf.continuousOn
  refine ⟨Z, isMinOn_univ_iff.mpr fun X => ?_⟩
  by_cases hx : X ∈ K
  · exact hZ hx
  · have hx' : objective A B 0 < ‖X‖ := by
      simpa [K, Metric.mem_closedBall] using hx
    exact (hZ h0).trans (by linarith [norm_nonneg X, objective_coercive_bound h X])

private lemma growth_nontrivial (hn : 1 ≤ n) : Nontrivial (SymMat n) := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨⟨symSum (1 : Mat n n), 0, fun h => ?_⟩⟩
  have hh := congrArg (fun X : SymMat n => X.val (i,i)) h
  change (1 : Mat n n) i i + (1 : Mat n n) i i = (0 : ℝ) at hh
  norm_num at hh

/-- The trace grows at most linearly along every sufficiently long displacement. -/
lemma noGlobalGrowth (h : Admissible A B) (Z : SymMat n) : NoGlobalGrowth A B Z := by
  rintro ⟨c, hc, hq⟩
  let D := (Aᵀ * A + B).trace
  have hD : 0 ≤ D := (growth_gram_pos h.2.2 A).trace_nonneg
  let L := Real.sqrt ((n : ℝ) * (D + 16))
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  let t := ‖Z‖ + L / (c / 2) + 1
  have hc' : 0 < c / 2 := by positivity
  have ht : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have htz : ‖Z‖ ≤ t := by
    unfold t
    linarith [div_nonneg hL hc'.le]
  have htl : L < c / 2 * t := by
    rw [mul_comm, ← div_lt_iff₀ hc']
    unfold t
    linarith [norm_nonneg Z]
  have ht0 : 0 < t := by linarith
  have := growth_nontrivial h.1
  obtain ⟨U, hu⟩ := exists_norm_eq (SymMat n) ht0.le
  have hu' : ‖Z + U‖ ≤ 2 * t := (norm_add_le _ _).trans (by linarith)
  have hub : objective A B (Z + U) ≤ L * t := by
    apply le_of_sq_le_sq _ (mul_nonneg hL ht0.le)
    refine (objective_sq_bounds h _).2.trans ?_
    rw [mul_pow, show L ^ 2 = (n : ℝ) * (D + 16) from Real.sq_sqrt (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have hu2 := pow_le_pow_left₀ (norm_nonneg _) hu' 2
    change D + _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left ht2 hD]
  have hlb := hq (Z + U)
  rw [add_sub_cancel_left, hu] at hlb
  nlinarith [growth_objective_nonneg A B Z, mul_lt_mul_of_pos_right htl ht0]

end BernsteinStiefelDualRate
