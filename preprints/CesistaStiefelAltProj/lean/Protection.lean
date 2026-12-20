module

public import Problems.CesistaStiefelAltProj.Statement

@[expose] public section
namespace CesistaStiefelAltProj
noncomputable section
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
open Matrix
variable {m n : ℕ}

private lemma norm_stiefel_le (W : Mat m n) (hw : W ∈ stiefel m n) : ‖W‖ ≤ 1 := by
  change Wᵀ * W = 1 at hw
  have he := l2_opNorm_conjTranspose_mul_self W
  rw [conjTranspose_eq_transpose_of_trivial, hw] at he
  have hi : ‖(1 : Mat n n)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp
  nlinarith

private lemma real_transpose_norm (X : Mat m n) : ‖Xᵀ‖ = ‖X‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose X

private lemma proj_tangent (W A : Mat m n) (hw : W ∈ stiefel m n) :
    Wᵀ * tangentProj W A + (tangentProj W A)ᵀ * W = 0 := by
  change Wᵀ * W = 1 at hw
  simp only [tangentProj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    transpose_sub, transpose_smul, transpose_mul, transpose_add, transpose_transpose,
    ← Matrix.mul_assoc Wᵀ W, Matrix.mul_assoc _ Wᵀ W, hw, Matrix.one_mul, Matrix.mul_one]
  module

private lemma remainder_bound (W X : Mat m n) (hw : W ∈ stiefel m n) :
    ‖X - tangentProj W X‖ ≤ ‖X‖ := by
  have h := norm_stiefel_le W hw
  have ht : ‖Wᵀ * X‖ ≤ ‖X‖ := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [real_transpose_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have ht' : ‖Xᵀ * W‖ ≤ ‖X‖ := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [real_transpose_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) h
  rw [tangentProj, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have t := (l2_opNorm_mul W (Wᵀ * X + Xᵀ * W)).trans
    (mul_le_of_le_one_left (norm_nonneg _) h)
  linarith [t.trans (norm_add_le _ _)]

theorem next_protection (W A B : Mat m n) (H : Mat n n)
    (hw : W ∈ stiefel m n) (hb : B ∈ stiefel m n) (hy : tangentProj W A = B * H) :
    ‖B - tangentProj W B‖ ≤ ‖(1 : Mat n n) - H‖ := by
  have ht := proj_tangent W A hw
  have he : B - tangentProj W B =
      (B - tangentProj W A) - tangentProj W (B - tangentProj W A) := by
    generalize tangentProj W A = Y at ht ⊢
    rw [tangentProj, tangentProj,
      sub_sub_cancel, sub_sub_cancel, Matrix.mul_sub, transpose_sub, Matrix.sub_mul,
      sub_add_sub_comm, ht, sub_zero]
  rw [he]
  refine (remainder_bound W _ hw).trans ?_
  rw [hy, show B - B * H = B * (1 - H) by rw [Matrix.mul_sub, Matrix.mul_one]]
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_stiefel_le B hb))

theorem skew_bound (W A : Mat m n) (hw : W ∈ stiefel m n) (ha : A ∈ stiefel m n) :
    ‖Wᵀ * tangentProj W A‖ ≤ 1 := by
  have hu : ‖Wᵀ * A‖ ≤ 1 := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [real_transpose_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_stiefel_le _ hw)).trans (norm_stiefel_le _ ha)
  have hv : ‖Aᵀ * W‖ ≤ 1 := by
    simpa only [transpose_mul, transpose_transpose] using
      (real_transpose_norm (Wᵀ * A)).trans_le hu
  have he : Wᵀ * tangentProj W A = (1 / 2 : ℝ) • (Wᵀ * A - Aᵀ * W) := by
    change Wᵀ * W = 1 at hw
    rw [tangentProj, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc Wᵀ W,
      hw, Matrix.one_mul]
    module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [norm_sub_le (Wᵀ * A) (Aᵀ * W)]

private lemma dot_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i)))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

private lemma full_positive (Y : Mat m n) (hr : Y.rank = n) {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v) := by
  apply dot_pos
  intro he
  obtain ⟨z, hz⟩ := vecMul_surjective_iff_rank_eq_card.mpr
    (show Y.rank = Fintype.card (Fin n) by simpa using hr) v
  change z ᵥ* Y = v at hz
  have hf := dot_pos hv
  have hg : v ⬝ᵥ v = 0 := by
    calc
      _ = (z ᵥ* Y) ⬝ᵥ v := by rw [hz]
      _ = 0 := by rw [← dotProduct_mulVec, he, dotProduct_zero]
  exact hf.ne' hg

private lemma dot_mul_gram (A B : Mat m n) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Aᵀ * B) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma eigen_bound (W A : Mat m n) (hw : W ∈ stiefel m n) (ha : A ∈ stiefel m n)
    (hr : (tangentProj W A).rank = n) (S : Mat n n)
    (hs : S = (1 / 2 : ℝ) • (Wᵀ * A + Aᵀ * W)) (v : Fin n → ℝ) (hv : v ≠ 0)
    (s : ℝ) (he : S *ᵥ v = s • v) : |s| < 1 := by
  change Wᵀ * W = 1 at hw
  change Aᵀ * A = 1 at ha
  have h1 := dot_mul_gram W W v
  have h2 := dot_mul_gram A A v
  rw [hw, one_mulVec] at h1
  rw [ha, one_mulVec] at h2
  have hc := congrArg (fun x => v ⬝ᵥ x) he
  rw [hs, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dot_mul_gram,
    dot_mul_gram, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hc
  have ht : tangentProj W A = A - W * S := by rw [hs, Matrix.mul_smul, tangentProj]
  have hp := full_positive _ hr hv
  rw [ht, sub_mulVec, ← mulVec_mulVec, he, mulVec_smul, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    ← h1, ← h2] at hp
  simp only [smul_eq_mul] at hp
  have hp' : 0 < (1 - s ^ 2) * (v ⬝ᵥ v) := by
    linarith [congrArg (fun t : ℝ => s * t) hc]
  have hlt := pos_of_mul_pos_left hp' (dot_pos hv).le
  nlinarith [sq_abs s]

theorem initial_protection (W A : Mat m n) (hw : W ∈ stiefel m n) (ha : A ∈ stiefel m n)
    (hr : (tangentProj W A).rank = n) : ‖A - tangentProj W A‖ < 1 := by
  let S : Mat n n := (1 / 2 : ℝ) • (Wᵀ * A + Aᵀ * W)
  have hs : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [S, transpose_smul, transpose_add, transpose_mul, transpose_transpose,
      add_comm (Aᵀ * W)]
  have he : A - tangentProj W A = W * S := by
    rw [tangentProj, sub_sub_cancel, show S = _ from rfl, Matrix.mul_smul]
  rw [he]
  refine lt_of_le_of_lt ((l2_opNorm_mul W S).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_stiefel_le _ hw))) ?_
  conv_lhs => rw [hs.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rw [pi_norm_lt_iff zero_lt_one]
  intro i
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Real.norm_eq_abs]
  exact eigen_bound W A hw ha hr S rfl _ ((WithLp.ofLp_eq_zero 2).ne.mpr
    (hs.eigenvectorBasis.orthonormal.ne_zero i)) _ (hs.mulVec_eigenvectorBasis i)

end
end CesistaStiefelAltProj
