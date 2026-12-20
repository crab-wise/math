module

public import Problems.CesistaStiefelAltProj.Statement

@[expose] public section

namespace CesistaStiefelAltProj

noncomputable section

open scoped Matrix MatrixOrder
open Matrix

variable {m n : ℕ}

/-- A full-column-rank matrix factors through its orthonormal polar factor. -/
theorem polar_spec (X : Mat m n) (hr : X.rank = n) :
    msign X ∈ stiefel m n ∧ ∃ H : Mat n n, H.PosDef ∧ X = msign X * H := by
  let H := CFC.sqrt (Xᵀ * X)
  have hG : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hsq : H ^ 2 = Xᵀ * X := CFC.sq_sqrt _ hG.nonneg
  have hu : IsUnit H := by
    rw [← isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide), hsq,
      ← mulVec_surjective_iff_isUnit, mulVec_surjective_iff_rank_eq_card,
      rank_transpose_mul_self, Fintype.card_fin, hr]
  have hh : H.PosDef := (CFC.sqrt_nonneg (Xᵀ * X)).posSemidef.posDef_iff_isUnit.mpr hu
  have hd := H.isUnit_iff_isUnit_det.mp hu
  refine ⟨?_, H, hh, (H.nonsing_inv_mul_cancel_right X hd).symm⟩
  change (X * H⁻¹)ᵀ * (X * H⁻¹) = 1
  rw [transpose_mul, ← conjTranspose_eq_transpose_of_trivial H⁻¹, hh.inv.isHermitian.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← hsq, pow_two,
    H.mul_nonsing_inv_cancel_right H hd, H.nonsing_inv_mul hd]

open scoped Matrix.Norms.L2Operator

/-- The columns of a Stiefel point define an isometry for the Euclidean norm. -/
theorem stiefel_norm_mulVec (A : Mat m n) (ha : A ∈ stiefel m n) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by
  change Aᵀ * A = 1 at ha
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ha, one_mulVec]

theorem polar_norm (H : Mat n n) (hh : H.PosDef) :
    ‖(1 : Mat n n) - H‖ = ‖fun i => 1 - hh.isHermitian.eigenvalues i‖ := by
  have hn (Z : Mat n n) :
      ‖Unitary.conjStarAlgAut ℝ _ (star hh.1.eigenvectorUnitary) Z‖ = ‖Z‖ := by
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [← hn, map_sub, map_one, hh.1.conjStarAlgAut_star_eigenvectorUnitary,
    ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  simp

theorem polar_eigen (H : Mat n n) (hh : H.PosDef) (i : Fin n) :
    |1 - hh.isHermitian.eigenvalues i| ≤ ‖(1 : Mat n n) - H‖ := by
  rw [polar_norm H hh, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (fun j => 1 - hh.isHermitian.eigenvalues j) i

theorem polar_order (H : Mat n n) (hh : H.PosDef) (ρ : ℝ)
    (hr : ‖(1 : Mat n n) - H‖ ≤ ρ) (hp : ρ < 1) :
    (1-ρ) • (1 : Mat n n) ≤ H ∧ H ≤ (2:ℝ) • (1 : Mat n n) := by
  have h (i : Fin n) := abs_le.mp ((polar_eigen H hh i).trans hr)
  let φ := Unitary.conjStarAlgAut ℝ _ (star hh.1.eigenvectorUnitary)
  have hφ (M : Mat n n) : M.PosSemidef ↔ (φ M).PosSemidef := by
    simpa only [φ, Unitary.conjStarAlgAut_apply] using
      (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (x := M) (U := ↑(star hh.1.eigenvectorUnitary)) Unitary.isUnit_coe).symm
  have hd : φ H = diagonal hh.isHermitian.eigenvalues := by
    simpa [φ] using hh.1.conjStarAlgAut_star_eigenvectorUnitary
  constructor <;> rw [Matrix.le_iff, hφ, map_sub, map_smul, map_one, hd,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    posSemidef_diagonal_iff] <;> intro i <;> simp only [Pi.smul_apply, smul_eq_mul,
      mul_one] <;> linarith [(h i).1, (h i).2]

/-- The orthonormal factors preserve lengths, so the reverse triangle inequality on
each eigenvector bounds the deviation of the positive factor from the identity. -/
theorem polar_bound (A B : Mat m n) (H : Mat n n) (ha : A ∈ stiefel m n)
    (hb : B ∈ stiefel m n) (hh : H.PosDef) :
    ‖(1 : Mat n n) - H‖ ≤ ‖A - B * H‖ := by
  rw [polar_norm H hh,
    pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  let x := hh.1.eigenvectorBasis i
  have hx : ‖WithLp.toLp 2 x.ofLp‖ = 1 := hh.1.eigenvectorBasis.orthonormal.1 i
  have he : H *ᵥ x.ofLp = hh.1.eigenvalues i • x.ofLp := hh.1.mulVec_eigenvectorBasis i
  have h := (A - B * H).l2_opNorm_mulVec x.ofLp
  rw [hx, mul_one, sub_mulVec, WithLp.toLp_sub] at h
  have h' := (abs_norm_sub_norm_le _ _).trans h
  rw [stiefel_norm_mulVec A ha, ← mulVec_mulVec, stiefel_norm_mulVec B hb,
    he, WithLp.toLp_smul, norm_smul, hx, mul_one, Real.norm_eq_abs,
    abs_of_pos (hh.eigenvalues_pos i)] at h'
  simpa using h'

end

end CesistaStiefelAltProj
