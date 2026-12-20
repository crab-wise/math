module

public import Problems.CesistaStiefelAltProj.Polar

@[expose] public section

namespace CesistaStiefelAltProj

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
open Matrix

variable {m n : ℕ}

private theorem gram_norm (M : Mat m n) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 = ((Mᵀ * M) *ᵥ x) ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]

private theorem split_norm (W : Mat m n) (hw : W ∈ stiefel m n) (x : Fin m → ℝ) :
    ‖WithLp.toLp 2 (Wᵀ *ᵥ x)‖ ^ 2 +
      ‖WithLp.toLp 2 (((1 : Mat m m) - W * Wᵀ) *ᵥ x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  change Wᵀ * W = 1 at hw
  have hz : ((1 : Mat m m) - W * Wᵀ)ᵀ * (1 - W * Wᵀ) = 1 - W * Wᵀ := by
    rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc W Wᵀ, ← Matrix.mul_assoc Wᵀ, hw, Matrix.one_mul, sub_self, sub_zero]
  rw [gram_norm, gram_norm, hz, transpose_transpose, ← add_dotProduct, ← add_mulVec,
    add_sub_cancel, one_mulVec, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]

private theorem gram_trace_le (M : Mat m n) (x : Fin n → ℝ) (hx : ‖WithLp.toLp 2 x‖ = 1) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 ≤ (Mᵀ * M).trace := by
  have h := M.l2_opNorm_mulVec x
  rw [hx, mul_one] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.trans M.l2_opNorm_le_frobenius_norm) 2).trans_eq ?_
  simpa only [conjTranspose_eq_transpose_of_trivial, trace_mul_comm M, RCLike.ofReal_real_eq_id,
    id_eq] using M.frobenius_norm_sq_eq_trace

private theorem scalar_excess (t u z d : ℝ) (ht : |1 - t| ≤ 1) (hu : t^2 * u^2 ≤ 1)
    (hz : u^2 + z^2 = 1) (hd : ((1-t)*z)^2 ≤ d) : (t - 1)^3 ≤ 4 * d := by
  by_cases h : t ≤ 1
  · have hneg : (t-1)^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h)
    exact hneg.trans (mul_nonneg (by norm_num) ((sq_nonneg _).trans hd))
  have h2 : t ≤ 2 := by linarith [(abs_le.mp ht).1]
  have ht2 : t^2 ≤ 4 := by nlinarith
  have htz : t - 1 ≤ 4 * z^2 := by
    nlinarith [congrArg (t^2 * ·) hz, mul_le_mul_of_nonneg_right ht2 (sq_nonneg z)]
  nlinarith only [hd, mul_le_mul_of_nonneg_left htz (sq_nonneg (t-1))]

/-- In the orthogonal complement of the columns of W, the tangent projection
does not move any vector. This controls eigenvalues of H above one. -/
theorem polar_excess (W A B : Mat m n) (H : Mat n n) (hw : W ∈ stiefel m n)
    (hb : B ∈ stiefel m n) (hh : H.PosDef)
    (hy : tangentProj W A = B * H) (hK : ‖Wᵀ * tangentProj W A‖ ≤ 1) (i : Fin n)
    (hl : |1 - hh.isHermitian.eigenvalues i| ≤ 1) :
    (hh.isHermitian.eigenvalues i - 1)^3 ≤ 4 * ((B-A)ᵀ * (B-A)).trace := by
  let t := hh.isHermitian.eigenvalues i
  let v := (hh.isHermitian.eigenvectorBasis i).ofLp
  let Z := (1 : Mat m m) - W * Wᵀ
  have hv : ‖WithLp.toLp 2 v‖ = 1 := hh.isHermitian.eigenvectorBasis.orthonormal.1 i
  have he : H *ᵥ v = t • v := hh.isHermitian.mulVec_eigenvectorBasis i
  have hZ : Z * W = 0 := by
    change Wᵀ * W = 1 at hw
    dsimp [Z]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hw, Matrix.mul_one, sub_self]
  have hZA : Z * A = Z * (B * H) := by
    rw [← hy, tangentProj, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc Z W,
      hZ, Matrix.zero_mul, smul_zero, sub_zero]
  refine scalar_excess t ‖WithLp.toLp 2 (Wᵀ *ᵥ (B *ᵥ v))‖ ‖WithLp.toLp 2 (Z *ᵥ (B *ᵥ v))‖
    _ hl ?_ ?_ ?_
  · have h := (Wᵀ * tangentProj W A).l2_opNorm_mulVec v
    rw [hv, mul_one] at h
    have h' := h.trans hK
    rw [hy, ← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_smul, mulVec_smul,
      WithLp.toLp_smul, norm_smul, Real.norm_eq_abs] at h'
    simpa only [mul_pow, sq_abs, one_pow] using
      (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h' 2)
  · have h := split_norm W hw (B *ᵥ v)
    rwa [stiefel_norm_mulVec B hb, hv, one_pow] at h
  · have h := split_norm W hw ((B-A) *ᵥ v)
    have h' := (le_add_of_nonneg_left (sq_nonneg _)).trans
      (h.le.trans (gram_trace_le (B-A) v hv))
    have hact : Z *ᵥ ((B-A) *ᵥ v) = (1-t) • (Z *ᵥ (B *ᵥ v)) := by
      rw [mulVec_mulVec, Matrix.mul_sub, hZA, sub_mulVec, ← mulVec_mulVec,
        ← mulVec_mulVec, ← mulVec_mulVec, he, mulVec_smul, mulVec_smul, sub_smul, one_smul]
    change ‖WithLp.toLp 2 (Z *ᵥ ((B-A) *ᵥ v))‖ ^ 2 ≤ _ at h'
    rw [hact, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h'
    rwa [mul_pow]

end

end CesistaStiefelAltProj
