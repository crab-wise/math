module

public import Problems.BernsteinStiefelDualRate.Base
public import Problems.BernsteinStiefelDualRate.RadBound

@[expose] public section

namespace BernsteinStiefelDualRate
noncomputable section
open scoped Matrix MatrixOrder RealInnerProductSpace
open Matrix
variable {n : ℕ} {P K A B : Mat n n}

private lemma norm_dot (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

private lemma dot_nonneg (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [← norm_dot]
  exact sq_nonneg _

private lemma young_op (A : Mat n n) (x y : Fin n → ℝ) (q : ℝ) :
    2 * q * (y ⬝ᵥ (A *ᵥ x)) ≤ q ^ 2 * (y ⬝ᵥ y) + opNorm A ^ 2 * (x ⬝ᵥ x) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
  rw [mul_pow, norm_dot, norm_dot] at h
  change _ ≤ opNorm A ^ 2 * _ at h
  have e := dot_nonneg (q • y - A *ᵥ x)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (A *ᵥ x) y] at e
  linarith only [e,h]

/-- In a low eigenspace of the defect, the inverse of the root has small norm,
so the root has large Rayleigh quotient on that eigenspace. -/
private lemma plane_pressure {s q σ : ℝ} (hp : P.PosDef) (hq : 0 < q) (hs : 0 < σ)
    (hb : σ ^ 2 • (1 : Mat n n) ≤ P * (1 - Kᵀ * K) * P)
    (hsmall : s * q ^ 2 ≤ σ ^ 2) (x : Fin n → ℝ)
    (hx : (1 - Kᵀ * K) *ᵥ x = s • x) :
    q * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) := by
  let y := P⁻¹ *ᵥ x
  have hy : P *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
      hp.isStrictlyPositive.isUnit), one_mulVec]
  have e := (sub_nonneg.mpr hb).posSemidef.dotProduct_mulVec_nonneg y
  rw [star_trivial, sub_mulVec, ← mulVec_mulVec, hy, ← mulVec_mulVec, hx,
    smul_mulVec, one_mulVec, dotProduct_sub, hp.isHermitian.isSymm.dotProduct_mulVec_comm, hy,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
  have u : q ^ 2 * (y ⬝ᵥ y) ≤ x ⬝ᵥ x := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    linarith only [mul_nonneg (sq_nonneg q) e, mul_le_mul_of_nonneg_right hsmall (dot_nonneg x)]
  have w := dot_nonneg (x - q • y)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y x] at w
  have v := hp.posSemidef.dotProduct_mulVec_nonneg (x - q • y)
  rw [star_trivial, mulVec_sub, mulVec_smul, hy, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    hp.isHermitian.isSymm.dotProduct_mulVec_comm (x := y), hy, dotProduct_comm y x] at v
  simp only [smul_eq_mul] at v
  linarith only [v, mul_nonneg hq.le w, mul_le_mul_of_nonneg_left u hq.le]

/-- Skew symmetry makes the eigenspaces of the defect invariant under K.
Testing the anticommutator on x and Kx bounds every defect eigenvalue. -/
theorem skew_plane_bound {q σ : ℝ} (hp : P.PosDef) (hq : 0 < q) (hs : 0 < σ)
    (hq2 : q ^ 2 = σ ^ 2 + opNorm A ^ 2)
    (hb : σ ^ 2 • (1 : Mat n n) ≤ P * (1 - Kᵀ * K) * P)
    (hk : Kᵀ = -K) (ha : K * P + P * K = (2 : ℝ) • A) :
    (σ / q) ^ 2 • (1 : Mat n n) ≤ 1 - Kᵀ * K := by
  have hd : (1 - Kᵀ * K).IsHermitian := isHermitian_one.sub (gram_psd K).isHermitian
  rw [← Algebra.algebraMap_eq_smul_one]
  apply algebraMap_le_of_le_spectrum _ hd
  rw [hd.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  let x : Fin n → ℝ := ⇑(hd.eigenvectorBasis i)
  let s := hd.eigenvalues i
  change (σ / q) ^ 2 ≤ s
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hq)]
  by_contra! hsmall
  have hx : (1 - Kᵀ * K) *ᵥ x = s • x := hd.mulVec_eigenvectorBasis i
  have hxx : x ⬝ᵥ x = 1 := by
    rw [← norm_dot]
    change ‖hd.eigenvectorBasis i‖ ^ 2 = 1
    rw [hd.eigenvectorBasis.orthonormal.norm_eq_one, one_pow]
  let y := K *ᵥ x
  have hy : (1 - Kᵀ * K) *ᵥ y = s • y := by
    have comm : (1 - Kᵀ * K) * K = K * (1 - Kᵀ * K) := by
      rw [hk, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    unfold y
    rw [mulVec_mulVec, comm, ← mulVec_mulVec, hx, mulVec_smul]
  have hky : Kᵀ *ᵥ y = (1 - s) • x := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at hx
    rw [sub_smul, one_smul, ← hx, sub_sub_cancel]
  have hyy : y ⬝ᵥ y = 1 - s := by
    calc
      y ⬝ᵥ y = y ⬝ᵥ (K *ᵥ x) := rfl
      _ = 1 - s := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hky, smul_dotProduct, hxx, smul_eq_mul, mul_one]
  have hts : 0 ≤ 1 - s := hyy ▸ dot_nonneg y
  have vx := plane_pressure hp hq hs hb hsmall.le x hx
  have vy := plane_pressure hp hq hs hb hsmall.le y hy
  have a : 2 * (y ⬝ᵥ (A *ᵥ x)) =
      (1 - s) * (x ⬝ᵥ (P *ᵥ x)) + y ⬝ᵥ (P *ᵥ y) := by
    have u := congrArg (fun M : Mat n n => y ⬝ᵥ (M *ᵥ x)) ha
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec y K,
      ← mulVec_transpose, hky, smul_dotProduct, smul_mulVec, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at u
    exact u.symm
  rw [hxx] at vx
  rw [hyy] at vy
  have l : 2 * (q * (1 - s)) ≤ 2 * (y ⬝ᵥ (A *ᵥ x)) := by
    linarith only [a, vy, mul_le_mul_of_nonneg_left vx hts]
  have b := young_op A x y q
  rw [hxx, hyy] at b
  linarith only [b, mul_le_mul_of_nonneg_left l hq.le, hsmall, hq2]

/-- Stationarity turns the top block of the polar factor into a skew matrix. -/
theorem stationary_defect {Z : SymMat n} (h : Admissible A B)
    (hz : IsMinOn (objective A B) Set.univ Z) :
    let K := arg A Z * (rad A B Z)⁻¹
    let r := sigma B / Real.sqrt (sigma B ^ 2 + opNorm A ^ 2)
    r ^ 2 • (1 : Mat n n) ≤ 1 - Kᵀ * K ∧ r ^ 2 • (1 : Mat n n) ≤ 1 - K * Kᵀ := by
  intro K r
  let P := rad A B Z
  let X := arg A Z
  have hp : P.PosDef := rad_pos h Z
  have ht : Pᵀ = P := root_symm _
  have hkp : K * P = X := by
    change X * P⁻¹ * P = X
    rw [Matrix.mul_assoc, nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp
      hp.isStrictlyPositive.isUnit), mul_one]
  have hpk : P * Kᵀ = Xᵀ := by
    simpa only [transpose_mul, ht] using congrArg Matrix.transpose hkp
  have hk : Kᵀ = -K := by
    have hg : symSum K = 0 := by
      change gradForm A B Z = 0
      rw [← (objective_gradient h Z).gradient]
      apply (InnerProductSpace.toDual ℝ (SymMat n)).injective
      rw [toDual_gradient, (hz.isLocalMin Filter.univ_mem).fderiv_eq_zero]
      ext v
      change (0 : ℝ) = ⟪(0 : SymMat n), v⟫
      rw [inner_zero_left]
    have e := congrArg entries hg
    rw [entries_symSum] at e
    exact eq_neg_of_add_eq_zero_right (show K + Kᵀ = 0 from e)
  have ha : K * P + P * K = (2 : ℝ) • A := by
    rw [hk, Matrix.mul_neg] at hpk
    rw [hkp, ← neg_neg (P * K), hpk]
    unfold X arg
    rw [transpose_add, transpose_smul, entries_trans, h.2.1]
    module
  have hb : P * (1 - Kᵀ * K) * P = B := by
    have hpp : P * P = Xᵀ * X + B :=
      CFC.sqrt_mul_sqrt_self _ (add_nonneg (gram_psd X).nonneg h.2.2.posSemidef.nonneg)
    rw [Matrix.mul_sub, mul_one, Matrix.sub_mul, ← Matrix.mul_assoc P Kᵀ,
      hpk, Matrix.mul_assoc Xᵀ K, hkp, hpp, add_sub_cancel_left]
  have hs := sigma_positive h
  have hu : r ^ 2 • (1 : Mat n n) ≤ 1 - Kᵀ * K := by
    apply skew_plane_bound hp (by positivity) hs (Real.sq_sqrt (by positivity)) _ hk ha
    rw [hb]
    exact sigma_sq_le h.2.2
  refine ⟨hu, ?_⟩
  rw [hk, Matrix.mul_neg]
  rwa [hk, Matrix.neg_mul] at hu

end
end BernsteinStiefelDualRate
