module

public import Problems.BernsteinStiefelDualRate.Polar

@[expose] public section

namespace BernsteinStiefelDualRate
noncomputable section

open scoped Matrix MatrixOrder
open Matrix

variable {n : ℕ}

theorem sigma_sq_le {B : Mat n n} (hb : B.PosDef) :
    sigma B ^ 2 • (1 : Mat n n) ≤ B := by
  rw [← Algebra.algebraMap_eq_smul_one]
  apply algebraMap_le_of_le_spectrum _ (IsSelfAdjoint.of_nonneg hb.posSemidef.nonneg)
  intro x hx
  have hn : 0 ≤ sInf (spectrum ℝ B) :=
    le_csInf ⟨x, hx⟩ fun _ hy => (hb.isStrictlyPositive.spectrum_pos hy).le
  rw [sigma, Real.sq_sqrt hn]
  apply csInf_le _ hx
  rw [hb.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).bddBelow

theorem rad_bound {A B : Mat n n} {Z : SymMat n} {r : ℝ}
    (h : Admissible A B) (hr : 0 < r)
    (hk : let K := arg A Z * (rad A B Z)⁻¹; r ^ 2 • (1 : Mat n n) ≤ 1 - Kᵀ * K) :
    rad A B Z ≤ (beta B / r) • (1 : Mat n n) := by
  let P := rad A B Z
  let X := arg A Z
  let K := X * P⁻¹
  have hp : P.PosDef := rad_pos h Z
  have ht : Pᵀ = P := root_symm _
  have hpp : P * P = Xᵀ * X + B :=
    CFC.sqrt_mul_sqrt_self _ (add_nonneg (gram_psd X).nonneg h.2.2.posSemidef.nonneg)
  have hkp : K * P = X := by
    have u := (isUnit_iff_isUnit_det P).mp hp.isStrictlyPositive.isUnit
    rw [show K = X * P⁻¹ from rfl, Matrix.mul_assoc, nonsing_inv_mul P u, mul_one]
  have hpk : P * Kᵀ = Xᵀ := by
    simpa only [transpose_mul, ht] using congrArg Matrix.transpose hkp
  have hid : P * (1 - Kᵀ * K) * P = B := by
    rw [Matrix.mul_sub, mul_one, Matrix.sub_mul, ← Matrix.mul_assoc P Kᵀ,
      hpk, Matrix.mul_assoc Xᵀ K, hkp, hpp, add_sub_cancel_left]
  have hs : r ^ 2 • (P ^ 2) ≤ B := by
    change r ^ 2 • (1 : Mat n n) ≤ 1 - Kᵀ * K at hk
    have v := ((sub_nonneg.mpr hk).posSemidef.conjTranspose_mul_mul_same P).nonneg
    rw [conjTranspose_eq_transpose_of_trivial, ht, Matrix.mul_sub, Matrix.sub_mul, hid,
      Matrix.mul_smul, mul_one, Matrix.smul_mul, sub_nonneg] at v
    rwa [sq P]
  have hb : B ≤ algebraMap ℝ (Mat n n) (sSup (spectrum ℝ B)) := by
    apply le_algebraMap_of_spectrum_le _ (IsSelfAdjoint.of_nonneg h.2.2.posSemidef.nonneg)
    intro x hx
    apply le_csSup _ hx
    rw [h.2.2.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).bddAbove
  have ha := IsSelfAdjoint.of_nonneg hp.posSemidef.nonneg
  have hsq : cfc (fun x : ℝ => r ^ 2 * x ^ 2) P ≤
      algebraMap ℝ (Mat n n) (sSup (spectrum ℝ B)) := by
    rw [cfc_const_mul (r ^ 2) (fun x : ℝ => x ^ 2) P, cfc_pow_id (R := ℝ) P 2 ha]
    exact hs.trans hb
  rw [← Algebra.algebraMap_eq_smul_one]
  apply le_algebraMap_of_spectrum_le _ ha
  intro x hx
  apply (le_div_iff₀ hr).mpr
  apply Real.le_sqrt_of_sq_le
  rw [mul_comm, mul_pow]
  exact (cfc_le_algebraMap_iff _ _ _ (ha := ha)).mp hsq x hx

end
end BernsteinStiefelDualRate
