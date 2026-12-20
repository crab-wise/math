module

public import Problems.BuchananDepth2NTKCurves.Statement

@[expose] public noncomputable section

namespace BuchananDepth2NTKCurves

open scoped ENNReal NNReal RealInnerProductSpace

/-- The odd part of the depth-two kernel is linear. -/
private theorem theta_two_sub_antipode {d : ℕ} (a x y : Sphere d) (h : y.val = -x.val) :
    theta 2 a x - theta 2 a y = 2 * ⟪x.val, a.val⟫ := by
  simp only [theta, h, inner_neg_right, real_inner_comm x.val a.val]
  change reluCov _ + _ * reluDerivCov _ - (reluCov _ + _ * reluDerivCov _) = _
  simp only [reluCov, reluDerivCov, Real.arccos_neg, neg_sq]
  field_simp [Real.pi_ne_zero]
  ring

/-- A balanced set of four positive points and their negative antipodes
gives a signed evaluation functional annihilating every depth-two section. -/
theorem shallow_top (P : CurvePair) (x y : Fin 4 → Sphere P.d)
    (hx : ∀ i, x i ∈ P.plus.points) (hy : ∀ i, y i ∈ P.minus.points)
    (hneg : ∀ i, (y i).val = -(x i).val)
    (hz : ∀ z : Ambient P.d, ∑ i, ⟪(x i).val, z⟫ = 0) :
    P.cost 2 = ⊤ := by
  unfold CurvePair.cost rkhsNorm
  refine top_unique (le_iInf fun f => le_iInf fun hsep => le_iInf fun r => le_iInf fun h => ?_)
  exfalso
  let z : Fin 4 ⊕ Fin 4 → Sphere P.d := Sum.elim x y
  let w : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let M := Matrix.of fun a b : Sphere P.d => (r : ℝ) ^ 2 * theta 2 a b - f a * f b
  have hM : M.PosSemidef := h
  have hs := (hM.submatrix z).dotProduct_mulVec_nonneg w
  change 0 ≤ ∑ i, star (w i) * ∑ j, M (z i) (z j) * w j at hs
  have hpos : 0 < ∑ i, (f (x i) - f (y i)) := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    linarith [hsep.1 (x i) (hx i), hsep.2 (y i) (hy i)]
  have heval (a : Sphere P.d) :
      ∑ j, M a (z j) * w j = -f a * ∑ i, (f (x i) - f (y i)) := by
    rw [Fintype.sum_sum_type]
    simp only [z, w, Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg_one,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hdiff (i : Fin 4) :
        M a (x i) - M a (y i) =
          (r : ℝ) ^ 2 * 2 * ⟪(x i).val, a.val⟫ + -f a * (f (x i) - f (y i)) := by
      simp only [M, Matrix.of_apply]
      rw [mul_assoc, ← theta_two_sub_antipode a (x i) (y i) (hneg i)]
      ring
    simp only [hdiff, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, zero_add]
  apply (not_lt_of_ge hs)
  apply Finset.sum_neg _ Finset.univ_nonempty
  intro i _
  rw [star_trivial, heval]
  cases i with
  | inl i =>
    change 1 * (-f (x i) * _) < 0
    rw [one_mul]
    exact mul_neg_of_neg_of_pos (by linarith [hsep.1 (x i) (hx i)]) hpos
  | inr i =>
    change -1 * (-f (y i) * _) < 0
    rw [neg_one_mul, ← neg_mul, neg_neg]
    exact mul_neg_of_neg_of_pos (by linarith [hsep.2 (y i) (hy i)]) hpos

private theorem theta_three_self {d : ℕ} (x : Sphere d) : theta 3 x x = 3 := by
  have hq : reluCov 1 = 1 := by simp [reluCov, Real.pi_ne_zero]
  have hd : reluDerivCov 1 = 1 := by simp [reluDerivCov, Real.pi_ne_zero]
  unfold theta
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.property, one_pow]
  norm_num [kernelRec, hq, hd]

/-- A single diagonal entry bounds every feasible radius away from zero. -/
theorem deep_pos (P : CurvePair) : 0 < P.cost 3 := by
  obtain ⟨x, hx, _, _, _⟩ := P.min_dist.1
  refine lt_of_lt_of_le (show 0 < ENNReal.ofReal (1/2) from
    ENNReal.ofReal_pos.mpr (by norm_num)) ?_
  unfold CurvePair.cost rkhsNorm
  refine le_iInf fun f => le_iInf fun hsep => le_iInf fun r => le_iInf fun h => ?_
  apply ENNReal.ofReal_le_coe.mpr
  unfold inRKHSBall at h
  have hdiag := h.diag_nonneg (i := x)
  rw [Matrix.of_apply, theta_three_self] at hdiag
  by_contra! hr
  nlinarith! [mul_self_lt_mul_self r.val_nonneg hr,
    mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) (hsep.1 x hx)]

end BuchananDepth2NTKCurves

end
