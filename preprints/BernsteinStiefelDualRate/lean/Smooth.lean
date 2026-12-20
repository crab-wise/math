module

public import Problems.BernsteinStiefelDualRate.Statement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

@[expose] public section

namespace BernsteinStiefelDualRate

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ContDiff
open Matrix Filter

variable {n : ℕ} {A B : Mat n n}

lemma smooth_sqrt_posDef {S : Mat n n} (hS : S.PosDef) : (CFC.sqrt S).PosDef := by
  apply (CFC.sqrt_nonneg S).posSemidef.posDef_iff_isUnit.mpr
  rw [← isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide), CFC.sq_sqrt S hS.posSemidef.nonneg]
  exact hS.isUnit

lemma sylvester_ker {S H : Mat n n} (hS : S.PosDef)
    (h : S * H + H * S = 0) : H = 0 := by
  have hp := hS.posSemidef
  have hs := (hp.conjTranspose_mul_mul_same H).trace_nonneg
  have hr := (hp.mul_mul_conjTranspose_same H).trace_nonneg
  have htr := congrArg (fun M : Mat n n => (Hᴴ * M).trace) h
  rw [mul_add, trace_add, ← Matrix.mul_assoc, trace_mul_comm Hᴴ (H * S),
    Matrix.mul_zero, trace_zero] at htr
  have hz : (Hᴴ * S * H).trace = 0 := by linarith
  have he : CFC.sqrt S * H = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul, (smooth_sqrt_posDef hS).isHermitian.eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc Hᴴ, ← sq, CFC.sq_sqrt S hp.nonneg]
    exact hz
  apply (smooth_sqrt_posDef hS).isUnit.mul_right_inj.mp
  simpa using he

lemma square_deriv_equiv {S : Mat n n} (hS : S.PosDef) :
    ∃ L : Mat n n ≃L[ℝ] Mat n n, HasFDerivAt (fun M : Mat n n => M * M) (L : _ →L[ℝ] _) S := by
  have h : ∃ D : Mat n n →L[ℝ] Mat n n, HasFDerivAt (fun M : Mat n n => M * M) D S ∧
      ∀ H, D H = S * H + H * S :=
    ⟨_, (hasFDerivAt_id (𝕜 := ℝ) S).mul' (hasFDerivAt_id S), fun _ => rfl⟩
  obtain ⟨D, hD, he⟩ := h
  have hi : Function.Injective D.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro H hH
    exact sylvester_ker hS ((he H).symm.trans hH)
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, hD⟩

lemma contDiff_sqrt_posDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Mat n n} (hF : ContDiff ℝ ∞ F) (hp : ∀ x, (F x).PosDef) :
    ContDiff ℝ ∞ (fun x => CFC.sqrt (F x)) := by
  have hc : Continuous (CFC.sqrt ∘ F) :=
    CFC.continuousOn_sqrt.comp_continuous hF.continuous (fun x => (hp x).posSemidef.nonneg)
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨L, hd⟩ := square_deriv_equiv (smooth_sqrt_posDef (hp x))
  have hs : ContDiffAt ℝ ∞ (fun M : Mat n n => M * M) (CFC.sqrt (F x)) :=
    (contDiff_id.mul contDiff_id).contDiffAt
  have hi := hs.to_localInverse hd (by simp)
  change ContDiffAt ℝ ∞ _ (CFC.sqrt (F x) * CFC.sqrt (F x)) at hi
  rw [← sq, CFC.sq_sqrt _ (hp x).posSemidef.nonneg] at hi
  refine (hi.comp x hF.contDiffAt).congr_of_eventuallyEq ?_
  have hl := (hs.hasStrictFDerivAt hd (by simp)).eventually_left_inverse
  filter_upwards [hc.continuousAt.eventually hl] with y hy
  change hs.localInverse hd (by simp) (CFC.sqrt (F y) * CFC.sqrt (F y)) = CFC.sqrt (F y) at hy
  rw [← sq, CFC.sq_sqrt _ (hp y).posSemidef.nonneg] at hy
  exact hy.symm

lemma contDiff_dual_gram (A B : Mat n n) :
    ContDiff ℝ ∞ (fun Z : SymMat n =>
      (A + (2 : ℝ) • entries Z)ᵀ * (A + (2 : ℝ) • entries Z) + B) := by
  let E : SymMat n →ₗ[ℝ] Mat n n :=
    { toFun := entries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : Mat n n →ₗ[ℝ] Mat n n :=
    { toFun := Matrix.transpose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : ContDiff ℝ ∞ (fun Z : SymMat n => A + (2 : ℝ) • entries Z) :=
    contDiff_const.add ((contDiff_const (c := (2 : ℝ))).smul E.toContinuousLinearMap.contDiff)
  exact ((T.toContinuousLinearMap.contDiff.comp h).mul h).add contDiff_const

lemma contDiff_dual_sqrt (A : Mat n n) (hB : B.PosDef) :
    ContDiff ℝ ∞ (fun Z : SymMat n =>
      CFC.sqrt ((A + (2 : ℝ) • entries Z)ᵀ * (A + (2 : ℝ) • entries Z) + B)) := by
  refine contDiff_sqrt_posDef (contDiff_dual_gram A B) ?_
  intro Z
  rw [add_comm, ← conjTranspose_eq_transpose_of_trivial]
  exact hB.add_posSemidef (posSemidef_conjTranspose_mul_self _)

lemma objective_contDiff (h : Admissible A B) : ContDiff ℝ ∞ (objective A B) :=
  (traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.contDiff.comp (contDiff_dual_sqrt A h.2.2)

end BernsteinStiefelDualRate
