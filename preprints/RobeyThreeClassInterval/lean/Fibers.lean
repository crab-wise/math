module

public import Problems.RobeyThreeClassInterval.Statement
public import Problems.RobeyThreeClassInterval.Ordering

/-! # Gaussian laws along parallel lines -/

@[expose] public section

namespace RobeyThreeClassInterval

open MeasureTheory ProbabilityTheory Complex Matrix
open scoped RealInnerProductSpace

noncomputable section

variable {p : ℕ} {μ : Point p}

private lemma dot_one_eq_norm_sq (x : Point p) :
    x ⬝ᵥ (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ x = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- The projection of each class distribution onto its unit mean direction. -/
theorem measurePreserving_projection (hμ : ‖μ‖ = 1) (a : ℝ) :
    MeasurePreserving (fun x => ⟪μ, x⟫) (multivariateGaussian (a • μ) 1)
      (gaussianReal a 1) := by
  have h :=
    measurePreserving_inner_multivariateGaussian (μ := a • μ) Matrix.PosSemidef.one μ
  rw [dot_one_eq_norm_sq] at h
  simpa [real_inner_smul_right, real_inner_self_eq_norm_sq, hμ] using h

private lemma charFun_line_sum (ν : Measure (Point p)) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : Point p) :
    charFun ((ν.prod ρ).map (fun zt => zt.1 + zt.2 • μ)) x =
      charFun ν x * charFun ρ ⟪μ, x⟫ := by
  rw [charFun_apply, charFun_apply, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop), ← integral_prod_mul]
  simp only [inner_add_left, real_inner_smul_left, ofReal_add, add_mul, Complex.exp_add,
    mul_comm _ ⟪μ, x⟫, ofReal_mul]

private lemma charFun_residual (μ x : Point p) :
    charFun ((stdGaussian (Point p)).map (fun y => y - ⟪μ, y⟫ • μ)) x =
      charFun (stdGaussian (Point p)) (x - ⟪μ, x⟫ • μ) := by
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr with y
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm μ y, mul_comm ⟪μ, y⟫]

private lemma residual_norm_sq (hμ : ‖μ‖ = 1) (x : Point p) :
    ‖x - ⟪μ, x⟫ • μ‖ ^ 2 = ‖x‖ ^ 2 - ⟪μ, x⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hμ,
    real_inner_comm x μ]
  ring

/-- A common transverse probability law works for every shift along the unit vector. -/
theorem exists_gaussian_fibers (hμ : ‖μ‖ = 1) :
    ∃ ν : Measure (Point p), IsProbabilityMeasure ν ∧ ∀ a : ℝ,
      multivariateGaussian (a • μ) 1 =
        (ν.prod (gaussianReal a 1)).map (fun zt => zt.1 + zt.2 • μ) := by
  let ν := (stdGaussian (Point p)).map (fun y => y - ⟪μ, y⟫ • μ)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  refine ⟨ν, inferInstance, fun a => ?_⟩
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_multivariateGaussian Matrix.PosSemidef.one, dot_one_eq_norm_sq,
    real_inner_smul_right, real_inner_comm μ x, charFun_line_sum, charFun_gaussianReal]
  unfold ν
  rw [charFun_residual, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  rw [← ofReal_pow ‖x - ⟪μ, x⟫ • μ‖, residual_norm_sq hμ]
  simp only [NNReal.coe_one, ofReal_one, ofReal_sub, ofReal_pow, ofReal_mul]
  ring

/-- Fubini along the common Gaussian fibers, including integrability of the slice masses. -/
theorem gaussian_fiber_integral (ν : Measure (Point p)) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : multivariateGaussian (a • μ) 1 =
        (ν.prod (gaussianReal a 1)).map (fun zt => zt.1 + zt.2 • μ))
    {S : Set (Point p)} (hS : MeasurableSet S) :
    Integrable (fun z => (gaussianReal a 1).real {t | z + t • μ ∈ S}) ν ∧
    (multivariateGaussian (a • μ) 1).real S =
      ∫ z, (gaussianReal a 1).real {t | z + t • μ ∈ S} ∂ν := by
  have hm : Measurable (fun zt : Point p × ℝ => zt.1 + zt.2 • μ) := by fun_prop
  have hs := hS.preimage hm
  constructor
  · exact Measure.integrable_measure_prodMk_left (μ := ν) (ν := gaussianReal a 1)
      hs (measure_ne_top _ _)
  rw [ha, map_measureReal_apply hm hS, measureReal_def, Measure.prod_apply hs,
    ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  rfl

variable {a b u v w ε K : ℝ}

/-- Integrate a uniform bound for the three weighted slice probabilities. -/
theorem gaussian_fiber_bound (hμ : ‖μ‖ = 1)
    {A B C : Set (Point p)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C)
    (h : ∀ z : Point p, u * (gaussianReal a 1).real {t | z + t • μ ∈ A} +
        v * (gaussianReal 0 1).real {t | z + t • μ ∈ B} +
        w * (gaussianReal b 1).real {t | z + t • μ ∈ C} ≤ K) :
    u * (multivariateGaussian (a • μ) 1).real A +
      v * (multivariateGaussian (0 : Point p) 1).real B +
      w * (multivariateGaussian (b • μ) 1).real C ≤ K := by
  obtain ⟨ν, hν, hprod⟩ := exists_gaussian_fibers hμ
  obtain ⟨iA, eA⟩ := gaussian_fiber_integral ν a (hprod a) hA
  obtain ⟨iB, eB⟩ := gaussian_fiber_integral ν 0 (hprod 0) hB
  obtain ⟨iC, eC⟩ := gaussian_fiber_integral ν b (hprod b) hC
  rw [zero_smul] at eB
  rw [eA, eB, eC, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add' (iA.const_mul u) (iB.const_mul v),
    ← integral_add' ((iA.const_mul u).add (iB.const_mul v)) (iC.const_mul w)]
  exact (integral_mono (((iA.const_mul u).add (iB.const_mul v)).add (iC.const_mul w))
    (integrable_const K) h).trans_eq (by simp)

/-- Taking a measurable envelope before complementing preserves the outer error probability. -/
private def safeSet (P : Measure (Point p)) (ε : ℝ) (f : Point p → Label) (i : Label) :=
  (toMeasurable P (errorEvent ε f i))ᶜ

private lemma safeSet_measurable (P : Measure (Point p)) (ε : ℝ)
    (f : Point p → Label) (i : Label) :
    MeasurableSet (safeSet P ε f i) :=
  (measurableSet_toMeasurable _ _).compl

private lemma safeSet_mass (P : Measure (Point p)) [IsProbabilityMeasure P]
    (ε : ℝ) (f : Point p → Label) (i : Label) :
    P.real (safeSet P ε f i) = 1 - P.real (errorEvent ε f i) := by
  rw [safeSet, probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _),
    measureReal_def, measure_toMeasurable, measureReal_def]

private lemma safeSet_label {P : Measure (Point p)} {f : Point p → Label}
    {i : Label} {z : Point p} {x t : ℝ} (hμ : ‖μ‖ = 1)
    (hx : z + x • μ ∈ safeSet P ε f i) (ht : |t - x| ≤ ε) :
    f (z + t • μ) = i := by
  by_contra h
  apply hx
  apply subset_toMeasurable P (errorEvent ε f i)
  refine ⟨(t - x) • μ, ?_, ?_⟩
  · simpa [norm_smul, hμ] using ht
  rw [add_assoc, ← add_smul, add_sub_cancel]
  exact h

private lemma safeSet_apart {P Q : Measure (Point p)} {f : Point p → Label}
    {i j : Label} {z : Point p} (hμ : ‖μ‖ = 1) (hij : i ≠ j) :
    Apart (2 * ε) {t : ℝ | z + t • μ ∈ safeSet P ε f i}
      {t : ℝ | z + t • μ ∈ safeSet Q ε f j} := by
  intro x hx y hy
  by_contra! h
  have h₁ := safeSet_label (t := (x + y) / 2) hμ hx (abs_le.mpr (by constructor <;> linarith))
  have h₂ := safeSet_label (t := (x + y) / 2) hμ hy (abs_le.mpr (by constructor <;> linarith))
  exact hij (h₁.symm.trans h₂)

/-- A uniform accuracy bound for separated one-dimensional sets bounds the accuracy
of every classifier, even when its robust error events are not known to be measurable. -/
theorem one_sub_robustRisk_le_of_fiber_bound
    (hμ : ‖μ‖ = 1) (hπ : u + v + w = 1) (f : Point p → Label)
    (h : ∀ A B C : Set ℝ, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      Apart (2 * ε) A B → Apart (2 * ε) A C → Apart (2 * ε) B C →
      u * (gaussianReal a 1).real A + v * (gaussianReal 0 1).real B +
        w * (gaussianReal b 1).real C ≤ K) :
    1 - robustRisk μ a b u v w ε f ≤ K := by
  let P := multivariateGaussian (a • μ) 1
  let Q := multivariateGaussian (0 : Point p) 1
  let R := multivariateGaussian (b • μ) 1
  have hA := safeSet_measurable P ε f .neg
  have hB := safeSet_measurable Q ε f .zero
  have hC := safeSet_measurable R ε f .pos
  have hsum : u * P.real (safeSet P ε f .neg) + v * Q.real (safeSet Q ε f .zero) +
      w * R.real (safeSet R ε f .pos) ≤ K := by
    apply gaussian_fiber_bound hμ hA hB hC
    intro z
    have hm : Measurable (fun t : ℝ => z + t • μ) := by fun_prop
    exact h _ _ _ (hA.preimage hm) (hB.preimage hm) (hC.preimage hm)
      (safeSet_apart hμ (by decide)) (safeSet_apart hμ (by decide)) (safeSet_apart hμ (by decide))
  rw [safeSet_mass, safeSet_mass, safeSet_mass] at hsum
  unfold P Q R at hsum
  unfold robustRisk
  linarith only [hsum, hπ]

end

end RobeyThreeClassInterval
