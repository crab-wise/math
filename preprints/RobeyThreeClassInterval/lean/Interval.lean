module

public import Problems.RobeyThreeClassInterval.Statement
public import Problems.RobeyThreeClassInterval.Binary

@[expose] public section

namespace RobeyThreeClassInterval.Interval

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

variable {p : ℕ} {μ : Point p} {ε : ℝ} {l h : EReal}

private theorem proj_bounds (hμ : ‖μ‖ = 1) (x δ : Point p) (hδ : ‖δ‖ ≤ ε) :
    ((⟪μ, x⟫ - ε : ℝ) : EReal) ≤ (⟪μ, x + δ⟫ : EReal) ∧
      (⟪μ, x + δ⟫ : EReal) ≤ ((⟪μ, x⟫ + ε : ℝ) : EReal) := by
  have hb := abs_real_inner_le_norm μ δ
  rw [hμ, one_mul, abs_le] at hb
  rw [inner_add_right, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  constructor <;> linarith [hb.1, hb.2]

private theorem proj_plus (hμ : ‖μ‖ = 1) (x : Point p) :
    ⟪μ, x + ε • μ⟫ = ⟪μ, x⟫ + ε := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hμ, one_pow, mul_one]

private theorem proj_minus (hμ : ‖μ‖ = 1) (x : Point p) :
    ⟪μ, x + (-ε) • μ⟫ = ⟪μ, x⟫ - ε := by
  rw [proj_plus hμ, sub_eq_add_neg]

theorem error_neg (hμ : ‖μ‖ = 1) (hε : 0 ≤ ε) (hlh : l ≤ h) :
    errorEvent ε (intervalClassifier μ l h) .neg =
      (fun x => ⟪μ, x⟫) ⁻¹' {t : ℝ | ((t + ε : ℝ) : EReal) < l}ᶜ := by
  ext x
  simp only [errorEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff]
  constructor
  · rintro ⟨δ, hδ, he⟩ hlt
    have hb := lt_of_le_of_lt (proj_bounds hμ x δ hδ).2 hlt
    exact he (by simp [intervalClassifier, hb, not_lt.mpr (hb.le.trans hlh)])
  · intro hn
    refine ⟨ε • μ, by simp [norm_smul, hμ, abs_of_nonneg hε], ?_⟩
    simp only [intervalClassifier, proj_plus hμ, ite_eq_right hn]
    split <;> simp

theorem error_pos (hμ : ‖μ‖ = 1) (hε : 0 ≤ ε) (l h : EReal) :
    errorEvent ε (intervalClassifier μ l h) .pos =
      (fun x => ⟪μ, x⟫) ⁻¹' {t : ℝ | h < ((t - ε : ℝ) : EReal)}ᶜ := by
  ext x
  simp only [errorEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff]
  constructor
  · rintro ⟨δ, hδ, he⟩ hlt
    exact he (by simp [intervalClassifier, lt_of_lt_of_le hlt (proj_bounds hμ x δ hδ).1])
  · intro hn
    refine ⟨(-ε) • μ, by simp [norm_smul, hμ, abs_of_nonneg hε], ?_⟩
    simp only [intervalClassifier, proj_minus hμ, ite_eq_right hn]
    split <;> simp

theorem error_zero (hμ : ‖μ‖ = 1) (hε : 0 ≤ ε) (l h : EReal) :
    errorEvent ε (intervalClassifier μ l h) .zero =
      (fun x => ⟪μ, x⟫) ⁻¹' ({t : ℝ | l ≤ ((t - ε : ℝ) : EReal)} ∩
        {t : ℝ | ((t + ε : ℝ) : EReal) ≤ h})ᶜ := by
  ext x
  simp only [errorEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨δ, hδ, he⟩ ⟨h₁, h₂⟩
    obtain ⟨ha, hb⟩ := proj_bounds hμ x δ hδ
    exact he (by simp [intervalClassifier, not_lt.mpr (h₁.trans ha), not_lt.mpr (hb.trans h₂)])
  · intro hn
    by_cases h₁ : l ≤ ((⟪μ, x⟫ - ε : ℝ) : EReal)
    · have hb := lt_of_not_ge (fun h₂ => hn ⟨h₁, h₂⟩)
      refine ⟨ε • μ, by simp [norm_smul, hμ, abs_of_nonneg hε], ?_⟩
      simp only [intervalClassifier, proj_plus hμ, ite_eq_left hb]
      exact by decide
    · refine ⟨(-ε) • μ, by simp [norm_smul, hμ, abs_of_nonneg hε], ?_⟩
      simp only [intervalClassifier, proj_minus hμ, ite_eq_left (lt_of_not_ge h₁)]
      split <;> simp

private theorem proj_compl
    (hproj : ∀ a : ℝ, (multivariateGaussian (a • μ) 1).map (fun x => ⟪μ, x⟫) =
      gaussianReal a 1) (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (multivariateGaussian (a • μ) 1).real ((fun x => ⟪μ, x⟫) ⁻¹' sᶜ) =
      1 - (gaussianReal a 1).real s := by
  have hm : Measurable (fun x => ⟪μ, x⟫) :=
    (continuous_const.inner continuous_id).measurable
  rw [← probReal_compl_eq_one_sub hs, ← hproj a, Measure.real_def, Measure.real_def,
    Measure.map_apply hm hs.compl]

private theorem measurable_lower (ε : ℝ) (l : EReal) :
    MeasurableSet {t : ℝ | l ≤ ((t - ε : ℝ) : EReal)} :=
  measurableSet_le measurable_const (measurable_id.sub measurable_const).coe_real_ereal

private theorem measurable_upper (ε : ℝ) (h : EReal) :
    MeasurableSet {t : ℝ | ((t + ε : ℝ) : EReal) ≤ h} :=
  measurableSet_le (measurable_id.add measurable_const).coe_real_ereal measurable_const

private theorem mass_strict (f g : ℝ → EReal)
    (hfg : {x | f x = g x}.Subsingleton) :
    (gaussianReal 0 1).real {t : ℝ | f t ≤ g t} =
      (gaussianReal 0 1).real {t : ℝ | f t < g t} := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  apply measureReal_congr
  apply ae_iff.mpr
  refine measure_mono_null ?_ (hfg.measure_zero _)
  intro x hx
  by_contra he
  simp only [Set.mem_ofPred_eq] at he hx
  exact hx ⟨fun hle => lt_of_le_of_ne hle he, le_of_lt⟩

private theorem mass_middle_aux (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {s t : Set ℝ} (ht : MeasurableSet t)
    (hcover : (s ∩ t).Nonempty → s ∪ t = Set.univ) {v : ℝ} (hv : 0 ≤ v) :
    v * ρ.real (s ∩ t) = max 0 (v * ρ.real s + v * ρ.real t - v) := by
  rw [← mul_add, ← measureReal_union_add_inter (μ := ρ) (s := s) ht]
  rcases Set.eq_empty_or_nonempty (s ∩ t) with he | he
  · rw [he, measureReal_empty, mul_zero, add_zero, max_eq_left]
    exact sub_nonpos.mpr (mul_le_of_le_one_right hv measureReal_le_one)
  · rw [hcover he, probReal_univ, mul_add, mul_one, add_sub_cancel_left, max_eq_right]
    exact mul_nonneg hv measureReal_nonneg

theorem mass_middle (ε : ℝ) (l h : EReal) {v : ℝ} (hv : 0 ≤ v) :
    v * (gaussianReal 0 1).real ({t : ℝ | l ≤ ((t - ε : ℝ) : EReal)} ∩
        {t : ℝ | ((t + ε : ℝ) : EReal) ≤ h}) =
      max 0 (rightMass 0 v ε l + leftMass 0 v ε h - v) := by
  rw [mass_middle_aux _ (measurable_upper ε h) _ hv]
  · unfold rightMass leftMass
    rw [mass_strict (fun _ => l) (fun x => ((x - ε : ℝ) : EReal)) ?_,
        mass_strict (fun x => ((x + ε : ℝ) : EReal)) (fun _ => h) ?_]
    · intro x hx y hy
      simp only [Set.mem_ofPred_eq] at hx hy
      linarith [EReal.coe_injective (hx.trans hy.symm)]
    · intro x hx y hy
      simp only [Set.mem_ofPred_eq] at hx hy
      linarith [EReal.coe_injective (hx.symm.trans hy)]
  · rintro ⟨x, h₁, h₂⟩
    apply Set.eq_univ_of_forall
    intro y
    rcases le_total x y with hxy | hyx
    · exact Or.inl (le_trans h₁ (EReal.coe_le_coe_iff.mpr (sub_le_sub hxy (le_refl ε))))
    · exact Or.inr (le_trans (EReal.coe_le_coe_iff.mpr (add_le_add hyx (le_refl ε))) h₂)

/-- The accuracy at ordered cuts, including infinite cuts. -/
theorem accuracy {neg pos u v w : ℝ}
    (hμ : ‖μ‖ = 1) (hε : 0 ≤ ε) (hlh : l ≤ h) (hv : 0 ≤ v)
    (hsum : u + v + w = 1)
    (hproj : ∀ a : ℝ, (multivariateGaussian (a • μ) 1).map (fun x => ⟪μ, x⟫) =
      gaussianReal a 1) :
    1 - robustRisk μ neg pos u v w ε (intervalClassifier μ l h) =
      leftMass neg u ε l + max 0 (rightMass 0 v ε l + leftMass 0 v ε h - v) +
        rightMass pos w ε h := by
  have hm₁ : MeasurableSet {t : ℝ | ((t + ε : ℝ) : EReal) < l} :=
    measurableSet_lt (measurable_id.add measurable_const).coe_real_ereal measurable_const
  have hm₂ : MeasurableSet {t : ℝ | h < ((t - ε : ℝ) : EReal)} :=
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).coe_real_ereal
  have hm := proj_compl hproj 0 ((measurable_lower ε l).inter (measurable_upper ε h))
  rw [zero_smul] at hm
  unfold robustRisk
  rw [error_neg hμ hε hlh, error_zero hμ hε l h, error_pos hμ hε l h,
    proj_compl hproj neg hm₁, hm, proj_compl hproj pos hm₂, ← mass_middle ε l h hv]
  unfold leftMass rightMass
  linarith only [hsum]

end

end RobeyThreeClassInterval.Interval
