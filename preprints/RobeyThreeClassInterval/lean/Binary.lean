module

public import Problems.RobeyThreeClassInterval.Statement
public import Problems.RobeyThreeClassInterval.Ordering

@[expose] public section

namespace RobeyThreeClassInterval

open MeasureTheory ProbabilityTheory

noncomputable section

def leftMass (a u ε : ℝ) (c : EReal) : ℝ :=
  u * (gaussianReal a 1).real {t : ℝ | ((t + ε : ℝ) : EReal) < c}

def rightMass (b v ε : ℝ) (c : EReal) : ℝ :=
  v * (gaussianReal b 1).real {t : ℝ | c < ((t - ε : ℝ) : EReal)}

variable {a b u v ε t : ℝ} {c d : EReal}

private lemma log_weighted_gaussian (h : 0 < u) (a t : ℝ) :
    Real.log (u * gaussianPDFReal a 1 t) =
      Real.log u + (Real.log (Real.sqrt (2 * Real.pi))⁻¹ + (-(t - a) ^ 2 / 2)) := by
  rw [Real.log_mul h.ne' (gaussianPDFReal_pos a 1 t one_ne_zero).ne']
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

theorem binaryThreshold_density_left (hu : 0 ≤ u) (hv : 0 ≤ v) (hab : 2 * ε < b - a)
    (ht : (t : EReal) ≤ binaryThreshold a b u v ε) :
    v * gaussianPDFReal (b - ε) 1 t ≤ u * gaussianPDFReal (a + ε) 1 t := by
  rcases hu.eq_or_lt with h | h
  · simp [binaryThreshold, ← h] at ht
  rcases hv.eq_or_lt with k | k
  · rw [← k, zero_mul]
    exact mul_nonneg hu (gaussianPDFReal_nonneg _ _ _)
  rw [binaryThreshold, ite_eq_right h.ne', ite_eq_right k.ne', EReal.coe_le_coe_iff,
    ← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr hab), Real.log_div h.ne' k.ne'] at ht
  rw [← Real.log_le_log_iff (mul_pos k (gaussianPDFReal_pos _ _ _ one_ne_zero))
    (mul_pos h (gaussianPDFReal_pos _ _ _ one_ne_zero)),
    log_weighted_gaussian k, log_weighted_gaussian h]
  linarith

theorem binaryThreshold_density_right (hu : 0 ≤ u) (hv : 0 ≤ v) (hab : 2 * ε < b - a)
    (ht : binaryThreshold a b u v ε ≤ (t : EReal)) :
    u * gaussianPDFReal (a + ε) 1 t ≤ v * gaussianPDFReal (b - ε) 1 t := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_nonneg hv (gaussianPDFReal_nonneg _ _ _)
  rcases hv.eq_or_lt with k | k
  · simp [binaryThreshold, h.ne', ← k] at ht
  rw [binaryThreshold, ite_eq_right h.ne', ite_eq_right k.ne', EReal.coe_le_coe_iff,
    ← le_sub_iff_add_le', div_le_iff₀ (sub_pos.mpr hab), Real.log_div h.ne' k.ne'] at ht
  rw [← Real.log_le_log_iff (mul_pos h (gaussianPDFReal_pos _ _ _ one_ne_zero))
    (mul_pos k (gaussianPDFReal_pos _ _ _ one_ne_zero)),
    log_weighted_gaussian h, log_weighted_gaussian k]
  linarith

private lemma measurable_lowerCut (c : EReal) : MeasurableSet {t : ℝ | (t : EReal) < c} :=
  measurableSet_lt measurable_id.coe_real_ereal measurable_const

theorem leftMass_eq (a u ε : ℝ) (c : EReal) :
    leftMass a u ε c = u * (gaussianReal (a + ε) 1).real {t : ℝ | (t : EReal) < c} := by
  rw [leftMass, ← gaussianReal_map_add_const, Measure.real_def, Measure.real_def,
    Measure.map_apply (show Measurable (fun x : ℝ => x + ε) by fun_prop) (measurable_lowerCut c)]
  rfl

theorem rightMass_eq (b v ε : ℝ) (c : EReal) :
    rightMass b v ε c = v * (gaussianReal (b - ε) 1).real {t : ℝ | c < (t : EReal)} := by
  have hm : MeasurableSet {t : ℝ | c < (t : EReal)} :=
    measurableSet_lt measurable_const measurable_id.coe_real_ereal
  rw [rightMass, ← gaussianReal_map_sub_const, Measure.real_def, Measure.real_def,
    Measure.map_apply (show Measurable (fun x : ℝ => x - ε) by fun_prop) hm]
  rfl

theorem rightMass_eq_sub_leftMass (b v ε : ℝ) (c : EReal) :
    rightMass b v ε c = v - leftMass b v (-ε) c := by
  rw [rightMass_eq, leftMass_eq, ← sub_eq_add_neg]
  have h : {t : ℝ | c < (t : EReal)} =ᵐ[gaussianReal (b - ε) 1]
      {t : ℝ | (t : EReal) < c}ᶜ := by
    let _ : NullSingletonClass (gaussianReal (b - ε) 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [(gaussianReal (b - ε) 1).ae_ne c.toReal] with t ht
    change (c < (t : EReal)) ↔ (¬ (t : EReal) < c)
    have hne : c ≠ (t : EReal) := by
      intro heq
      apply ht
      rw [heq, EReal.toReal_coe]
    rw [not_lt, le_iff_lt_or_eq, or_iff_left hne]
  rw [measureReal_congr h, probReal_compl_eq_one_sub (measurable_lowerCut c)]
  ring

theorem weighted_gaussian_integral (a u : ℝ) (s : Set ℝ) :
    u * (gaussianReal a 1).real s = ∫ t in s, u * gaussianPDFReal a 1 t := by
  rw [Measure.real_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun t => gaussianPDFReal_nonneg _ _ t)),
    integral_const_mul]

theorem leftMass_sub (a u ε : ℝ) (hcd : c ≤ d) :
    leftMass a u ε d - leftMass a u ε c =
      ∫ t in {t : ℝ | (t : EReal) < d} \ {t : ℝ | (t : EReal) < c},
        u * gaussianPDFReal (a + ε) 1 t := by
  have h : {t : ℝ | (t : EReal) < c} ⊆ {t : ℝ | (t : EReal) < d} :=
    fun _ ht => lt_of_lt_of_le ht hcd
  rw [leftMass_eq, leftMass_eq, ← mul_sub, ← measureReal_sdiff h (measurable_lowerCut c),
    weighted_gaussian_integral]

theorem binaryMass_mono (hu : 0 ≤ u) (hv : 0 ≤ v) (hab : 2 * ε < b - a)
    (hcd : c ≤ d) (hd : d ≤ binaryThreshold a b u v ε) :
    leftMass a u ε c + rightMass b v ε c ≤ leftMass a u ε d + rightMass b v ε d := by
  rw [rightMass_eq_sub_leftMass, rightMass_eq_sub_leftMass]
  suffices leftMass b v (-ε) d - leftMass b v (-ε) c ≤
      leftMass a u ε d - leftMass a u ε c by linarith
  rw [leftMass_sub _ _ _ hcd, leftMass_sub _ _ _ hcd, ← sub_eq_add_neg]
  apply setIntegral_mono_on ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn
    ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn
    ((measurable_lowerCut d).diff (measurable_lowerCut c))
  intro t ht
  exact binaryThreshold_density_left hu hv hab (le_trans (le_of_lt ht.1) hd)

theorem binaryMass_anti (hu : 0 ≤ u) (hv : 0 ≤ v) (hab : 2 * ε < b - a)
    (hcd : c ≤ d) (hc : binaryThreshold a b u v ε ≤ c) :
    leftMass a u ε d + rightMass b v ε d ≤ leftMass a u ε c + rightMass b v ε c := by
  rw [rightMass_eq_sub_leftMass, rightMass_eq_sub_leftMass]
  suffices leftMass a u ε d - leftMass a u ε c ≤
      leftMass b v (-ε) d - leftMass b v (-ε) c by linarith
  rw [leftMass_sub _ _ _ hcd, leftMass_sub _ _ _ hcd, ← sub_eq_add_neg]
  apply setIntegral_mono_on ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn
    ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn
    ((measurable_lowerCut d).diff (measurable_lowerCut c))
  intro t ht
  exact binaryThreshold_density_right hu hv hab (le_trans hc (le_of_not_gt ht.2))

theorem binaryMass_le (hu : 0 ≤ u) (hv : 0 ≤ v) (hab : 2 * ε < b - a) (c : EReal) :
    leftMass a u ε c + rightMass b v ε c ≤
      leftMass a u ε (binaryThreshold a b u v ε) +
      rightMass b v ε (binaryThreshold a b u v ε) := by
  rcases le_total c (binaryThreshold a b u v ε) with h | h
  · exact binaryMass_mono hu hv hab h le_rfl
  · exact binaryMass_anti hu hv hab h le_rfl

theorem gaussian_crossing (hu : 0 ≤ u) (hv : 0 ≤ v) (hab : a < b) :
    Crossing (fun x => u * gaussianPDFReal a 1 x) (fun x => v * gaussianPDFReal b 1 x) := by
  intro x y hxy hx
  dsimp only at hx ⊢
  rcases hv.eq_or_lt with hv | hv
  · rw [← hv, zero_mul] at hx
    exact (hx.not_ge (mul_nonneg hu (gaussianPDFReal_nonneg _ _ _))).elim
  rcases hu.eq_or_lt with hu | hu
  · rw [← hu, zero_mul]
    exact mul_pos hv (gaussianPDFReal_pos _ _ _ one_ne_zero)
  rw [← Real.log_lt_log_iff (mul_pos hu (gaussianPDFReal_pos _ _ _ one_ne_zero))
    (mul_pos hv (gaussianPDFReal_pos _ _ _ one_ne_zero)),
    log_weighted_gaussian hu, log_weighted_gaussian hv] at hx ⊢
  linarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hxy)]

def intervalMass (a b u v w ε : ℝ) (l h : EReal) : ℝ :=
  leftMass a u ε l + max 0 (rightMass 0 v ε l + leftMass 0 v ε h - v) + rightMass b w ε h

variable {w : ℝ} {l h : EReal}

theorem rightMass_add_leftMass_le (hv : 0 ≤ v) (hε : 0 ≤ ε) (a : ℝ) (c : EReal) :
    rightMass a v ε c + leftMass a v ε c ≤ v := by
  rw [rightMass_eq_sub_leftMass, sub_add, sub_le_self_iff]
  apply sub_nonneg.mpr
  apply mul_le_mul_of_nonneg_left _ hv
  refine measureReal_mono ?_
  intro t ht
  exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (show t + -ε ≤ t + ε by linarith)) ht

theorem intervalMass_same (hv : 0 ≤ v) (hε : 0 ≤ ε) (c : EReal) :
    intervalMass a b u v w ε c c = leftMass a u ε c + rightMass b w ε c := by
  rw [intervalMass, max_eq_left (sub_nonpos.mpr (rightMass_add_leftMass_le hv hε 0 c)), add_zero]

private theorem pool_binary (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : 2 * ε < 0 - a) (hb : 2 * ε < b - 0) (hlh : l ≤ h)
    (hc : binaryThreshold 0 b v w ε ≤ binaryThreshold a 0 u v ε) :
    ∃ c : EReal, leftMass a u ε l + rightMass 0 v ε l ≤
        leftMass a u ε c + rightMass 0 v ε c ∧
      leftMass 0 v ε h + rightMass b w ε h ≤ leftMass 0 v ε c + rightMass b w ε c := by
  rcases le_total (binaryThreshold a 0 u v ε) l with hl | hl
  · exact ⟨l, le_rfl, binaryMass_anti hv hw hb hlh (hc.trans hl)⟩
  rcases le_total h (binaryThreshold 0 b v w ε) with hh | hh
  · exact ⟨h, binaryMass_mono hu hv ha hlh (hh.trans hc), le_rfl⟩
  exact ⟨max l (binaryThreshold 0 b v w ε),
    binaryMass_mono hu hv ha (le_max_left _ _) (max_le hl hc),
    binaryMass_anti hv hw hb (max_le hlh hh) (le_max_right _ _)⟩

/-- Of the common cut and the ordered pair of binary cuts, at least one has
weighted robust accuracy as large as any ordered pair of interval cuts. -/
theorem intervalMass_le_candidates (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hε : 0 ≤ ε) (ha : 2 * ε < -a) (hb : 2 * ε < b) (hlh : l ≤ h) :
    let c := binaryThreshold a b u w ε
    let lo := binaryThreshold a 0 u v ε
    let hi := binaryThreshold 0 b v w ε
    intervalMass a b u v w ε l h ≤ intervalMass a b u v w ε c c ∨
      lo ≤ hi ∧ intervalMass a b u v w ε l h ≤ intervalMass a b u v w ε lo hi := by
  intro c lo hi
  have ha' : 2 * ε < 0 - a := by linarith
  have hb' : 2 * ε < b - 0 := by linarith
  have hab : 2 * ε < b - a := by linarith
  have common (t : EReal) : leftMass a u ε t + rightMass b w ε t ≤
      intervalMass a b u v w ε c c := by
    rw [intervalMass_same hv hε]
    exact binaryMass_le hu hw hab t
  rcases le_total (rightMass 0 v ε l + leftMass 0 v ε h - v) 0 with hm | hm
  · left
    rw [intervalMass, max_eq_left hm, add_zero]
    refine le_trans (add_le_add le_rfl ?_) (common l)
    unfold rightMass
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hw
    exact fun t ht => lt_of_le_of_lt hlh ht
  rcases le_total lo hi with ho | ho
  · right
    refine ⟨ho, ?_⟩
    have h₁ : leftMass a u ε l + rightMass 0 v ε l ≤
        leftMass a u ε lo + rightMass 0 v ε lo := binaryMass_le hu hv ha' l
    have h₂ : leftMass 0 v ε h + rightMass b w ε h ≤
        leftMass 0 v ε hi + rightMass b w ε hi := binaryMass_le hv hw hb' h
    rw [intervalMass, max_eq_right hm, intervalMass]
    linarith [le_max_right (0 : ℝ) (rightMass 0 v ε lo + leftMass 0 v ε hi - v)]
  left
  obtain ⟨t, h₁, h₂⟩ := pool_binary hu hv hw ha' hb' hlh ho
  rw [intervalMass, max_eq_right hm]
  linarith [rightMass_add_leftMass_le hv hε 0 t, common t]

end

end RobeyThreeClassInterval
