module

public import Problems.RobeyThreeClassInterval.Binary

@[expose] public section

namespace RobeyThreeClassInterval

open MeasureTheory ProbabilityTheory Set

noncomputable section

private theorem score_bound {A B C L M H : Set ℝ} {u v w : ℝ → ℝ} {x d : ℝ}
    (hd : 0 < d) (ab : Apart d A B) (ac : Apart d A C) (bc : Apart d B C)
    (hu : 0 ≤ u x) (hv : 0 ≤ v x) (hw : 0 ≤ w x)
    (hs : ∀ t, Served A B C u v w x t → Served L M H u v w x t) :
    A.indicator u x + B.indicator v x + C.indicator w x ≤
      L.indicator u x + M.indicator v x + H.indicator w x := by
  have nn {D : Set ℝ} {f : ℝ → ℝ} (h : 0 ≤ f x) : 0 ≤ D.indicator f x :=
    by rw [indicator]; split <;> first | exact h | exact le_rfl
  have hl := nn (D := L) hu
  have hm := nn (D := M) hv
  have hh := nn (D := H) hw
  have aux (t : ℝ) (h : Served A B C u v w x t) :
      t ≤ L.indicator u x + M.indicator v x + H.indicator w x := by
    rcases hs t h with ⟨h, ht⟩|⟨h, ht⟩|⟨h, ht⟩
    · rw [indicator_of_mem h]; linarith
    · rw [indicator_of_mem h]; linarith
    · rw [indicator_of_mem h]; linarith
  have excl {P Q : Set ℝ} (h : Apart d P Q) (hx : x ∈ P) : x ∉ Q := by
    intro hq
    rcases h hx hq with h|h <;> linarith
  by_cases ha : x ∈ A
  · rw [indicator_of_mem ha, indicator_of_notMem (excl ab ha), indicator_of_notMem (excl ac ha),
        add_zero, add_zero]
    exact aux _ (.inl ⟨ha, le_rfl⟩)
  rw [indicator_of_notMem ha, zero_add]
  by_cases hb : x ∈ B
  · rw [indicator_of_mem hb, indicator_of_notMem (excl bc hb), add_zero]
    exact aux _ (.inr (.inl ⟨hb, le_rfl⟩))
  rw [indicator_of_notMem hb, zero_add]
  by_cases hc : x ∈ C
  · rw [indicator_of_mem hc]
    exact aux _ (.inr (.inr ⟨hc, le_rfl⟩))
  rw [indicator_of_notMem hc]
  exact add_nonneg (add_nonneg hl hm) hh

private theorem integrated {A B C L M H : Set ℝ} {u v w : ℝ → ℝ}
    (ma : MeasurableSet A) (mb : MeasurableSet B) (mc : MeasurableSet C)
    (ml : MeasurableSet L) (mm : MeasurableSet M) (mh : MeasurableSet H)
    (iu : Integrable u) (iv : Integrable v) (iw : Integrable w)
    (hyp : ∀ᵐ x ∂volume, A.indicator u x + B.indicator v x + C.indicator w x ≤
      L.indicator u x + M.indicator v x + H.indicator w x) :
    (∫ t in A, u t) + (∫ t in B, v t) + (∫ t in C, w t) ≤
      (∫ t in L, u t) + (∫ t in M, v t) + (∫ t in H, w t) := by
  rw [← integral_indicator ma, ← integral_indicator mb, ← integral_indicator mc,
    ← integral_indicator ml, ← integral_indicator mm, ← integral_indicator mh,
    ← integral_add (iu.indicator ma) (iv.indicator mb),
    ← integral_add (f := fun t => A.indicator u t + B.indicator v t) ((iu.indicator ma).add (iv.indicator mb)) (iw.indicator mc),
    ← integral_add (iu.indicator ml) (iv.indicator mm),
    ← integral_add (f := fun t => L.indicator u t + M.indicator v t) ((iu.indicator ml).add (iv.indicator mm)) (iw.indicator mh)]
  exact integral_mono_ae (((iu.indicator ma).add (iv.indicator mb)).add (iw.indicator mc))
    (((iu.indicator ml).add (iv.indicator mm)).add (iw.indicator mh)) hyp

theorem separated_mass_le {a b u v w ε : ℝ} (ha : a < 0) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (he : 0 < ε)
    (A B C : Set ℝ) (ma : MeasurableSet A) (mb : MeasurableSet B) (mc : MeasurableSet C)
    (ab : Apart (2 * ε) A B) (ac : Apart (2 * ε) A C) (bc : Apart (2 * ε) B C) :
    ∃ l h : EReal, l ≤ h ∧
      u * (gaussianReal a 1).real A + v * (gaussianReal 0 1).real B +
        w * (gaussianReal b 1).real C ≤
      leftMass a u ε l + v * (gaussianReal 0 1).real
        ({t : ℝ | l ≤ ((t - ε : ℝ) : EReal)} ∩ {t : ℝ | ((t + ε : ℝ) : EReal) ≤ h}) +
      rightMass b w ε h := by
  obtain ⟨l, h, hlh, hs⟩ := intervalDomination he ab ac bc (gaussian_crossing hu hv ha)
    (gaussian_crossing hu hw (ha.trans hb)) (gaussian_crossing hv hw hb)
  refine ⟨l, h, hlh, ?_⟩
  unfold leftMass rightMass
  simp only [weighted_gaussian_integral]
  have mp : Measurable (fun t : ℝ => ((t + ε : ℝ) : EReal)) :=
    (measurable_id.add measurable_const).coe_real_ereal
  have mn : Measurable (fun t : ℝ => ((t - ε : ℝ) : EReal)) :=
    (measurable_id.sub measurable_const).coe_real_ereal
  apply integrated ma mb mc (measurableSet_lt mp measurable_const)
    ((measurableSet_le measurable_const mn).inter (measurableSet_le mp measurable_const))
    (measurableSet_lt measurable_const mn) ((integrable_gaussianPDFReal _ _).const_mul _)
    ((integrable_gaussianPDFReal _ _).const_mul _) ((integrable_gaussianPDFReal _ _).const_mul _)
  filter_upwards [volume.ae_ne (l.toReal - ε), volume.ae_ne (h.toReal + ε)] with x hxl hxh
  apply score_bound (x := x) (u := fun t => u * gaussianPDFReal a 1 t)
    (v := fun t => v * gaussianPDFReal 0 1 t) (w := fun t => w * gaussianPDFReal b 1 t)
    (by positivity) ab ac bc (mul_nonneg hu (gaussianPDFReal_nonneg _ _ _))
    (mul_nonneg hv (gaussianPDFReal_nonneg _ _ _)) (mul_nonneg hw (gaussianPDFReal_nonneg _ _ _))
  intro t ht
  rcases hs x t ht with ⟨hx, hy⟩ | hx | ⟨hx, hy⟩
  · refine .inl ⟨lt_of_le_of_ne hx ?_, hy⟩
    intro eq
    apply hxl
    rw [← eq, EReal.toReal_coe, add_sub_cancel_right]
  · exact .inr (.inl hx)
  · refine .inr (.inr ⟨lt_of_le_of_ne hx ?_, hy⟩)
    intro eq
    apply hxh
    rw [eq, EReal.toReal_coe, sub_add_cancel]

end

end RobeyThreeClassInterval
