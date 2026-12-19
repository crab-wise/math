import Problems.MetricIsometryBlowup.Lemmas.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Ring

namespace MetricIsometryBlowup

variable {n : ℕ}

private abbrev Pattern (n : ℕ) :=
  (Fin n → Fin n → Fin n → Fin n → Prop) × ((Fin n × Fin n × Fin n) → Prop)

/-- Choose one integral representative per realized pattern and bound all their costs. -/
private theorem library (W : Mat n → ℕ → Prop)
    (rep : ∀ d : Mat n, Pseudo d → ∃ q : Mat n, Pseudo q ∧ Integral q ∧ Ties d q ∧
      ∀ t, 0 < slack d t ↔ 0 < slack q t)
    (int : ∀ q : Mat n, Pseudo q → Integral q → ∃ k, W q k)
    (mono : ∀ {d a b}, W d a → a ≤ b → W d b) :
    ∃ K, ∀ d : Mat n, Pseudo d → ∃ q : Mat n, Pseudo q ∧ W q K ∧ Ties d q ∧
      ∀ t, 0 < slack d t ↔ 0 < slack q t := by
  classical
  let code : {d : Mat n // Pseudo d} → Pattern n := fun d =>
    (fun a b c e => d.val a b = d.val c e, fun t => 0 < slack d.val t)
  have h : ∀ p : Set.range code, ∃ k, ∃ q : Mat n, Pseudo q ∧ W q k ∧
      (∀ a b c e, p.val.1 a b c e → q a b = q c e) ∧
      (∀ t, p.val.2 t ↔ 0 < slack q t) := by
    intro p
    obtain ⟨d, hd⟩ := p.property
    obtain ⟨q, hq, hi, ht, hs⟩ := rep d.val d.property
    obtain ⟨k, hk⟩ := int q hq hi
    rw [← hd]
    exact ⟨k, q, hq, hk, ht, hs⟩
  obtain ⟨k, hk⟩ := Classical.axiomOfChoice h
  refine ⟨Finset.univ.sup k, ?_⟩
  intro d hd
  let p : Set.range code := ⟨code ⟨d, hd⟩, ⟨d, hd⟩, rfl⟩
  obtain ⟨q, hq, hw, ht, hs⟩ := hk p
  exact ⟨q, hq, mono hw (Finset.le_sup (f := k) (Finset.mem_univ p)), ht, hs⟩

private noncomputable def positives (d : Mat n) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => 0 < slack d t

private theorem mem_positives {d : Mat n} {t : Fin n × Fin n × Fin n} :
    t ∈ positives d ↔ 0 < slack d t := by
  simp [positives]

private theorem eq_zero_of_empty {d : Mat n} (hd : Pseudo d)
    (he : ¬ (positives d).Nonempty) : d = 0 := by
  funext x y
  have h : slack d (x, y, x) ≤ 0 :=
    le_of_not_gt fun h => he ⟨_, mem_positives.mpr h⟩
  change d x y + d y x - d x x ≤ 0 at h
  rw [hd.diag, hd.symm y x] at h
  change d x y = 0
  linarith [hd.nonneg x y]

/-- Subtract the largest possible multiple of a representative. At least one
positive slack vanishes and every previously tight triangle stays tight. -/
private theorem reduce_slacks {d q : Mat n} (hd : Pseudo d) (hq : Pseudo q)
    (ht : Ties d q) (hs : ∀ t, 0 < slack d t ↔ 0 < slack q t)
    (hne : (positives d).Nonempty) :
    ∃ (c : ℝ) (r : Mat n), 0 < c ∧ Pseudo r ∧ Ties d r ∧
      (∀ x y, d x y = c * q x y + r x y) ∧ (positives r).card < (positives d).card := by
  obtain ⟨u, hu, hmin⟩ := (positives d).exists_min_image
    (fun t => slack d t / slack q t) hne
  let c := slack d u / slack q u
  have hdu := mem_positives.mp hu
  have hqu := (hs u).mp hdu
  have hc : 0 < c := div_pos hdu hqu
  let r : Mat n := fun x y => d x y - c * q x y
  have hr (t) : slack r t = slack d t - c * slack q t := by
    unfold slack r
    ring
  have hrt (t) : 0 ≤ slack r t := by
    rw [hr, sub_nonneg]
    by_cases h : 0 < slack q t
    · exact (le_div_iff₀ h).mp (hmin t (mem_positives.mpr ((hs t).mpr h)))
    · exact (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt h)).trans (hd.tri t)
  have hsub : positives r ⊆ positives d := by
    intro t h
    apply mem_positives.mpr
    have hp := mem_positives.mp h
    rw [hr, sub_pos] at hp
    exact (mul_nonneg hc.le (hq.tri t)).trans_lt hp
  refine ⟨c, r, hc, ⟨?_, ?_, hrt⟩, ?_, ?_, Finset.card_lt_card ?_⟩
  · intro x
    simp [r, hd.diag, hq.diag]
  · intro x y
    unfold r
    rw [hd.symm x y, hq.symm x y]
  · intro a b x y h
    unfold r
    rw [h, ht a b x y h]
  · intro x y
    unfold r
    ring
  · refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨u, hu, ?_⟩
    rw [mem_positives, hr, show c * slack q u = slack d u from div_mul_cancel₀ _ hqu.ne',
      sub_self]
    exact lt_irrefl _

/-- A cost bound for integral representatives yields a bound for all pseudometrics
by induction on the number of strictly positive triangle slacks. -/
theorem uniform (n : ℕ) (W : Mat n → ℕ → Prop)
    (rep : ∀ d : Mat n, Pseudo d → ∃ q : Mat n, Pseudo q ∧ Integral q ∧ Ties d q ∧
      ∀ t, 0 < slack d t ↔ 0 < slack q t)
    (int : ∀ q : Mat n, Pseudo q → Integral q → ∃ k, W q k)
    (zero : W 0 1)
    (mono : ∀ {d a b}, W d a → a ≤ b → W d b)
    (step : ∀ {d q r : Mat n} {c : ℝ} {a b : ℕ}, 0 < c → Ties d q → Ties d r →
      (∀ x y, d x y = c * q x y + r x y) → W q a → W r b → W d (a*b)) :
    ∃ k, ∀ d : Mat n, Pseudo d → W d k := by
  obtain ⟨K, hK⟩ := library W rep int mono
  have bound (m : ℕ) :
      ∃ k, ∀ d : Mat n, Pseudo d → (positives d).card ≤ m → W d k := by
    induction m with
    | zero =>
      refine ⟨1, ?_⟩
      intro d hd hm
      have he : ¬ (positives d).Nonempty :=
        fun h => (Nat.not_lt_of_ge hm) (Finset.card_pos.mpr h)
      rw [eq_zero_of_empty hd he]
      exact zero
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨max 1 (K*k), ?_⟩
      intro d hd hm
      by_cases he : (positives d).Nonempty
      · obtain ⟨q, hq, hw, ht, hs⟩ := hK d hd
        obtain ⟨c, r, hc, hr, ht', heq, hlt⟩ := reduce_slacks hd hq ht hs he
        have wr := hk r hr (Nat.le_of_lt_succ (hlt.trans_le hm))
        exact mono (step hc ht ht' heq hw wr) (le_max_right _ _)
      · rw [eq_zero_of_empty hd he]
        exact mono zero (le_max_left _ _)
  obtain ⟨k, hk⟩ := bound (Fintype.card (Fin n × Fin n × Fin n))
  exact ⟨k, fun d hd => hk d hd (Finset.card_le_univ _)⟩

end MetricIsometryBlowup
