import Problems.MetricIsometryBlowup.Lemmas.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pigeonhole

namespace MetricIsometryBlowup

private noncomputable def roundedDiff (a b : ℕ) (x : ℝ) : ℝ :=
  (⌊(b : ℝ) * x⌋ : ℝ) - (⌊(a : ℝ) * x⌋ : ℝ)

private def noCarry (k : ℕ) (x y : ℝ) : Prop :=
  ⌊(k : ℝ) * x⌋ + ⌊(k : ℝ) * y⌋ = ⌊(k : ℝ) * x + (k : ℝ) * y⌋

private theorem roundedDiff_add (a b : ℕ) (x y : ℝ)
    (h : noCarry a x y ↔ noCarry b x y) :
    roundedDiff a b x + roundedDiff a b y = roundedDiff a b (x + y) := by
  unfold noCarry at h
  unfold roundedDiff
  rw [mul_add, mul_add]
  norm_cast
  have ha := Int.le_floor_add ((a : ℝ) * x) ((a : ℝ) * y)
  have ha' := Int.le_floor_add_floor ((a : ℝ) * x) ((a : ℝ) * y)
  have hb := Int.le_floor_add ((b : ℝ) * x) ((b : ℝ) * y)
  have hb' := Int.le_floor_add_floor ((b : ℝ) * x) ((b : ℝ) * y)
  omega

private theorem roundedDiff_pos {a b : ℕ} (hab : a < b) (x y z : ℝ)
    (h : 4 ≤ x + y - z) :
    0 < roundedDiff a b x + roundedDiff a b y - roundedDiff a b z := by
  have hgap : (1 : ℝ) ≤ (b : ℝ) - a := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast Nat.succ_le_of_lt hab
  have hlarge : 4 ≤ ((b : ℝ) - a) * (x + y - z) := by
    exact h.trans (le_mul_of_one_le_left (by linarith) hgap)
  rw [sub_mul, mul_sub, mul_add, mul_sub, mul_add] at hlarge
  unfold roundedDiff
  linarith only [hlarge, Int.sub_one_lt_floor ((b : ℝ) * x), Int.floor_le ((a : ℝ) * x),
    Int.sub_one_lt_floor ((b : ℝ) * y), Int.floor_le ((a : ℝ) * y),
    Int.floor_le ((b : ℝ) * z), Int.sub_one_lt_floor ((a : ℝ) * z)]

private theorem roundedDiff_nat (a b : ℕ) (x : ℝ) (h : 0 ≤ roundedDiff a b x) :
    ∃ k : ℕ, roundedDiff a b x = (k : ℝ) := by
  unfold roundedDiff at *
  rw [← Int.cast_sub] at *
  refine ⟨(⌊(b : ℝ) * x⌋ - ⌊(a : ℝ) * x⌋).toNat, ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg (Int.cast_nonneg_iff.mp h)).symm

private theorem repeatedColor {α : Type} [Finite α] (f : ℕ → α) :
    ∃ a b : ℕ, a < b ∧ f a = f b := by
  obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact ⟨a, b, hab, heq⟩
  · exact ⟨b, a, hba, heq.symm⟩

variable {n : ℕ}

/-- Two dilations with the same floor carries give an integer pseudometric
that preserves all distance ties and all tight triangles. -/
theorem integer_rep (d : Mat n) (hd : Pseudo d) :
    ∃ q : Mat n, Pseudo q ∧ Integral q ∧ Ties d q ∧ ∀ t, 0 < slack d t ↔ 0 < slack q t := by
  obtain ⟨r, hr⟩ := Finite.exists_le (fun t => 4 / slack d t)
  let u : Mat n := fun x y => r * d x y
  have hu (t) : slack u t = r * slack d t := by
    simp only [slack, u, mul_sub, mul_add]
  let color : ℕ → Fin n × Fin n × Fin n → Prop :=
    fun k t => noCarry k (u t.1 t.2.1) (u t.2.1 t.2.2)
  obtain ⟨a, b, hab, hcolor⟩ := repeatedColor color
  let q : Mat n := fun x y => roundedDiff a b (u x y)
  have ht : Ties d q := by
    intro i j k l h
    simp only [q, u, h]
  have hzero (t) (h : slack d t = 0) : slack q t = 0 := by
    have he : u t.1 t.2.1 + u t.2.1 t.2.2 = u t.1 t.2.2 := by
      apply sub_eq_zero.mp
      change slack u t = 0
      rw [hu, h, mul_zero]
    unfold slack q
    rw [roundedDiff_add a b _ _ (Iff.of_eq (congrFun hcolor t)), he, sub_self]
  have hpos (t) (h : 0 < slack d t) : 0 < slack q t := by
    apply roundedDiff_pos hab
    change 4 ≤ slack u t
    rw [hu]
    exact (div_le_iff₀ h).mp (hr t)
  have hq : Pseudo q := by
    refine ⟨?_, fun x y => ht _ _ _ _ (hd.symm x y), ?_⟩
    · intro x
      simp [q, u, hd.diag, roundedDiff]
    · intro t
      rcases (hd.tri t).eq_or_lt with h | h
      · exact (hzero t h.symm).ge
      · exact (hpos t h).le
  refine ⟨q, hq, fun x y => roundedDiff_nat a b _ (hq.nonneg x y), ht, fun t => ⟨hpos t, ?_⟩⟩
  intro h
  exact (hd.tri t).lt_of_ne fun he => h.ne (hzero t he.symm).symm

end MetricIsometryBlowup
