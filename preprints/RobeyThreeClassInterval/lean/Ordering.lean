module

public import Problems.RobeyThreeClassInterval.Statement

@[expose] public section

namespace RobeyThreeClassInterval

open Set

/-- A strict win for the higher mean persists on the right. -/
def Crossing (u v : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ≤ y → u x < v x → u y < v y

def Apart (d : ℝ) (A B : Set ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x + d ≤ y ∨ y + d ≤ x

def Before (d : ℝ) (A B : Set ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x + d ≤ y

def Served (A B C : Set ℝ) (u v w : ℝ → ℝ) (x t : ℝ) : Prop :=
  (x ∈ A ∧ t ≤ u x) ∨ (x ∈ B ∧ t ≤ v x) ∨ (x ∈ C ∧ t ≤ w x)

variable {d : ℝ} {A B C : Set ℝ} {u v w : ℝ → ℝ}

/-- A union of two upper sets covering S has one member covering S. -/
private theorem uniformWinner (uv : Crossing u v) (uw : Crossing u w) (S : Set ℝ)
    (hs : ∀ x ∈ S, u x < v x ∨ u x < w x) :
    (∀ x ∈ S, u x < v x) ∨ (∀ x ∈ S, u x < w x) := by
  by_cases h : ∀ x ∈ S, u x < v x
  · exact Or.inl h
  push Not at h
  obtain ⟨a, ha, hna⟩ := h
  right
  intro x hx
  rcases le_total a x with hax | hxa
  · exact uw hax ((hs a ha).resolve_left (not_lt.mpr hna))
  · exact (hs x hx).resolve_left (fun hh => (not_lt.mpr hna) (uv hxa hh))

/-- Peel off the lowest label in one step. Keep its points preceding all
strict wins by a higher label, and fill their prefix. Every remaining low
point can be reassigned to the same higher label, preserving separation. -/
theorem peelLowest (hd : 0 < d) (ab : Apart d A B) (ac : Apart d A C)
    (bc : Apart d B C) (uv : Crossing u v) (uw : Crossing u w) :
    ∃ L M H : Set ℝ, Before d L M ∧ Before d L H ∧ Apart d M H ∧
      L ∪ M ∪ H ⊆ A ∪ B ∪ C ∧
      ∀ x t, Served A B C u v w x t → Served L M H u v w x t := by
  classical
  let win := fun x => (x ∈ B ∧ u x < v x) ∨ (x ∈ C ∧ u x < w x)
  let keep := fun a => a ∈ A ∧ ∀ y, win y → a < y
  let pre := fun x => ∃ a, keep a ∧ x ≤ a
  let L := {x | x ∈ A ∪ B ∪ C ∧ pre x}
  let S := {x | x ∈ A ∧ ¬pre x}
  have lost : ∀ x ∈ S, u x < v x ∨ u x < w x := by
    intro x hx
    by_contra h
    apply hx.2
    refine ⟨x, ⟨hx.1, ?_⟩, le_rfl⟩
    intro y hy
    by_contra! hxy
    rcases hy with hy | hy
    · exact h (.inl (uv hxy hy.2))
    · exact h (.inr (uw hxy hy.2))
  have early : ∀ x t, pre x → Served A B C u v w x t → x ∈ L ∧ t ≤ u x := by
    rintro x t ⟨a, ha, hxa⟩ ht
    have hn : ¬win x := fun hw => (ha.2 x hw).not_ge hxa
    rcases ht with ⟨hx, ht⟩ | ⟨hx, ht⟩ | ⟨hx, ht⟩
    · exact ⟨⟨.inl (.inl hx), a, ha, hxa⟩, ht⟩
    · exact ⟨⟨.inl (.inr hx), a, ha, hxa⟩, ht.trans (le_of_not_gt
        (fun h => hn (.inl ⟨hx, h⟩)))⟩
    · exact ⟨⟨.inr hx, a, ha, hxa⟩, ht.trans (le_of_not_gt
        (fun h => hn (.inr ⟨hx, h⟩)))⟩
  have gap : ∀ x ∈ L, ∀ y ∈ A ∪ B ∪ C, ¬pre y → x + d ≤ y := by
    intro x hx y hy hn
    obtain ⟨a, ha, hxa⟩ := hx.2
    have hay : a < y := lt_of_not_ge fun h => hn ⟨a, ha, h⟩
    have big : a + d ≤ y := by
      rcases hy with (hy | hy) | hy
      · by_contra! h
        apply hn
        refine ⟨y, ⟨hy, ?_⟩, le_rfl⟩
        intro z hz
        have haz := ha.2 z hz
        have hg := (show a + d ≤ z ∨ z + d ≤ a from
          hz.elim (fun b => ab ha.1 b.1) (fun c => ac ha.1 c.1))
        rcases hg with h' | h' <;> linarith
      · rcases ab ha.1 hy with h | h <;> linarith
      · rcases ac ha.1 hy with h | h <;> linarith
    exact le_trans (add_le_add_left hxa _) big
  rcases uniformWinner uv uw S lost with hv | hw
  · refine ⟨L, {x | (x ∈ A ∨ x ∈ B) ∧ ¬pre x}, {x | x ∈ C ∧ ¬pre x},
      fun x hx y hy => gap x hx y (.inl hy.1) hy.2,
      fun x hx y hy => gap x hx y (.inr hy.1) hy.2, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact hx.1.elim (fun h => ac h hy.1) (fun h => bc h hy.1)
    · rintro x ((h | h) | h)
      · exact h.1
      · exact .inl h.1
      · exact .inr h.1
    · intro x t ht
      by_cases hp : pre x
      · exact .inl (early x t hp ht)
      rcases ht with ⟨h, ht⟩ | ⟨h, ht⟩ | ⟨h, ht⟩
      · exact .inr (.inl ⟨⟨.inl h, hp⟩, ht.trans (hv x ⟨h, hp⟩).le⟩)
      · exact .inr (.inl ⟨⟨.inr h, hp⟩, ht⟩)
      · exact .inr (.inr ⟨⟨h, hp⟩, ht⟩)
  · refine ⟨L, {x | x ∈ B ∧ ¬pre x}, {x | (x ∈ A ∨ x ∈ C) ∧ ¬pre x},
      fun x hx y hy => gap x hx y (.inl (.inr hy.1)) hy.2,
      fun x hx y hy => gap x hx y (hy.1.elim (fun h => .inl (.inl h)) Or.inr) hy.2,
      ?_, ?_, ?_⟩
    · intro x hx y hy
      exact hy.1.elim (fun h => (ab h hx.1).symm) (fun h => bc hx.1 h)
    · rintro x ((h | h) | h)
      · exact h.1
      · exact .inl (.inr h.1)
      · exact h.1.elim (fun a => .inl (.inl a)) Or.inr
    · intro x t ht
      by_cases hp : pre x
      · exact .inl (early x t hp ht)
      rcases ht with ⟨h, ht⟩ | ⟨h, ht⟩ | ⟨h, ht⟩
      · exact .inr (.inr ⟨⟨.inl h, hp⟩, ht.trans (hw x ⟨h, hp⟩).le⟩)
      · exact .inr (.inl ⟨⟨h, hp⟩, ht⟩)
      · exact .inr (.inr ⟨⟨.inr h, hp⟩, ht⟩)


theorem orderSeparated (hd : 0 < d) (ab : Apart d A B) (ac : Apart d A C)
    (bc : Apart d B C) (uv : Crossing u v) (uw : Crossing u w) (vw : Crossing v w) :
    ∃ L M H : Set ℝ, Before d L M ∧ Before d L H ∧ Before d M H ∧
      ∀ x t, Served A B C u v w x t → Served L M H u v w x t := by
  obtain ⟨L, Y, Z, ly, lz, yz, -, s⟩ := peelLowest hd ab ac bc uv uw
  have emp (X : Set ℝ) : Apart d X ∅ := fun _ _ _ h => False.elim h
  obtain ⟨M, H, J, mh, mj, -, sub, t⟩ := peelLowest hd yz (emp _) (emp _) vw vw
  have hh : Before d L (M ∪ H ∪ J) := by
    intro x hx y hy
    rcases sub hy with (h|h)|h
    · exact ly hx h
    · exact lz hx h
    · exact False.elim h
  refine ⟨L, M, H ∪ J, fun x hx y hy => hh hx (.inl (.inl hy)), ?_, ?_, ?_⟩
  · intro x hx y hy
    exact hy.elim (fun h => hh hx (.inl (.inr h))) (fun h => hh hx (.inr h))
  · intro x hx y hy
    exact hy.elim (fun h => mh hx h) (fun h => mj hx h)
  · intro x r hr
    rcases s x r hr with h|h
    · exact .inl h
    right
    rcases t x r (h.elim Or.inl (fun h => .inr (.inl h))) with e|e|e
    · exact .inl e
    · exact .inr ⟨.inl e.1, e.2⟩
    · exact .inr ⟨.inr e.1, e.2⟩

noncomputable def afterSet (ε : ℝ) (S : Set ℝ) : EReal :=
  ⨆ x ∈ S, ((x + ε : ℝ) : EReal)

/-- Every pointwise score on the separated sets is dominated by the
corresponding robust score of a single interval rule, allowing endpoints. -/
theorem intervalDomination {ε : ℝ} (he : 0 < ε) (ab : Apart (2*ε) A B)
    (ac : Apart (2*ε) A C) (bc : Apart (2*ε) B C)
    (uv : Crossing u v) (uw : Crossing u w) (vw : Crossing v w) :
    ∃ l h : EReal, l ≤ h ∧ ∀ x t, Served A B C u v w x t →
      (((x + ε : ℝ) : EReal) ≤ l ∧ t ≤ u x) ∨
      ((l ≤ ((x - ε : ℝ) : EReal) ∧ ((x + ε : ℝ) : EReal) ≤ h) ∧ t ≤ v x) ∨
      (h ≤ ((x - ε : ℝ) : EReal) ∧ t ≤ w x) := by
  obtain ⟨L, M, H, lm, lh, mh, s⟩ := orderSeparated (by positivity) ab ac bc uv uw vw
  have lower {X : Set ℝ} {x : ℝ} (hx : x ∈ X) : ((x + ε : ℝ) : EReal) ≤ afterSet ε X :=
    le_iSup₂_of_le x hx le_rfl
  refine ⟨afterSet ε L, afterSet ε (L ∪ M), ?_, ?_⟩
  · exact iSup₂_le fun x hx => lower (.inl hx)
  · intro x t ht
    rcases s x t ht with ⟨hx, hr⟩ | ⟨hx, hr⟩ | ⟨hx, hr⟩
    · exact .inl ⟨lower hx, hr⟩
    · refine .inr (.inl ⟨⟨?_, lower (.inr hx)⟩, hr⟩)
      exact iSup₂_le fun y hy => EReal.coe_le_coe_iff.mpr (by linarith [lm hy hx])
    · refine .inr (.inr ⟨?_, hr⟩)
      refine iSup₂_le fun y hy => EReal.coe_le_coe_iff.mpr ?_
      rcases hy with hy|hy
      · linarith [lh hy hx]
      · linarith [mh hy hx]

end RobeyThreeClassInterval
