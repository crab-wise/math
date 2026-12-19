import Problems.MetricIsometryBlowup.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.EquivFin

namespace MetricIsometryBlowup

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ}

noncomputable def slack (d : Mat n) (t : Fin n × Fin n × Fin n) :=
  d t.1 t.2.1 + d t.2.1 t.2.2 - d t.1 t.2.2

structure Pseudo (d : Mat n) : Prop where
  diag : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ t, 0 ≤ slack d t

def Ties (d q : Mat n) : Prop := ∀ a b c e, d a b = d c e → q a b = q c e

def Integral (q : Mat n) : Prop := ∀ x y, ∃ k : ℕ, q x y = (k : ℝ)

theorem Pseudo.nonneg {d : Mat n} (h : Pseudo d) (x y : Fin n) : 0 ≤ d x y := by
  have ht := h.tri (x,y,x)
  change 0 ≤ d x y + d y x - d x x at ht
  rw [h.diag, h.symm y x] at ht
  linarith

/-- An EPPA witness for a pseudometric allows coincident images. -/
def Witness (d : Mat n) (k : ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : MetricSpace Y) (i : Fin n → Y),
    Fintype.card Y ≤ k ∧
    (∀ x y, M.dist (i x) (i y) = d x y) ∧
    ∀ (A : Finset (Fin n)) (f : Fin n → Fin n),
      (∀ a ∈ A, ∀ b ∈ A, d (f a) (f b) = d a b) →
      ∃ g : Equiv.Perm Y, (∀ u v, M.dist (g u) (g v) = M.dist u v) ∧
        ∀ a ∈ A, g (i a) = i (f a)

end MetricIsometryBlowup
