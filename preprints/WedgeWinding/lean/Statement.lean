module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic

/-!
# Nonzero winding under gluing at one vertex

Defant and Liu, *Homology in Combinatorial Refraction Billiards*,
arXiv:2502.06013v2, Conjecture 5.3, using Proposition 2.4 and Remark 1.5.
-/

@[expose] public section

namespace WedgeWinding

open scoped Classical

/-- The bijection gives the occupant of each slot. The direction is +1 when
`forward` is true and -1 when it is false. -/
structure State (V : Type*) [Fintype V] where
  occupant : ZMod (Fintype.card V) ≃ V
  i : ZMod (Fintype.card V)
  forward : Bool

variable {V : Type*} [Fintype V]

/-- Swap the occupants at `i` and `i + 1`, then advance using the updated direction. -/
noncomputable def step (G : SimpleGraph V) (s : State V) : State V :=
  let forward :=
    if G.Adj (s.occupant s.i) (s.occupant (s.i + 1)) then !s.forward else s.forward
  { occupant := (Equiv.swap s.i (s.i + 1)).trans s.occupant
    i := if forward then s.i + 1 else s.i - 1
    forward := forward }

/-- Signed motion of `v` in the swap, measured from the pre-step state. -/
noncomputable def increment (s : State V) (v : V) : ℤ :=
  (if s.occupant s.i = v then 1 else 0) -
    (if s.occupant (s.i + 1) = v then 1 else 0)

/-- Total signed motion over the first `k` swaps, including the swap at time zero. -/
noncomputable def cumulativeCount (G : SimpleGraph V) (s : State V) (k : ℕ) (v : V) : ℤ :=
  ∑ t ∈ Finset.range k, increment ((step G)^[t] s) v

/-- Both two-vertex graphs qualify by convention. For three or more vertices
the entire state must return with nonzero signed motion for some vertex. -/
def NonEnsnaring (G : SimpleGraph V) : Prop :=
  Fintype.card V = 2 ∨
    (3 ≤ Fintype.card V ∧ ∃ (s : State V) (k : ℕ) (v : V),
      0 < k ∧ (step G)^[k] s = s ∧ cumulativeCount G s k v ≠ 0)

/-- The two copies cover the vertex set of `K`, share precisely the chosen
vertices `a` and `b`, and contribute exactly the edges of `K`. -/
def IsWedge {A B C : Type*} (G : SimpleGraph A) (H : SimpleGraph B)
    (a : A) (b : B) (K : SimpleGraph C) : Prop :=
  ∃ (f : A ↪ C) (g : B ↪ C),
    Set.range f ∪ Set.range g = Set.univ ∧
    (∀ x y, f x = g y ↔ x = a ∧ y = b) ∧
    K = G.map f ⊔ H.map g

/-- Defant and Liu's Conjecture 5.3 for all choices of the gluing vertices. -/
def TargetConjecture : Prop :=
  ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
    (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B) (K : SimpleGraph C),
    NonEnsnaring G → NonEnsnaring H → IsWedge G H a b K → NonEnsnaring K

end WedgeWinding
