import Problems.MetricIsometryBlowup.Lemmas.Basic

namespace MetricIsometryBlowup

def IntEPPA : Prop :=
  ∀ (X : Type) [Finite X] (M : MetricSpace X),
    (∀ x y, ∃ k : ℕ, M.dist x y = (k : ℝ)) →
    ∃ (Y : Type) (_ : Fintype Y) (N : MetricSpace Y) (i : X → Y),
      (∀ x y, N.dist (i x) (i y) = M.dist x y) ∧
      ∀ (U V : Set X) (p : U ≃ V),
        (∀ x y : U, M.dist x.val y.val = M.dist (p x).val (p y).val) →
        ∃ g : Equiv.Perm Y, (∀ u v, N.dist (g u) (g v) = N.dist u v) ∧
          ∀ x : U, g (i x.val) = i (p x).val

/-- Matching distances give an isometry of images, even with repeated points. -/
private theorem isometry_of_images {X A : Type} (M : MetricSpace X) (a b : A → X)
    (h : ∀ x y, M.dist (a x) (a y) = M.dist (b x) (b y)) :
    ∃ (V : Set X) (p : Set.range a ≃ V),
      (∀ x y : Set.range a, M.dist x.val y.val = M.dist (p x).val (p y).val) ∧
      ∀ x, (p (Set.rangeFactorization a x)).val = b x := by
  let s : Set.range a → A := fun x => x.property.choose
  have hs (x : Set.range a) : a (s x) = x.val := x.property.choose_spec
  let t : Set.range a → X := fun x => b (s x)
  have ht (x y : Set.range a) : M.dist x.val y.val = M.dist (t x) (t y) := by
    rw [← hs x, ← hs y]
    exact h _ _
  have inj : Function.Injective t := by
    intro x y he
    apply Subtype.ext
    apply M.eq_of_dist_eq_zero
    rw [ht, he, M.dist_self]
  refine ⟨Set.range t, Equiv.ofInjective t inj, ht, ?_⟩
  intro x
  change b (s (Set.rangeFactorization a x)) = b x
  apply M.eq_of_dist_eq_zero
  rw [← h, hs]
  exact M.dist_self (a x)

variable {n : ℕ}

private theorem row_eq {q : Mat n} (h : Pseudo q) {x y : Fin n} (hz : q x y = 0) :
    q x = q y := by
  funext z
  have h₁ := h.tri (x, y, z)
  have h₂ := h.tri (y, x, z)
  change 0 ≤ q x y + q y z - q x z at h₁
  change 0 ≤ q y x + q x z - q y z at h₂
  rw [h.symm y x] at h₂
  linarith

/-- The distinct rows of a pseudometric are the points of its metric quotient. -/
private theorem row_metric (q : Mat n) (h : Pseudo q) (hi : Integral q) :
    ∃ (M : MetricSpace (Set.range q)) (π : Fin n → Set.range q),
      (∀ x y, M.dist (π x) (π y) = q x y) ∧
      (∀ x y, ∃ k : ℕ, M.dist x y = (k : ℝ)) := by
  let s : Set.range q → Fin n := fun x => x.property.choose
  have hs (x : Set.range q) : q (s x) = x.val := x.property.choose_spec
  let M : MetricSpace (Set.range q) := {
    dist := fun x y => q (s x) (s y)
    dist_self := fun x => h.diag (s x)
    dist_comm := fun x y => h.symm (s x) (s y)
    dist_triangle := fun x y z => sub_nonneg.mp (h.tri (s x, s y, s z))
    eq_of_dist_eq_zero := by
      intro x y hz
      apply Subtype.ext
      rw [← hs x, ← hs y]
      exact row_eq h hz
  }
  let π := Set.rangeFactorization q
  refine ⟨M, π, ?_, fun x y => hi (s x) (s y)⟩
  have hp (x : Fin n) : q (s (π x)) = q x := hs (π x)
  intro x y
  change q (s (π x)) (s (π y)) = q x y
  rw [hp x, h.symm x, hp y, h.symm y]

theorem integral_witness (ep : IntEPPA) {n : ℕ} (q : Mat n) (h : Pseudo q) (hi : Integral q) :
    ∃ k, Witness q k := by
  obtain ⟨M, π, hπ, hI⟩ := row_metric q h hi
  obtain ⟨Y, F, N, i, hi', hext⟩ := ep (Set.range q) M hI
  refine ⟨Fintype.card Y, Y, F, N, i ∘ π, le_rfl, fun x y => (hi' _ _).trans (hπ x y), ?_⟩
  intro A f hf
  obtain ⟨V, p, hp, hp'⟩ := isometry_of_images M (fun x : A => π x.val)
      (fun x : A => π (f x.val)) (by
        intro x y
        rw [hπ, hπ]
        exact (hf _ x.property _ y.property).symm)
  obtain ⟨g, hg, hgp⟩ := hext _ V p hp
  refine ⟨g, hg, ?_⟩
  intro a ha
  exact (hgp (Set.rangeFactorization (fun x : A => π x.val) ⟨a, ha⟩)).trans
    (congrArg i (hp' ⟨a, ha⟩))

end MetricIsometryBlowup
