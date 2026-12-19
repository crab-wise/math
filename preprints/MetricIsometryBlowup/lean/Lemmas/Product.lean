import Problems.MetricIsometryBlowup.Lemmas.Basic
import Mathlib.Data.Fintype.Prod

namespace MetricIsometryBlowup

variable {n : ℕ}

theorem witness_mono {d : Mat n} {a b : ℕ} (h : Witness d a) (hab : a ≤ b) :
    Witness d b := by
  obtain ⟨Y, fY, M, i, hk, rest⟩ := h
  exact ⟨Y, fY, M, i, hk.trans hab, rest⟩

theorem witness_zero : Witness (0 : Mat n) 1 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => (), by simp, ?_, ?_⟩
  · intro x y
    rfl
  · intro A f hf
    exact ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Weighted sum of distances on the Cartesian product of two extensions. -/
@[instance_reducible] noncomputable def weighted {Y Z : Type} (M : MetricSpace Y) (N : MetricSpace Z)
    (c : ℝ) (hc : 0 < c) : MetricSpace (Y × Z) where
  dist u v := c * M.dist u.1 v.1 + N.dist u.2 v.2
  dist_self u := by rw [M.dist_self, N.dist_self, mul_zero, add_zero]
  dist_comm u v := by rw [M.dist_comm, N.dist_comm]
  dist_triangle u v w := by
    have h := mul_le_mul_of_nonneg_left (M.dist_triangle u.1 v.1 w.1) hc.le
    rw [mul_add] at h
    linarith only [h, N.dist_triangle u.2 v.2 w.2]
  eq_of_dist_eq_zero := by
    intro u v h
    have hy : 0 ≤ M.dist u.1 v.1 := @dist_nonneg _ M.toPseudoMetricSpace _ _
    have hz : 0 ≤ N.dist u.2 v.2 := @dist_nonneg _ N.toPseudoMetricSpace _ _
    have hm : c * M.dist u.1 v.1 = 0 := le_antisymm (by linarith only [h, hz])
      (mul_nonneg hc.le hy)
    exact Prod.ext (M.eq_of_dist_eq_zero ((mul_eq_zero.mp hm).resolve_left hc.ne'))
      (N.eq_of_dist_eq_zero (by linarith only [h, hm]))

theorem witness_step {d q r : Mat n} {c : ℝ} {a b : ℕ}
    (hc : 0 < c) (hq : Ties d q) (hr : Ties d r)
    (hd : ∀ x y, d x y = c * q x y + r x y)
    (wq : Witness q a) (wr : Witness r b) : Witness d (a * b) := by
  obtain ⟨Y, fY, M, i, ha, hi, hM⟩ := wq
  obtain ⟨Z, fZ, N, j, hb, hj, hN⟩ := wr
  refine ⟨Y × Z, inferInstance, weighted M N c hc, fun x => (i x, j x), ?_, ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul ha hb
  · intro x y
    change c * M.dist (i x) (i y) + N.dist (j x) (j y) = d x y
    rw [hi, hj, hd]
  · intro A f hf
    obtain ⟨g, hg, eg⟩ := hM A f (fun x hx y hy => hq _ _ _ _ (hf x hx y hy))
    obtain ⟨l, hl, el⟩ := hN A f (fun x hx y hy => hr _ _ _ _ (hf x hx y hy))
    refine ⟨Equiv.prodCongr g l, ?_, fun x hx => Prod.ext (eg x hx) (el x hx)⟩
    intro u v
    change c * M.dist (g u.1) (g v.1) + N.dist (l u.2) (l v.2) =
      c * M.dist u.1 v.1 + N.dist u.2 v.2
    rw [hg, hl]

/-- Relabel an arbitrary witness, preserving its cardinality. -/
theorem witness_fin {M : MetricSpace (Fin n)} {k : ℕ} (h : Witness M.dist k) :
    ∃ (m : ℕ) (N : MetricSpace (Fin m)) (i : Fin n → Fin m),
      m ≤ k ∧ IsWeaklyUltrahomogeneousExtension M N i := by
  obtain ⟨Y, fY, N, i, hk, hi, hN⟩ := h
  let e := Fintype.equivFin Y
  refine ⟨Fintype.card Y, MetricSpace.induced e.symm e.symm.injective N,
    fun x => e (i x), hk, ?_, ?_⟩
  · intro x y
    change N.dist (e.symm (e (i x))) (e.symm (e (i y))) = M.dist x y
    rw [e.symm_apply_apply, e.symm_apply_apply, hi]
  · intro A f hf
    obtain ⟨g, hg, he⟩ := hN A f hf
    refine ⟨(e.symm.trans g).trans e, ?_, ?_⟩
    · intro u v
      change N.dist (e.symm (e (g (e.symm u)))) (e.symm (e (g (e.symm v)))) =
        N.dist (e.symm u) (e.symm v)
      rw [e.symm_apply_apply, e.symm_apply_apply, hg]
    · intro x hx
      change e (g (e.symm (e (i x)))) = e (i (f x))
      rw [e.symm_apply_apply, he x hx]

end MetricIsometryBlowup
