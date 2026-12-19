import AllThoseEPPA.IntegerMetricEPPA
import Problems.MetricIsometryBlowup.Lemmas.Quotient
import Mathlib.Data.Fintype.Order

namespace MetricIsometryBlowup

open AllThoseEPPA.IntegerMetric

/-- Convert the finite bounded natural metric theorem to the real-distance
form used when taking quotients of pseudometrics. -/
theorem integer_eppa : IntEPPA := by
  classical
  intro X hX M hi
  choose d hd using hi
  obtain ⟨D, hD⟩ := Finite.exists_le (fun p : X × X => d p.1 p.2)
  let A : BoundedNatMetric D X := {
    dist := d
    dist_self := by
      intro x
      have h := M.dist_self x
      rw [hd] at h
      exact_mod_cast h
    eq_of_dist_eq_zero := by
      intro x y h
      apply M.eq_of_dist_eq_zero
      rw [hd, h, Nat.cast_zero]
    dist_symm := by
      intro x y
      have h := M.dist_comm x y
      rw [hd, hd] at h
      exact_mod_cast h
    dist_triangle := by
      intro x y z
      have h := M.dist_triangle x y z
      rw [hd, hd, hd] at h
      exact_mod_cast h
    dist_le := fun x y => hD (x, y) }
  obtain ⟨Y, fY, B, i, hiB, hext⟩ := AllThoseEPPA.IntegerMetric.eppa D A
  refine ⟨Y, Fintype.ofFinite Y, B.toNatMetric.toRealMetricSpace, i, ?_, ?_⟩
  · intro x y
    change (B.dist (i x) (i y) : ℝ) = M.dist x y
    rw [hiB, hd]
  · intro U V p hp
    have hp' (x y : U) : A.dist x.val y.val = A.dist (p x).val (p y).val := by
      have h := hp x y
      rw [hd, hd] at h
      exact Nat.cast_injective (R := ℝ) h
    obtain ⟨g, hg, he⟩ := hext U V p hp'
    exact ⟨g, fun u v => congrArg (fun k : ℕ => (k : ℝ)) (hg u v), he⟩

end MetricIsometryBlowup
