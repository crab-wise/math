module

public import Problems.BuchananDepth2NTKCurves.Statement
public import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section

namespace BuchananDepth2NTKCurves

open scoped NNReal RealInnerProductSpace

/-- The real part of (x₀ + i x₁)² (x₂ - i x₃). -/
def cubic (x : Ambient 4) : ℝ := (x 0 ^ 2 - x 1 ^ 2) * x 2 + 2 * x 0 * x 1 * x 3

private abbrev Triple := Fin 4 × Fin 4 × Fin 4

private def monom (i : Triple) (x : Sphere 4) : ℝ :=
  x.val i.1 * x.val i.2.1 * x.val i.2.2

private def poly (x : Sphere 4) : ℝ :=
  cubic x.val

/-- Ordered triples index the features of the cubic kernel. -/
private theorem cube_expansion (x y : Sphere 4) :
    ⟪x.val, y.val⟫ ^ 3 = ∑ i : Triple, monom i x * monom i y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
    Fintype.sum_prod_type, monom]
  rw [pow_succ, sq, mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Bound the square of the linear combination using the sum of the
absolute coefficients, which is four. -/
private theorem monom_bound (v : Triple → ℝ) :
    (v (0, 0, 2) - v (1, 1, 2) + 2 * v (0, 1, 3)) ^ 2 ≤ 16 * ∑ i, v i ^ 2 := by
  have h (i : Triple) : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [h (0, 0, 2), h (1, 1, 2), h (0, 1, 3),
    sq_nonneg (v (0, 0, 2) + v (1, 1, 2)),
    sq_nonneg (v (0, 0, 2) - v (0, 1, 3)),
    sq_nonneg (v (1, 1, 2) + v (0, 1, 3))]

private theorem rank_one_sum (c : Sphere 4 →₀ ℝ) (g : Sphere 4 → ℝ) :
    (∑ x ∈ c.support, ∑ y ∈ c.support, c x * (g x * g y) * c y) =
    (∑ x ∈ c.support, c x * g x) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Each coordinate in the quadratic form contributes a square. -/
private theorem cubic_psd :
    (Matrix.of fun x y : Sphere 4 => 16 * ⟪x.val, y.val⟫ ^ 3 - poly x * poly y).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext fun x y => ?_, fun c => ?_⟩
  · simp only [Matrix.of_apply, star_trivial, real_inner_comm x.val y.val, mul_comm (poly y)]
  let v : Triple → ℝ := fun i => ∑ x ∈ c.support, c x * monom i x
  have hp : (∑ x ∈ c.support, c x * poly x) =
      v (0, 0, 2) - v (1, 1, 2) + 2 * v (0, 1, 3) := by
    simp only [v, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold poly cubic monom
    ring
  have ht : (∑ x ∈ c.support, ∑ y ∈ c.support, c x * ⟪x.val, y.val⟫ ^ 3 * c y) =
      ∑ i, v i ^ 2 := by
    simp only [cube_expansion, Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => rank_one_sum c (monom i)
  have hfact (x y : Sphere 4) :
      c x * (16 * ⟪x.val, y.val⟫ ^ 3 - poly x * poly y) * c y =
      16 * (c x * ⟪x.val, y.val⟫ ^ 3 * c y) - c x * (poly x * poly y) * c y := by ring
  simp only [Finsupp.sum, Matrix.of_apply, star_trivial, hfact, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ht, rank_one_sum c poly, hp]
  exact sub_nonneg.mpr (monom_bound v)

/-- The sum of the absolute coefficients is four. The factor 2π accounts
for the lower bound on the cubic coefficient in the kernel. -/
theorem cubic_ball
    (h : (Matrix.of fun x y : Sphere 4 =>
      theta 3 x y - (1 / (4 * Real.pi ^ 2)) * ⟪x.val, y.val⟫ ^ 3).PosSemidef)
    (u : ℝ) (hu : 0 < u) :
    ∃ r : ℝ≥0, (r : ℝ) ≤ 8 * Real.pi / u ∧ inRKHSBall 3
      (fun x : Sphere 4 => cubic x.val / u) r := by
  refine ⟨⟨8 * Real.pi / u, by positivity⟩, le_rfl, ?_⟩
  have hs := (h.smul (sq_nonneg (8 * Real.pi / u))).add
    (cubic_psd.smul (sq_nonneg (1 / u)))
  unfold inRKHSBall
  convert hs using 1
  ext x y
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change (8 * Real.pi / u) ^ 2 * theta 3 x y - poly x / u * (poly y / u) = _
  field_simp [Real.pi_ne_zero, hu.ne']
  ring

end BuchananDepth2NTKCurves

end
