module

public import Problems.CesistaStiefelAltProj.Statement

@[expose] public section
namespace CesistaStiefelAltProj
noncomputable section
open scoped Matrix MatrixOrder
open Matrix

theorem spectral_sums {n : ℕ} (H : Mat n n) (hh : H.PosDef) :
    let l := hh.isHermitian.eigenvalues
    (n : ℝ) - (H ^ 2).trace = (∑ i, (1 - l i) ^ 2) + 2 * (H.trace - (H ^ 2).trace) ∧
    H.trace - (H ^ 2).trace = ∑ i, l i * (1 - l i) := by
  let l := hh.isHermitian.eigenvalues
  have ht : H.trace = ∑ i, l i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hh.isHermitian.trace_eq_sum_eigenvalues
  have hs : (H ^ 2).trace = ∑ i, (l i) ^ 2 := by
    conv_lhs =>
      rw [hh.isHermitian.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
        trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, diagonal_pow, trace_diagonal]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, l, Pi.pow_apply]
  have hsum : (∑ i, (1 - l i) ^ 2) =
      (n : ℝ) - 2 * (∑ i, l i) + (∑ i, l i ^ 2) := by
    simp_rw [sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp
  dsimp only
  rw [ht, hs]
  constructor
  · linarith
  · rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

end
end CesistaStiefelAltProj
