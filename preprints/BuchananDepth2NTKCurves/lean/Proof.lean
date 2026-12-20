module

public import Problems.BuchananDepth2NTKCurves.Statement
public import Problems.BuchananDepth2NTKCurves.Geometry

/-!
# A separating family on the three-sphere

The two arcs are negatives of each other. The four equally spaced sample phases
give a zero sum on each arc, so the linear odd part of the shallow kernel cannot
satisfy the margins. The cubic has opposite constant values on the arcs. At
depth three the kernel dominates a positive multiple of the cubic dot product
kernel, giving a separator of finite norm on the entire sphere.
-/

@[expose] public noncomputable section
namespace BuchananDepth2NTKCurves
open Real Filter
open scoped ENNReal Topology

/-- The four-dimensional family at amplitudes 1/(n+3) achieves the gap
with constant depth three and a linear polynomial in the inverse distance. -/
theorem solved_positive : BuchananDepth2NTKCurves.TargetConjecture := by
  let b := fun n : ℕ => 1 / ((n : ℝ) + 3)
  have hp (n : ℕ) : 0 < b n := by unfold b; positivity
  have hb (n : ℕ) : b n ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose P hlen hk hk' hd htop hcost using fun n =>
    family_member (b n) (hb n) (hp n)
  refine ⟨P, fun _ => 3, ⟨16*π+10, fun n => ⟨by linarith [hlen n], by linarith [hk' n, pi_pos]⟩⟩,
    ?_, ⟨3+16*π^2, 1, by positivity, ?_⟩, ?_⟩
  · have ht : Tendsto b atTop (𝓝 0) := by
      refine ((tendsto_atTop_add_const_right atTop (3:ℝ)
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop).congr' ?_
      exact Eventually.of_forall fun n => (one_div ((n:ℝ) + 3)).symm
    have hc := continuous_arccos.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := (2:ℝ))).mul (ht.pow 2)))
    simpa [hd, Function.comp_def] using hc
  · intro n
    have hpos := (P n).Δ_pos
    have hsize : 1 ≤ (P n).depthScale := by
      unfold CurvePair.depthScale
      linarith [inv_pos.mpr hpos, hk n]
    have hs : (P n).Δ⁻¹ ≤ (P n).size := by
      unfold CurvePair.size CurvePair.depthScale CurvePair.length
      linarith [hk n, (P n).plus.length_pos, (P n).minus.length_pos]
    refine ⟨by norm_num, ?_, deep_pos _, (hcost n).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [pow_one]
      norm_num
      nlinarith [mul_nonneg (sq_nonneg π) (show 0 ≤ (P n).depthScale by linarith)]
    · rw [pow_one]
      have hl : (P n).Δ ≤ π*b n := by rw [hd]; exact delta_bound _ (hb n) (hp n)
      calc
        16*π / b n ≤ 16*π^2 * (P n).Δ⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (hp n) hpos]
          nlinarith [mul_le_mul_of_nonneg_left hl pi_pos.le]
        _ ≤ (3+16*π^2) * (P n).size :=
          mul_le_mul (by linarith) hs (inv_pos.mpr hpos).le (by positivity)
  · intro C k _
    exact Eventually.of_forall fun n => by
      rw [htop]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hcost n).trans_lt ENNReal.ofReal_lt_top)

/-- Already one member of the family contradicts every finite polynomial
comparison at the constant depth budget three. -/
theorem not_depthTwoSuffices : ¬ DepthTwoSuffices := by
  intro h
  obtain ⟨C, k, _, hck⟩ := h 3 0 (by norm_num)
  obtain ⟨P, _, _, _, _, htop, hcost⟩ := family_member (1/3) le_rfl (by norm_num)
  have hle := hck P 3 (by norm_num) (by norm_num)
  rw [htop] at hle
  exact (not_lt_of_ge hle) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hcost.trans_lt ENNReal.ofReal_lt_top))

end BuchananDepth2NTKCurves
end
