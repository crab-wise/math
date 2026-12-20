import Problems.CesistaStiefelAltProj.Descent

namespace CesistaStiefelAltProj

open Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

theorem length_step {x y d δ C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hδ : 0 < δ) (hC : 0 < C)
    (h : δ * d^2 ≤ x^4 - y^4) (hc : x^3 ≤ C*d) :
    d ≤ (4*C/δ) * (x-y) := by
  have hxy : y ≤ x := (pow_le_pow_iff_left₀ hy hx (by decide : (4:ℕ) ≠ 0)).mp
    (sub_nonneg.mp ((by positivity : 0 ≤ δ*d^2).trans h))
  have hp := sub_nonneg.mpr hxy
  rcases hd.eq_or_lt with he | he
  · rw [← he]
    positivity
  have hp' : 0 ≤ (x-y)^2 * (3*x^2 + 2*x*y + y^2) := by positivity
  have hi : δ*d^2 ≤ 4*(C*d)*(x-y) := by
    calc
      _ ≤ x^4 - y^4 := h
      _ ≤ 4*x^3*(x-y) := by linarith only [hp']
      _ ≤ _ := by gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  apply le_of_mul_le_mul_right _ he
  linarith only [hi]

theorem finite_length {X : Type*} [MetricSpace X] [CompleteSpace X]
    (a : ℕ → X) (x : ℕ → ℝ) (δ C : ℝ)
    (hδ : 0 < δ) (hC : 0 < C) (hx : ∀ k, 0 ≤ x k)
    (hs : ∀ k, δ * dist (a k) (a (k+1)) ^ 2 ≤ x k ^ 4 - x (k+1) ^ 4 ∧
      x k ^ 3 ≤ C * dist (a k) (a (k+1))) :
    ∃ L, Tendsto a atTop (𝓝 L) ∧ Tendsto (fun k => x k ^ 3) atTop (𝓝 0) := by
  have hsumm : Summable (fun k => dist (a k) (a (k+1))) := by
    refine summable_of_sum_range_le (fun _ => dist_nonneg) (c := 4*C/δ * x 0) fun N => ?_
    calc
      _ ≤ ∑ k ∈ Finset.range N, 4*C/δ * (x k - x (k+1)) :=
        Finset.sum_le_sum fun k _ => length_step (hx k) (hx _) dist_nonneg hδ hC
          (hs k).1 (hs k).2
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (hx _)) (by positivity)
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsumm)
  refine ⟨L, hL, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun k => C * dist (a k) (a (k+1))) ?_ (fun k => pow_nonneg (hx k) _) (fun k => (hs k).2)⟩
  simpa using hsumm.tendsto_atTop_zero.const_mul C

variable {m n : ℕ}

theorem sq_frob (A : Mat m n) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [trace_mul_comm, ← conjTranspose_eq_transpose_of_trivial]
  exact frobenius_norm_sq_eq_trace A

theorem energy_nonneg (W A : Mat m n) : 0 ≤ energy W A := by
  rw [energy, ← sq_frob]
  exact sq_nonneg _

noncomputable def fourth (W A : Mat m n) := Real.sqrt (Real.sqrt (energy W A))

theorem fourth_pow (W A : Mat m n) : fourth W A ^ 4 = energy W A := by
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, fourth, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (energy_nonneg W A)]

theorem convergence_of_estimates (W : Mat m n) (a : ℕ → Mat m n) (δ C : ℝ)
    (hw : W ∈ stiefel m n) (ha : ∀ k, a k ∈ stiefel m n)
    (hδ : 0 < δ) (hC : 0 < C)
    (hs : ∀ k, δ * ‖a (k+1) - a k‖ ^ 2 ≤ energy W (a k) - energy W (a (k+1)) ∧
      fourth W (a k) ^ 3 ≤ C * ‖a (k+1) - a k‖) :
    ∃ L ∈ stiefel m n ∩ tangentSpace W, Tendsto a atTop (𝓝 L) := by
  obtain ⟨L,hL,h0⟩ := finite_length a (fun k => fourth W (a k)) δ C hδ hC
    (fun _ => Real.sqrt_nonneg _) (fun k => by
      rw [fourth_pow, fourth_pow, dist_comm, dist_eq_norm]
      exact hs k)
  have hf : Continuous (fun A : Mat m n => fourth W A ^ 3) := by
    simp only [fourth, energy, ← sq_frob, tangentProj]
    fun_prop
  have hz : fourth W L ^ 3 = 0 := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hL) h0
  have he := fourth_pow W L
  rw [eq_zero_of_pow_eq_zero hz, zero_pow (by decide : (4:ℕ) ≠ 0), energy, ← sq_frob] at he
  have ht := tangentProj_mem_tangentSpace W L hw
  rw [← sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero he.symm))] at ht
  refine ⟨L, ⟨?_,ht⟩,hL⟩
  have hc : Continuous (fun A : Mat m n => Aᵀ * A) :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp hL)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k => Eq.symm (ha k)))

end CesistaStiefelAltProj
