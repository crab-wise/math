module

public import Problems.CesistaStiefelAltProj.Statement

@[expose] public section

namespace CesistaStiefelAltProj

private theorem sum_slack {n : ℕ} (l : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hs : (∑ i, l i * (1 - l i)) ≤ r ^ 3) :
    (∑ i, l i * (1 - l i)) ≤ (1 + n : ℝ) * r ∧
    (∑ i, l i * (1 - l i)) ≤ (1 + n : ℝ) * r ^ 2 := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  rcases le_total r 1 with h | h
  · have h2 : r ^ 2 ≤ r := by nlinarith
    have h3 : r ^ 3 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h2 hr]
    constructor
    · nlinarith [mul_nonneg hn hr]
    · nlinarith [mul_nonneg hn (sq_nonneg r)]
  · have hu : (∑ i, l i * (1 - l i)) ≤ (n : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (l i - 1/2)]
        _ = _ := by simp
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h hn]
    · have h2 : 1 ≤ r ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hn]

private theorem deviation_bound {n : ℕ} (δ : ℝ) (hd : 0 < δ)
    (l : Fin n → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hl : ∀ i, δ ≤ l i) (hu : ∀ i, l i ≤ 2)
    (hc : ∀ i, (l i - 1)^3 ≤ 4 * r^3)
    (hs : (∑ i, l i * (1-l i)) ≤ (1 + n : ℝ) * r) (i : Fin n) :
    (1 - l i)^2 ≤ ((2 + (1 + 5 * n) / δ) * r)^2 := by
  have hplus (j : Fin n) : l j - 1 ≤ 2 * r := by
    rcases le_total (l j - 1) 0 with h | h
    · linarith
    apply (pow_le_pow_iff_left₀ h (by positivity : 0 ≤ 2 * r) (by decide : 3 ≠ 0)).mp
    nlinarith [hc j, pow_nonneg hr 3]
  have hf (j : Fin n) : 0 ≤ l j * (1 - l j) + 4 * r := by
    nlinarith [mul_le_mul_of_nonneg_left (hplus j) (hd.le.trans (hl j)),
      mul_le_mul_of_nonneg_right (hu j) hr]
  have hsum := Finset.single_le_sum (f := fun j ↦ l j * (1 - l j) + 4 * r)
    (fun j _ ↦ hf j) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hbound : 0 ≤ (1 + 5 * (n : ℝ)) / δ * r := by positivity
  apply sq_le_sq'
  · linarith [hplus i]
  · have hm : 1 - l i ≤ (1 + 5 * (n : ℝ)) / δ * r := by
      rcases le_total (1 - l i) 0 with h | h
      · exact h.trans hbound
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_right (hl i) h]
    linarith

theorem scalar_estimate {n : ℕ} (δ : ℝ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : Fin n → ℝ) (E d : ℝ), 0 ≤ E → 0 ≤ d →
      (∀ i, δ ≤ l i) → (∀ i, l i ≤ 2) → (∀ i, (l i - 1)^3 ≤ 4*d^2) →
      (∑ i, l i * (1-l i)) ≤ d^2 →
      E = (∑ i, (1-l i)^2) + 2*(∑ i, l i * (1-l i)) →
      (Real.sqrt (Real.sqrt E))^3 ≤ C*d := by
  let b := 2 + (1 + 5 * (n : ℝ)) / δ
  let C := (n : ℝ) * b^2 + 2 * (1 + n)
  have hC : 1 ≤ C := by
    unfold C
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith [mul_nonneg hn (sq_nonneg b)]
  have hCp : 0 < C := by linarith
  refine ⟨C, hCp, ?_⟩
  intro l E d hE hD hl hu hc hs he
  let r := (d^2) ^ ((3 : ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg (sq_nonneg d) _
  have hr3 : r^3 = d^2 := by
    simpa using Real.rpow_inv_natCast_pow (sq_nonneg d) (by decide : 3 ≠ 0)
  rw [← hr3] at hs
  simp only [← hr3] at hc
  obtain ⟨hs₁, hs₂⟩ := sum_slack l r hr hs
  have hsq : (∑ i, (1 - l i)^2) ≤ (n : ℝ) * (b * r)^2 := by
    calc
      _ ≤ ∑ _i : Fin n, (b * r)^2 :=
        Finset.sum_le_sum fun i _ ↦ deviation_bound δ hd l r hr hl hu hc hs₁ i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb : E ≤ C * r^2 := by
    rw [he]
    unfold C
    nlinarith only [hsq, hs₂]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  calc
    _ = E^3 := by
      rw [← pow_mul, show 3 * 4 = 2 * 2 * 3 by decide, pow_mul, pow_mul,
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hE]
    _ ≤ (C * r^2)^3 := pow_le_pow_left₀ hE hb 3
    _ = C^3 * d^4 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm 2 3, pow_mul, hr3, ← pow_mul]
    _ ≤ (C * d)^4 := by
      rw [mul_pow C d]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by decide)) (by positivity)

end CesistaStiefelAltProj
