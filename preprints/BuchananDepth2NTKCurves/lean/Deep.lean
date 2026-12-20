module

public import Problems.BuchananDepth2NTKCurves.Statement
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public noncomputable section
namespace BuchananDepth2NTKCurves
open Set Real
open scoped RealInnerProductSpace

namespace Deep
variable {ι : Type} {K : ι → ι → ℝ}

theorem constPSD {a : ℝ} (ha : 0 ≤ a) :
    (Matrix.of fun _ _ : ι => a).PosSemidef := by
  convert (Matrix.posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ))).smul ha using 1
  ext
  simp [Matrix.vecMulVec]

theorem coeff (n : ℕ) : 0 ≤ Ring.choose ((1/2 : ℝ) + n - 1) n := by
  rw [← Ring.multichoose_eq]
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < (n.factorial : ℝ) by positivity)
  rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C]
    apply mul_nonneg ih
    simp
    positivity

/-- Removing the constant term from the binomial series leaves a sum of
nonnegative multiples of entrywise even powers. -/
theorem sqrtInv (hk : (Matrix.of K).PosSemidef) (hb : ∀ i j, |K i j| < 1) :
    (Matrix.of fun i j => 1 / √(1 - K i j ^ 2) - 1).PosSemidef := by
  let c := fun n : ℕ => Ring.choose ((1/2 : ℝ) + n - 1) n
  refine _root_.PosSemidef.of_hasSum (L := .unconditional ℕ) (f := fun n : ℕ =>
    c (n+1) • Matrix.of (fun i j => (K i j ^ 2) ^ (n+1))) ?_ ?_
  · rw [Matrix.hasSum_iff]
    intro i j
    have he : K i j ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
      have h : |K i j ^ 2| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) (hb i j) (by decide)
      have hu (z : ℝ) (hz : |z| < 1) : z ∈ Metric.eball (0 : ℝ) 1 := by
        simpa [eNorm_eq_nnNorm] using! hz
      exact hu _ h
    have h := (hasSum_nat_add_iff' 1).mpr
      ((Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2)).hasSum he)
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, c, mul_comm, Real.sqrt_eq_rpow] using h
  · intro n
    apply Matrix.PosSemidef.smul _ (coeff _)
    have hm : (Matrix.of fun i j => K i j ^ 2).PosSemidef := by
      simp only [sq]
      exact hk.hadamard hk
    induction n with
    | zero => simpa
    | succ n ih =>
      simp only [pow_succ _ (n+1)]
      exact ih.hadamard hm

/-- A continuous primitive with nonnegative value at zero preserves positivity
if its derivative does so in the open interval. Test each finite quadratic form
on the path r ↦ f(rK). The Schur product theorem gives a nonnegative derivative
for 0 < r < 1, and continuity includes both endpoints. -/
theorem prim (f g : ℝ → ℝ) (hc : Continuous f) (hz : 0 ≤ f 0)
    (hd : ∀ t, |t| < 1 → HasDerivAt f (g t) t)
    (hp : ∀ A : ι → ι → ℝ, (Matrix.of A).PosSemidef → (∀ i j, |A i j| < 1) →
      (Matrix.of fun i j => g (A i j)).PosSemidef)
    (hk : (Matrix.of K).PosSemidef) (hb : ∀ i j, |K i j| ≤ 1) :
    (Matrix.of fun i j => f (K i j)).PosSemidef := by
  constructor
  · ext i j
    have he : K j i = K i j := by simpa using hk.isHermitian.apply i j
    simp [he]
  intro x
  let Q := fun (A : ι → ι → ℝ) =>
    ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * A i j * x j
  let F := fun r : ℝ => Q (fun i j => f (r * K i j))
  let G := fun r : ℝ => Q (fun i j => g (r * K i j) * K i j)
  have haux (r : ℝ) (hr : r ∈ interior (Icc (0 : ℝ) 1)) :
      HasDerivAt F (G r) r ∧ 0 ≤ G r := by
    rw [interior_Icc] at hr
    have h (i j) : |r * K i j| < 1 := by
      rw [abs_mul, abs_of_pos hr.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le (hb i j)) hr.2
    constructor
    · unfold F G Q
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have he : HasDerivAt (fun s => s * K i j) (K i j) r := by
        simpa using (hasDerivAt_id' r).mul_const (K i j)
      exact (((hd _ (h i j)).comp r he).const_mul _).mul_const _
    · exact ((hp _ (hk.smul hr.1.le) h).hadamard hk).2 x
  have hm : MonotoneOn F (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold F Q; fun_prop)
      (fun r hr => (haux r hr).1.differentiableAt.differentiableWithinAt)
      (fun r hr => (haux r hr).1.deriv.symm ▸ (haux r hr).2)
  have hzero : 0 ≤ F 0 := by
    simp only [F, zero_mul]
    exact (constPSD hz).2 x
  have h1 : 0 ≤ F 1 := hzero.trans (hm (by simp) (by simp) zero_le_one)
  simpa only [F, Q, one_mul, Finsupp.sum, Matrix.of_apply] using h1

theorem asinResidual (hk : (Matrix.of K).PosSemidef) (hb : ∀ i j, |K i j| ≤ 1) :
    (Matrix.of fun i j => arcsin (K i j) - K i j).PosSemidef := by
  refine prim (fun t => arcsin t - t) (fun t => 1 / √(1 - t^2) - 1)
    (continuous_arcsin.sub continuous_id) (by simp) ?_ (fun _ => sqrtInv) hk hb
  intro t ht
  have h := abs_lt.mp ht
  exact (hasDerivAt_arcsin h.1.ne' h.2.ne).sub (hasDerivAt_id' t)

theorem qDeriv (t : ℝ) (ht : |t| < 1) : HasDerivAt reluCov (reluDerivCov t) t := by
  have h := abs_lt.mp ht
  have hs : 0 < 1 - t^2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hder := ((HasDerivAt.sqrt ((hasDerivAt_pow 2 t).const_sub 1) hs.ne').add
    (((hasDerivAt_arccos h.1.ne' h.2.ne).const_sub π).mul (hasDerivAt_id' t))).div_const π
  convert hder using 1
  · rfl
  unfold reluDerivCov
  have hn := Real.sqrt_pos.mpr hs
  field_simp
  ring

theorem qBound {t : ℝ} (ht : |t| ≤ 1) : |reluCov t| ≤ 1 := by
  have hder (x) (hx : x ∈ interior (Icc (-1 : ℝ) 1)) :
      HasDerivAt reluCov (reluDerivCov x) x := by
    rw [interior_Icc] at hx
    exact qDeriv x (abs_lt.mpr hx)
  have hm : MonotoneOn reluCov (Icc (-1) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold reluCov; fun_prop)
      (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hder x hx).deriv]
    exact div_nonneg (sub_nonneg.mpr (arccos_le_pi _)) pi_pos.le
  obtain ⟨h1,h2⟩ := abs_le.mp ht
  have h := hm (by norm_num) ⟨h1,h2⟩ h1
  have h' := hm ⟨h1,h2⟩ (by norm_num) h2
  have h3 : reluCov (-1) = 0 := by norm_num [reluCov]
  have h4 : reluCov 1 = 1 := by simp [reluCov, pi_ne_zero]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem D_eq (t : ℝ) : reluDerivCov t = 1/2 + (1/π) * arcsin t := by
  rw [reluDerivCov, arccos_eq_pi_div_two_sub_arcsin]
  have := pi_ne_zero
  field_simp
  ring

theorem DResidual (hk : (Matrix.of K).PosSemidef) (hb : ∀ i j, |K i j| ≤ 1) :
    (Matrix.of fun i j => reluDerivCov (K i j) - (1/π) * K i j).PosSemidef := by
  convert (constPSD (show (0 : ℝ) ≤ 1/2 by norm_num)).add
    ((asinResidual hk hb).smul (show (0 : ℝ) ≤ 1/π by positivity)) using 1
  ext
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D_eq]
  ring

theorem qResidual (hk : (Matrix.of K).PosSemidef) (hb : ∀ i j, |K i j| ≤ 1) :
    (Matrix.of fun i j => reluCov (K i j) - (1/2) * K i j).PosSemidef := by
  refine prim (fun t => reluCov t - (1/2) * t) (fun t => (1/π) * arcsin t)
    (by unfold reluCov; fun_prop) (by simp [reluCov]; positivity) ?_ ?_ hk hb
  · intro t h
    convert (qDeriv t h).sub ((hasDerivAt_id' t).const_mul (1/2)) using 1
    rw [D_eq]
    ring
  · intro A hA hbA
    have hm := (asinResidual hA (fun i j => (hbA i j).le)).add hA
    convert hm.smul (show (0 : ℝ) ≤ 1/π by positivity) using 1
    ext
    simp

theorem qPSD (hk : (Matrix.of K).PosSemidef) (hb : ∀ i j, |K i j| ≤ 1) :
    (Matrix.of fun i j => reluCov (K i j)).PosSemidef := by
  convert (qResidual hk hb).add (hk.smul (show (0 : ℝ) ≤ 1/2 by norm_num)) using 1
  ext
  simp

/-- Write q for the covariance and D for the derivative covariance.
In the tangent term, split off K²/π from q(K)+K D(K), and K/(4π)
from D(q(K)). Their product supplies the desired cubic. All products
and powers in this decomposition are entrywise. -/
theorem cubic (hk : (Matrix.of K).PosSemidef) (hb : ∀ i j, |K i j| ≤ 1) :
    (Matrix.of fun i j => (kernelRec (K i j) 2).2 -
      (1 / (4 * π ^ 2)) * K i j ^ 3).PosSemidef := by
  have hq := qPSD hk hb
  have hqb := fun i j => qBound (hb i j)
  have hqq := qPSD hq hqb
  have hπ : (0 : ℝ) ≤ 1 / π := by positivity
  have hDq := (DResidual hq hqb).add (hq.smul hπ)
  have h1 := hq.add (hk.hadamard (DResidual hk hb))
  have h2 := ((DResidual hq hqb).add ((qResidual hk hb).smul hπ)).add
    (hk.smul (show (0 : ℝ) ≤ 1 / (4 * π) by positivity))
  have h3 := (hk.hadamard hk).smul hπ
  convert (hqq.add (h1.hadamard hDq)).add (h3.hadamard h2) using 1
  ext
  simp only [kernelRec, Matrix.of_apply, Matrix.add_apply, Matrix.hadamard_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

end Deep

/-- Uniform domination of a cubic kernel on every unit sphere. -/
theorem theta_three_sub_cubic {d : ℕ} :
    (Matrix.of fun x y : Sphere d => theta 3 x y -
      (1 / (4 * Real.pi ^ 2)) * ⟪x.val, y.val⟫ ^ 3).PosSemidef := by
  apply Deep.cubic (K := fun x y : Sphere d => ⟪x.val, y.val⟫)
  · exact Matrix.posSemidef_gram ℝ (fun x : Sphere d => x.val)
  intro x y
  have hn (z : Sphere d) : ‖z.val‖ = 1 := by simp
  simpa [hn] using abs_real_inner_le_norm x.val y.val

end BuchananDepth2NTKCurves
end
