module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Global optimality of linear interval classifiers

Dobriban, Hassani, Hong and Robey, *Provable Tradeoffs in Adversarially
Robust Classification* (2023), Theorem 5.1 and Conjecture 5.2.
-/

@[expose] public section

namespace RobeyThreeClassInterval

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

abbrev Point (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-- The labels −1, 0 and +1, with the discrete σ-algebra. -/
inductive Label where
  | neg | zero | pos
  deriving DecidableEq

instance : MeasurableSpace Label := ⊤

variable {p : ℕ}

/-- An observation is vulnerable if a perturbation in the closed Euclidean
ball produces a prediction different from the true label. -/
def errorEvent (ε : ℝ) (f : Point p → Label) (y : Label) : Set (Point p) :=
  {x | ∃ δ : Point p, ‖δ‖ ≤ ε ∧ f (x + δ) ≠ y}

/-- Prior-weighted robust error under the three conditional Gaussian laws.
Measure.real uses outer measure, so the existential event need not be Borel. -/
def robustRisk (μ : Point p) (lamNeg lamPos πNeg πZero πPos ε : ℝ)
    (f : Point p → Label) : ℝ :=
  πNeg * (multivariateGaussian (lamNeg • μ) 1).real (errorEvent ε f .neg) +
  πZero * (multivariateGaussian (0 : Point p) 1).real (errorEvent ε f .zero) +
  πPos * (multivariateGaussian (lamPos • μ) 1).real (errorEvent ε f .pos)

/-- Both endpoints of the interval belong to the zero class. Infinite
thresholds allow empty decision regions when some priors vanish. -/
def intervalClassifier (μ : Point p) (cNeg cPos : EReal) (x : Point p) : Label :=
  let t : EReal := ⟪μ, x⟫
  if cPos < t then .pos else if t < cNeg then .neg else .zero

theorem measurable_intervalClassifier (μ : Point p) (cNeg cPos : EReal) :
    Measurable (intervalClassifier μ cNeg cPos) := by
  have ht : Measurable (fun x : Point p => (⟪μ, x⟫ : EReal)) :=
    (continuous_const.inner continuous_id).measurable.coe_real_ereal
  exact Measurable.ite (measurableSet_lt measurable_const ht) measurable_const
    (Measurable.ite (measurableSet_lt ht measurable_const) measurable_const measurable_const)

/-- Robust two-class cut for ordered means a < b with weights u and v.
The infinite cuts implement the limiting constant rules for zero weights. -/
def binaryThreshold (a b u v ε : ℝ) : EReal :=
  if u = 0 then ⊥ else if v = 0 then ⊤ else
    ((a + b) / 2 + Real.log (u / v) / (b - a - 2 * ε) : ℝ)

/-- The two candidates of Theorem 5.1. Compare their risks directly to
implement the switch in (21), choosing the common cut (19) on a tie.
The pair in (20) competes only when its cuts are ordered. -/
def optimalThresholds (μ : Point p) (lamNeg lamPos πNeg πZero πPos ε : ℝ) : EReal × EReal :=
  let c := binaryThreshold lamNeg lamPos πNeg πPos ε
  let lo := binaryThreshold lamNeg 0 πNeg πZero ε
  let hi := binaryThreshold 0 lamPos πZero πPos ε
  let risk := robustRisk μ lamNeg lamPos πNeg πZero πPos ε
  if lo ≤ hi ∧ risk (intervalClassifier μ lo hi) < risk (intervalClassifier μ c c)
    then (lo, hi) else (c, c)

theorem optimalThresholds_ordered (μ : Point p) (lamNeg lamPos πNeg πZero πPos ε : ℝ) :
    let c := optimalThresholds μ lamNeg lamPos πNeg πZero πPos ε
    c.1 ≤ c.2 := by
  unfold optimalThresholds
  dsimp only
  split
  · exact ‹_ ∧ _›.1
  · exact le_rfl

/-- Conjecture 5.2. For every admissible model, the optimal interval rule
has robust risk at most that of every measurable three-class classifier. -/
def TargetConjecture : Prop :=
  ∀ (p : ℕ) (μ : Point p) (lamNeg lamPos πNeg πZero πPos ε : ℝ),
    ‖μ‖ = 1 → lamNeg < 0 → 0 < lamPos →
    0 ≤ πNeg → 0 ≤ πZero → 0 ≤ πPos → πNeg + πZero + πPos = 1 →
    0 < ε → ε < min |lamPos| |lamNeg| / 2 →
    let c := optimalThresholds μ lamNeg lamPos πNeg πZero πPos ε
    let risk := robustRisk μ lamNeg lamPos πNeg πZero πPos ε
    ∀ f : Point p → Label, Measurable f → risk (intervalClassifier μ c.1 c.2) ≤ risk f

end

end RobeyThreeClassInterval
