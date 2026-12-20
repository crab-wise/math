module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Robust classification of three balanced Gaussian classes

Conjecture D.1 of Dobriban, Hassani, Hong and Robey, *Provable Tradeoffs
in Adversarially Robust Classification* (2023).
-/

@[expose] public section

namespace RobeyTriangleRobustOpt

open MeasureTheory ProbabilityTheory

noncomputable section

abbrev Point (p : ℕ) := EuclideanSpace ℝ (Fin p)

variable {p : ℕ}

/-- Vertex at angle `2πk/3` in the first two coordinates, with all other coordinates zero. -/
def classMean (hp : 2 ≤ p) (μ : ℝ) (k : Fin 3) : Point p :=
  let θ := 2 * Real.pi * (k.val : ℝ) / 3
  μ • (EuclideanSpace.single (Fin.castLE hp 0) (Real.cos θ) +
       EuclideanSpace.single (Fin.castLE hp 1) (Real.sin θ))

/-- The conditional law of the observation given label `k`, with identity covariance. -/
def classLaw (hp : 2 ≤ p) (μ : ℝ) (k : Fin 3) : Measure (Point p) :=
  multivariateGaussian (classMean hp μ k) 1

/-- The Voronoi classifier chooses the smallest label in a tie. -/
def nearestMean (hp : 2 ≤ p) (μ : ℝ) (x : Point p) : Fin 3 :=
  let d := fun k => dist x (classMean hp μ k)
  if d 0 ≤ d 1 ∧ d 0 ≤ d 2 then 0 else if d 1 ≤ d 2 then 1 else 2

theorem measurable_nearestMean (hp : 2 ≤ p) (μ : ℝ) : Measurable (nearestMean hp μ) := by
  have hd (k : Fin 3) : Measurable (fun x => dist x (classMean hp μ k)) :=
    (continuous_id.dist continuous_const).measurable
  exact Measurable.ite ((measurableSet_le (hd 0) (hd 1)).inter (measurableSet_le (hd 0) (hd 2)))
    measurable_const (Measurable.ite (measurableSet_le (hd 1) (hd 2)) measurable_const
      measurable_const)

/-- Observations for which some perturbation in the closed Euclidean ball causes an error. -/
def errorEvent (ε : ℝ) (f : Point p → Fin 3) (k : Fin 3) : Set (Point p) :=
  {x | ∃ δ : Point p, ‖δ‖ ≤ ε ∧ f (x + δ) ≠ k}

/-- Robust error probability averaged over the three equally likely labels. -/
def robustRisk (hp : 2 ≤ p) (μ ε : ℝ) (f : Point p → Fin 3) : ℝ :=
  (1 / 3 : ℝ) * ∑ k : Fin 3, (classLaw hp μ k).real (errorEvent ε f k)

/-- Conjecture D.1. The nearest-mean rule minimizes robust risk for every positive
radius and every positive Euclidean perturbation budget in every dimension at least two. -/
def TargetConjecture : Prop :=
  ∀ (p : ℕ) (hp : 2 ≤ p) (μ ε : ℝ), 0 < μ → 0 < ε →
    ∀ f : Point p → Fin 3, Measurable f →
      robustRisk hp μ ε (nearestMean hp μ) ≤ robustRisk hp μ ε f

end

end RobeyTriangleRobustOpt
