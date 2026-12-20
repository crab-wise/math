module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Matrix.Order

/-!
# Manifold Muon on the Stiefel manifold

Jeremy Bernstein, [Modular Manifolds](https://thinkingmachines.ai/blog/modular-manifolds/)
(September 2025). The dual ascent step minimizes the convex nuclear norm objective.
We use the Frobenius inner product on the space of symmetric multipliers.
-/

@[expose] public section

namespace BernsteinStiefelDualRate

noncomputable section

open scoped Matrix MatrixOrder ContDiff RealInnerProductSpace

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- Both off-diagonal entries occur in the Euclidean inner product, as in `tr(XᵀY)`. -/
def symmetricSpace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n)) where
  carrier := {x | ∀ i j, x (i, j) = x (j, i)}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i j => congrArg₂ (· + ·) (hx i j) (hy i j)
  smul_mem' := fun r _ hx i j => congrArg (r • ·) (hx i j)

abbrev SymMat (n : ℕ) := ↥(symmetricSpace n)

variable {m n : ℕ}

def entries (X : SymMat n) : Mat n n := Matrix.of fun i j => X.val (i, j)

/-- The sum `M + Mᵀ` viewed as a symmetric multiplier. -/
def symSum (M : Mat n n) : SymMat n :=
  ⟨WithLp.toLp 2 (fun ij => M ij.1 ij.2 + M ij.2 ij.1), fun _ _ => add_comm _ _⟩

/-! ## The original dual problem -/

def initial (W G : Mat m n) : SymMat n :=
  (-1 / 4 : ℝ) • symSum (Wᵀ * G)

def shifted (W G : Mat m n) (Λ : SymMat n) : Mat m n :=
  G + (2 : ℝ) • (W * entries Λ)

def nuclearNorm (X : Mat m n) : ℝ := (CFC.sqrt (Xᵀ * X)).trace

def dualObjective (W G : Mat m n) (Λ : SymMat n) : ℝ :=
  nuclearNorm (shifted W G Λ)

/-- Polar factor on full column rank matrices. The positive normal Gram matrix
ensures full column rank at every multiplier in the problem. -/
def msign (X : Mat m n) : Mat m n := X * (CFC.sqrt (Xᵀ * X))⁻¹

def dualGradient (W G : Mat m n) (Λ : SymMat n) : SymMat n :=
  symSum (Wᵀ * msign (shifted W G Λ))

def dualIterate (W G : Mat m n) (α : ℝ) (k : ℕ) : SymMat n :=
  (fun Λ => Λ - α • dualGradient W G Λ)^[k] (initial W G)

/-! ## Translation by the initial multiplier -/

def skewPart (W G : Mat m n) : Mat n n :=
  (1 / 2 : ℝ) • (Wᵀ * G - Gᵀ * W)

def normalGram (W G : Mat m n) : Mat n n := Gᵀ * (1 - W * Wᵀ) * G

def Admissible (A B : Mat n n) : Prop := 1 ≤ n ∧ Aᵀ = -A ∧ B.PosDef

def objective (A B : Mat n n) (Z : SymMat n) : ℝ :=
  let X := A + (2 : ℝ) • entries Z
  (CFC.sqrt (Xᵀ * X + B)).trace

def step (A B : Mat n n) (α : ℝ) (Z : SymMat n) : SymMat n :=
  Z - α • gradient (objective A B) Z

def iterate (A B : Mat n n) (α : ℝ) (k : ℕ) : SymMat n :=
  (step A B α)^[k] 0

/-- The translation must identify the actual objective, gradient and iterates. -/
def StiefelReduction : Prop :=
  ∀ (m n : ℕ), 1 ≤ n → n < m → ∀ W G : Mat m n,
    Wᵀ * W = 1 → (normalGram W G).PosDef →
    let A := skewPart W G
    let B := normalGram W G
    let Λ₀ := initial W G
    Admissible A B ∧
    (∀ Z : SymMat n, dualObjective W G (Λ₀ + Z) = objective A B Z ∧
      HasGradientAt (dualObjective W G) (dualGradient W G (Λ₀ + Z)) (Λ₀ + Z) ∧
      gradient (objective A B) Z = dualGradient W G (Λ₀ + Z)) ∧
    ∀ (α : ℝ) (k : ℕ), dualIterate W G α k = Λ₀ + iterate A B α k

/-! ## Spectral parameters and global smoothness -/

def sigma (B : Mat n n) : ℝ := Real.sqrt (sInf (spectrum ℝ B))

def beta (B : Mat n n) : ℝ := Real.sqrt (sSup (spectrum ℝ B))

open scoped Matrix.Norms.L2Operator in
def opNorm (A : Mat n n) : ℝ := ‖A‖

/-- The factor four comes from the two factors of two in the change of variables. -/
def smoothness (B : Mat n n) : ℝ := 4 / sigma B

def GlobalBounds (A B : Mat n n) : Prop :=
  let f := objective A B
  0 < sigma B ∧ 0 < smoothness B ∧ ContDiff ℝ ∞ f ∧ ConvexOn ℝ Set.univ f ∧
  LipschitzWith (smoothness B).toNNReal (gradient f) ∧
  ∃ Z : SymMat n, IsMinOn f Set.univ Z

/-! ## Curvature at a minimizer and the constant-step rate -/

/-- Differentiation takes place on the symmetric subspace in both arguments. -/
def hessian (A B : Mat n n) (Z : SymMat n) : SymMat n →L[ℝ] SymMat n :=
  fderiv ℝ (gradient (objective A B)) Z

/-- A proposed dimension-independent lower bound in terms of the two extreme
square roots of eigenvalues of B and the spectral norm of A. -/
def curvatureBound (σ β a : ℝ) : ℝ :=
  4 * σ ^ 3 / (β * (Real.sqrt (σ ^ 2 + a ^ 2)) ^ 3)

/-- The sharp local modulus is the least Hessian curvature on unit symmetric
directions. It is a supremum since the endpoint need not work on any open ball. -/
def SharpLocalModulus (A B : Mat n n) (Z : SymMat n) (μ : ℝ) : Prop :=
  IsLeast {c : ℝ | ∃ H : SymMat n, ‖H‖ = 1 ∧ c = ⟪H, hessian A B Z H⟫} μ ∧
  IsLUB {c : ℝ | ∃ r : ℝ, 0 < r ∧
    StrongConvexOn (Metric.ball Z r) c (objective A B)} μ

/-- Even the weaker global quadratic growth inequality fails at the minimizer. -/
def NoGlobalGrowth (A B : Mat n n) (Z : SymMat n) : Prop :=
  ¬ ∃ c : ℝ, 0 < c ∧ ∀ X : SymMat n,
    objective A B Z + c / 2 * ‖X - Z‖ ^ 2 ≤ objective A B X

/-- The norm of the linearized step gives the sharp local one-step factor.
The trajectory from zero can be faster, including when zero already minimizes
the objective. Every strictly larger factor below one gives a geometric bound. -/
def LinearRate (A B : Mat n n) (Z : SymMat n) (μ : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 2 / smoothness B →
    let ρ := ‖ContinuousLinearMap.id ℝ (SymMat n) - α • hessian A B Z‖
    let q := max |1 - α * μ| |1 - α * smoothness B|
    ρ ≤ q ∧ q < 1 ∧
    IsGLB {c : ℝ | ∃ r : ℝ, 0 < r ∧ ∀ X ∈ Metric.ball Z r,
      ‖step A B α X - Z‖ ≤ c * ‖X - Z‖} ρ ∧
    ∀ c : ℝ, ρ < c → c < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, ‖iterate A B α k - Z‖ ≤ C * c ^ k

def PositiveCurvature : Prop :=
  ∀ (n : ℕ) (A B : Mat n n), Admissible A B →
    let lower := curvatureBound (sigma B) (beta B) (opNorm A)
    0 < lower ∧ ∀ Z : SymMat n, IsMinOn (objective A B) Set.univ Z →
      NoGlobalGrowth A B Z ∧
      ∃ μ : ℝ, lower ≤ μ ∧ SharpLocalModulus A B Z μ ∧ LinearRate A B Z μ

/-- A counterexample must exhibit a nonzero symmetric vector in the kernel
of the actual Hessian at a global minimizer. -/
def SingularExample : Prop :=
  ∃ (n : ℕ) (A B : Mat n n) (Z H : SymMat n),
    Admissible A B ∧ IsMinOn (objective A B) Set.univ Z ∧ H ≠ 0 ∧ hessian A B Z H = 0

/-- The global gradient estimate is required in either outcome of the curvature question. -/
def TargetConjecture : Prop :=
  StiefelReduction ∧
  (∀ (n : ℕ) (A B : Mat n n), Admissible A B → GlobalBounds A B) ∧
  (PositiveCurvature ∨ SingularExample)

end

end BernsteinStiefelDualRate
