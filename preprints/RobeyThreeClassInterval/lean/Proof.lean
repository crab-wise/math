module

public import Problems.RobeyThreeClassInterval.Statement
public import Problems.RobeyThreeClassInterval.Ordering
public import Problems.RobeyThreeClassInterval.Binary
public import Problems.RobeyThreeClassInterval.Domination
public import Problems.RobeyThreeClassInterval.Interval
public import Problems.RobeyThreeClassInterval.Fibers

public section

namespace RobeyThreeClassInterval

/-- The threshold selector bounds the accuracy of every ordered interval rule.
The adjacent cuts compete only when ordered, and ties can use the common cut. -/
theorem intervalMass_le_selected {p : ℕ} {μ : Point p} {a b u v w ε : ℝ}
    (hμ : ‖μ‖ = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (he : 0 < ε) (ha : 2 * ε < -a) (hb : 2 * ε < b) {l h : EReal} (hlh : l ≤ h) :
    let cuts := optimalThresholds μ a b u v w ε
    intervalMass a b u v w ε l h ≤
      1 - robustRisk μ a b u v w ε (intervalClassifier μ cuts.1 cuts.2) := by
  let c := binaryThreshold a b u w ε
  let lo := binaryThreshold a 0 u v ε
  let hi := binaryThreshold 0 b v w ε
  let risk := fun x y => robustRisk μ a b u v w ε (intervalClassifier μ x y)
  have acc {x y : EReal} (hxy : x ≤ y) :
      1 - risk x y = intervalMass a b u v w ε x y :=
    Interval.accuracy hμ he.le hxy hv hs (fun r => (measurePreserving_projection hμ r).map_eq)
  have bound : intervalMass a b u v w ε l h ≤ 1 - risk c c ∨
      lo ≤ hi ∧ intervalMass a b u v w ε l h ≤ 1 - risk lo hi := by
    rcases intervalMass_le_candidates hu hv hw he.le ha hb hlh with h₁ | ⟨ho, h₂⟩
    · exact .inl (h₁.trans_eq (acc le_rfl).symm)
    · exact .inr ⟨ho, h₂.trans_eq (acc ho).symm⟩
  unfold optimalThresholds
  dsimp only
  split
  · rename_i hy
    change lo ≤ hi ∧ risk lo hi < risk c c at hy
    change _ ≤ 1 - risk lo hi
    exact bound.elim (fun h₁ => h₁.trans (sub_le_sub_left hy.2.le _)) And.right
  · rename_i hn
    change ¬(lo ≤ hi ∧ risk lo hi < risk c c) at hn
    change _ ≤ 1 - risk c c
    rcases bound with h₁ | ⟨ho, h₂⟩
    · exact h₁
    · exact h₂.trans (sub_le_sub_left (le_of_not_gt (fun hlt => hn ⟨ho, hlt⟩)) _)

/-- Global robust optimality for all admissible priors, dimensions and radii. -/
theorem solved_positive : RobeyThreeClassInterval.TargetConjecture := by
  intro p μ a b u v w ε hμ ha hb hu hv hw hs he hr cuts risk f _hf
  have hgap := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hr
  rw [abs_of_pos hb, abs_of_neg ha, mul_comm] at hgap
  rw [← sub_le_sub_iff_left (1 : ℝ)]
  apply one_sub_robustRisk_le_of_fiber_bound hμ hs f
  intro A B C ma mb mc ab ac bc
  obtain ⟨l, h, hlh, hm⟩ := separated_mass_le ha hb hu hv hw he A B C ma mb mc ab ac bc
  rw [Interval.mass_middle ε l h hv] at hm
  exact hm.trans (intervalMass_le_selected hμ hu hv hw hs he
    (lt_min_iff.mp hgap).2 (lt_min_iff.mp hgap).1 hlh)

end RobeyThreeClassInterval
