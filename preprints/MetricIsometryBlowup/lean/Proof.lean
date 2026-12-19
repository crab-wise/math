import Problems.MetricIsometryBlowup.Lemmas.Bridge
import Problems.MetricIsometryBlowup.Lemmas.Decompose
import Problems.MetricIsometryBlowup.Lemmas.Product
import Problems.MetricIsometryBlowup.Lemmas.Rounding

namespace MetricIsometryBlowup

/-- A fixed number of points gives only finitely many patterns of distance
equalities and tight triangles. Integer representatives of these patterns
suffice to construct witnesses for every metric by weighted products. -/
theorem solved_positive : MetricIsometryBlowup.TargetConjecture := by
  have h (n : ℕ) : ∃ k, ∀ d : Mat n, Pseudo d → Witness d k :=
    uniform n Witness integer_rep (integral_witness integer_eppa)
      witness_zero witness_mono witness_step
  choose f hf using h
  refine ⟨f, fun n M => witness_fin (M := M) (hf n M.dist ?_)⟩
  refine ⟨M.dist_self, M.dist_comm, fun t => ?_⟩
  exact sub_nonneg.mpr (M.dist_triangle t.1 t.2.1 t.2.2)

end MetricIsometryBlowup
