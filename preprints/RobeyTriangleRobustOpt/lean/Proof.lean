module

public import Problems.RobeyTriangleRobustOpt.Statement

public section

namespace RobeyTriangleRobustOpt

open MeasureTheory ProbabilityTheory

/-- The three vertices in the planar example all have norm one. -/
lemma vertex_norm (k : Fin 3) : ‖classMean (p := 2) le_rfl 1 k‖ = 1 := by
  have h : ‖classMean (p := 2) le_rfl 1 k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [classMean, EuclideanSpace.single, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (classMean (p := 2) le_rfl 1 k)]

/-- Two distinct predictions suffice to force an error for any true label. -/
lemma exists_wrong_vertex (k : Fin 3) :
    ∃ y : Point 2, ‖y‖ = 1 ∧ nearestMean le_rfl 1 y ≠ k := by
  by_cases hk : k = 0
  · subst k
    have hne : classMean (p := 2) le_rfl 1 1 ≠ classMean le_rfl 1 0 := by
      intro h
      have he := congrArg (fun x : Point 2 => x 1) h
      have hs : 0 < Real.sin (2 * Real.pi / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      exact hs.ne' (by simpa [classMean, EuclideanSpace.single, PiLp.single_apply] using he)
    refine ⟨_, vertex_norm 1, ?_⟩
    simp [nearestMean, not_le.mpr (dist_pos.mpr hne), dist_nonneg]
  · refine ⟨_, vertex_norm 0, ?_⟩
    simpa [nearestMean, dist_nonneg] using Ne.symm hk

/-- Summing the coordinate second moments for a Gaussian with identity covariance. -/
lemma gaussian_second_moment (m : Point 2) :
    Integrable (fun x => ‖x‖ ^ 2) (multivariateGaussian m 1) ∧
      (∫ x, ‖x‖ ^ 2 ∂multivariateGaussian m 1) = 2 + ‖m‖ ^ 2 := by
  have hmap (i : Fin 2) :=
    measurePreserving_eval_multivariateGaussian (μ := m) (i := i) Matrix.PosSemidef.one
  have hLp (i : Fin 2) : MemLp (fun x : Point 2 => x i) 2 (multivariateGaussian m 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (hmap i)
  have hcoord (i : Fin 2) : (∫ x, x i ^ 2 ∂multivariateGaussian m 1) = 1 + m i ^ 2 := by
    have hmean : (∫ x, x i ∂multivariateGaussian m 1) = m i := by
      simpa only [id_eq, (hmap i).map_eq, integral_id_gaussianReal] using
        (integral_map (μ := multivariateGaussian m 1)
          (hmap i).measurable.aemeasurable aestronglyMeasurable_id).symm
    have hv := variance_eval_multivariateGaussian (μ := m) Matrix.PosSemidef.one i
    rw [variance_eq_sub (hLp i), Matrix.one_apply_eq, hmean] at hv
    exact sub_eq_iff_eq_add.mp hv
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum _ (fun i _ => (hLp i).integrable_sq), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hLp i).integrable_sq)]
  simp_rw [hcoord, Fin.sum_univ_two]
  ring

/-- On the ball of radius four the adversary can reach a wrongly labelled vertex.
Markov's inequality bounds the mass outside that ball by 3/16. -/
lemma nearest_error_lower_bound (k : Fin 3) :
    13 / 16 ≤ (classLaw (p := 2) le_rfl 1 k).real (errorEvent 5 (nearestMean le_rfl 1) k) := by
  unfold classLaw
  obtain ⟨hint, hmom⟩ := gaussian_second_moment (classMean (p := 2) le_rfl 1 k)
  rw [vertex_norm] at hmom
  have htail := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => sq_nonneg ‖x‖) hint 16
  rw [hmom] at htail
  let tail := {x : Point 2 | 16 ≤ ‖x‖ ^ 2}
  have hmeas : MeasurableSet tail := measurableSet_le measurable_const (by fun_prop)
  have hsub : tailᶜ ⊆ errorEvent 5 (nearestMean le_rfl 1) k := by
    obtain ⟨y, hy, hwrong⟩ := exists_wrong_vertex k
    intro x hx
    have hx' : ‖x‖ ^ 2 < 16 := lt_of_not_ge hx
    refine ⟨y - x, (norm_sub_le _ _).trans ?_, by simpa only [add_sub_cancel] using hwrong⟩
    rw [hy]
    nlinarith
  refine le_trans ?_ (measureReal_mono hsub)
  rw [probReal_compl_eq_one_sub hmeas]
  unfold tail
  linarith

/-- A constant prediction is robustly correct precisely for the first class. -/
lemma constant_risk {p : ℕ} (hp : 2 ≤ p) (μ ε : ℝ) (hε : 0 ≤ ε) :
    robustRisk hp μ ε (fun _ => 0) = 2 / 3 := by
  have hevent (k : Fin 3) : errorEvent (p := p) ε (fun _ => 0) k =
      if k = 0 then ∅ else Set.univ := by
    split
    · subst k
      ext x
      simp [errorEvent]
    · rename_i hk
      exact Set.eq_univ_of_forall fun x => ⟨0, by simpa using hε, Ne.symm hk⟩
  norm_num [robustRisk, Fin.sum_univ_three, hevent, classLaw, probReal_univ]

/-- The constant classifier improves robust risk by at least 7/48 in this example. -/
theorem explicit_risk_gap :
    robustRisk (p := 2) le_rfl 1 5 (fun _ => 0) + 7 / 48 ≤
      robustRisk (p := 2) le_rfl 1 5 (nearestMean le_rfl 1) := by
  rw [constant_risk _ _ _ (by norm_num), robustRisk, Fin.sum_univ_three]
  linarith [nearest_error_lower_bound 0, nearest_error_lower_bound 1,
    nearest_error_lower_bound 2]

theorem solved_counterexample : ¬ RobeyTriangleRobustOpt.TargetConjecture := by
  intro h
  have hle := h 2 le_rfl 1 5 (by norm_num) (by norm_num) (fun _ => 0) measurable_const
  linarith [explicit_risk_gap]

end RobeyTriangleRobustOpt
