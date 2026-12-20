module
public import Problems.BuchananDepth2NTKCurves.Shallow
public import Problems.BuchananDepth2NTKCurves.Curve
public import Problems.BuchananDepth2NTKCurves.Deep
public import Problems.BuchananDepth2NTKCurves.Cubic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace BuchananDepth2NTKCurves
open Real Set
open scoped ENNReal RealInnerProductSpace

theorem cubic_point (a b t : ℝ) : cubic (point a b t) = a ^ 2 * b := by
  simp [cubic, point]
  have hc : cos t ^ 2 - sin t ^ 2 = cos (2*t) := by
    rw [cos_two_mul]; linarith [sin_sq_add_cos_sq t]
  calc
    _ = a ^ 2 * b * ((cos t ^ 2 - sin t ^ 2)*cos (2*t) +
        (2*sin t*cos t)*sin (2*t)) := by ring
    _ = _ := by rw [hc, ← sin_two_mul]; nlinarith [congrArg (fun u => a^2*b*u) (sin_sq_add_cos_sq (2*t))]

theorem point_inner (a b c e s t : ℝ) :
    ⟪point a b s, point c e t⟫ =
    a*c*cos (s-t) + b*e*cos (2*(s-t)) := by
  rw [mul_sub, cos_sub, cos_sub]
  simp [PiLp.inner_apply, point, Fin.sum_univ_succ]
  ring

def phase (a b : ℝ) (h : a^2+b^2=1) (t : ℝ) : Sphere 4 :=
  ⟨point a b t, by
    rw [Metric.mem_sphere, dist_zero_right]
    have ht := point_inner a b a b t t
    rw [real_inner_self_eq_norm_sq, sub_self, mul_zero, cos_zero] at ht
    nlinarith [norm_nonneg (point a b t)]⟩

def times : Fin 4 → ℝ := ![0, π/2, π, 3*π/2]

theorem times_mem (i : Fin 4) : times i ∈ Icc 0 (3*π/2) := by
  fin_cases i <;> constructor <;> norm_num [times] <;> linarith [pi_pos]

theorem point_sum (a b : ℝ) (z : Ambient 4) :
    ∑ i, ⟪point a b (times i), z⟫ = 0 := by
  rw [← sum_inner]
  suffices ∑ i, point a b (times i) = 0 by rw [this, inner_zero_left]
  ext j
  fin_cases j <;>
    simp [Fin.sum_univ_succ, times, point, show 3*π/2 = π/2 + π by ring,
      cos_add_pi, sin_add_pi, cos_two_mul, sin_two_mul]; ring

/-- The maximum inner product across classes occurs at phase difference π.
For c = cos(s-t) the deficit factors as (1+c)(a²-2b²(1-c)). -/
theorem dist_lower (a b s t : ℝ) (hab : a^2+b^2=1) (hb : b ≤ 1/3) (hp : 0 < b) :
    ⟪point a b s, point (-a) (-b) t⟫ ≤ 1-2*b^2 := by
  rw [point_inner, cos_two_mul]
  have h : 0 ≤ a^2-2*b^2*(1-cos (s-t)) := by
    nlinarith [neg_one_le_cos (s-t), mul_nonneg (sq_nonneg b)
      (show 0 ≤ 1 + cos (s-t) by linarith [neg_one_le_cos (s-t)])]
  nlinarith [mul_nonneg h (show 0 ≤ 1 + cos (s-t) by linarith [neg_one_le_cos (s-t)])]

theorem delta_bound (b : ℝ) (hb : b ≤ 1/3) (hp : 0 < b) :
    arccos (1-2*b^2) ≤ π*b := by
  have h := mul_le_sin (arccos_nonneg (1-2*b^2))
    (arccos_lt_pi_div_two.mpr (by nlinarith : 0 < 1-2*b^2)).le
  rw [sin_arccos] at h
  have hs : √(1-(1-2*b^2)^2) ≤ 2*b := by
    rw [sqrt_le_iff]; constructor <;> nlinarith [sq_nonneg (b^2)]
  have hm := mul_le_mul_of_nonneg_left (h.trans hs) pi_pos.le
  field_simp at hm
  linarith

theorem point_neg (a b t : ℝ) : point (-a) (-b) t = -point a b t := by
  ext j
  fin_cases j <;> simp [point]

/-- The pair at amplitude b has an exact minimum angle, infinite shallow
cost, and a depth-three cost bounded by 16π/b. -/
theorem family_member
    (b : ℝ) (hb : b ≤ 1/3) (hp : 0 < b) :
    ∃ P : CurvePair, P.length ≤ 16*π ∧ 0 ≤ P.κ ∧ P.κ ≤ 10 ∧
      P.Δ = arccos (1-2*b^2) ∧ P.cost 2 = ⊤ ∧
      P.cost 3 ≤ ENNReal.ofReal (16*π/b) := by
  let a := √(1-b^2)
  have ha : 0 < a := sqrt_pos.mpr (by nlinarith)
  have h : a^2+b^2 = 1 := by
    dsimp [a]; rw [sq_sqrt (by nlinarith : 0 ≤ 1-b^2)]; ring
  have hn : (-a)^2+(-b)^2 = 1 := by simpa using h
  obtain ⟨M, hm, ⟨k, hk, ek⟩, em⟩ := arc_exists a b ha.ne' h
  obtain ⟨N, hn', ⟨l, hl, el⟩, en⟩ := arc_exists (-a) (-b) (neg_ne_zero.mpr ha.ne') hn
  have hd : Disjoint M.points N.points := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨s, _, hs⟩ := (em x).mp hx
    obtain ⟨t, _, ht⟩ := (en x).mp hy
    have eq := congrArg cubic (hs.symm.trans ht)
    rw [cubic_point, cubic_point, neg_sq, mul_neg] at eq
    linarith [show 0 < a^2*b by positivity]
  have hmin : IsLeast (image2 geodesicDist M.points N.points) (arccos (1-2*b^2)) := by
    constructor
    · refine ⟨phase a b h 0, (em _).mpr ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩,
        phase (-a) (-b) hn π, (en _).mpr ⟨π, ⟨pi_pos.le, by linarith [pi_pos]⟩, rfl⟩, ?_⟩
      unfold geodesicDist phase
      dsimp only
      rw [point_inner, zero_sub, cos_two_mul, cos_neg, cos_pi]
      congr 1
      nlinarith
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨s, _, hs⟩ := (em x).mp hx
      obtain ⟨t, _, ht⟩ := (en y).mp hy
      unfold geodesicDist
      rw [hs, ht]
      exact antitone_arccos (dist_lower a b s t h hb hp)
  let P : CurvePair := {
    d := 4, plus := M, minus := N, disjoint := hd
    Δ := arccos (1-2*b^2), Δ_pos := arccos_pos.mpr (by nlinarith)
    min_dist := hmin, κ := max k l
    max_curvature := by rw [ek, el]; exact isGreatest_singleton.union isGreatest_singleton }
  refine ⟨P, ?_, ?_, max_le hk hl, rfl, ?_, ?_⟩
  · change M.length + N.length ≤ _
    linarith
  · have hk' : k ∈ M.curvatures := by rw [ek]; simp
    obtain ⟨s, _, rfl⟩ := hk'
    exact le_trans (norm_nonneg _) (le_max_left _ l)
  · exact shallow_top P (fun i => phase a b h (times i)) (fun i => phase (-a) (-b) hn (times i))
      (fun i => (em _).mpr ⟨_, times_mem i, rfl⟩)
      (fun i => (en _).mpr ⟨_, times_mem i, rfl⟩)
      (fun i => point_neg a b (times i)) (point_sum a b)
  · have hu : 0 < a^2*b := by positivity
    obtain ⟨r, hr, hball⟩ := cubic_ball theta_three_sub_cubic _ hu
    let f : Sphere P.d → ℝ := fun x => cubic x.val / (a^2*b)
    have hf : Separates P f := by
      constructor
      · intro x hx
        obtain ⟨s, _, hs⟩ := (em x).mp hx
        change 1 ≤ cubic x.val / (a^2*b)
        rw [hs, cubic_point, div_self hu.ne']
      · intro x hx
        obtain ⟨s, _, hs⟩ := (en x).mp hx
        change cubic x.val / (a^2*b) ≤ -1
        rw [hs, cubic_point, neg_sq, mul_neg, neg_div, div_self hu.ne']
    refine le_trans (iInf₂_le f hf) (le_trans (iInf₂_le r hball) ?_)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    refine hr.trans ?_
    rw [div_le_div_iff₀ hu hp]
    have hhalf : 1 ≤ 2*a^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hhalf (show 0 ≤ π*b by positivity)]

end BuchananDepth2NTKCurves
end
