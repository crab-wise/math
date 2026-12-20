module

public import Problems.CesistaStiefelAltProj.Statement

@[expose] public section

namespace CesistaStiefelAltProj

open scoped MatrixOrder Matrix
open Matrix

variable {m n : ℕ}

/-- Squared Frobenius distance to the tangent space at `W`. -/
noncomputable def energy (W A : Mat m n) : ℝ :=
  trace ((A - tangentProj W A)ᵀ * (A - tangentProj W A))

theorem tangentProj_mem_tangentSpace (W A : Mat m n) (hw : W ∈ stiefel m n) :
    tangentProj W A ∈ tangentSpace W := by
  change Wᵀ * W = 1 at hw
  change Wᵀ * tangentProj W A + (tangentProj W A)ᵀ * W = 0
  have hs : (Wᵀ * A + Aᵀ * W)ᵀ = Wᵀ * A + Aᵀ * W := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, add_comm]
  unfold tangentProj
  rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hw, Matrix.one_mul,
    transpose_sub, transpose_smul, transpose_mul, hs, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_assoc, hw, Matrix.mul_one, sub_add_sub_comm, ← add_smul, add_halves,
    one_smul, sub_self]

theorem tangentProj_orthogonal (W A T : Mat m n) (ht : T ∈ tangentSpace W) :
    trace ((A - tangentProj W A)ᵀ * T) = 0 := by
  have ht' : (Wᵀ * T)ᵀ = -(Wᵀ * T) := by
    rw [transpose_mul, transpose_transpose]
    exact eq_neg_of_add_eq_zero_right ht
  have hs : (Wᵀ * A + Aᵀ * W)ᵀ = Wᵀ * A + Aᵀ * W := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, add_comm]
  have h : trace ((Wᵀ * A + Aᵀ * W) * (Wᵀ * T)) = 0 := by
    have e := trace_transpose ((Wᵀ * A + Aᵀ * W) * (Wᵀ * T))
    rw [transpose_mul, hs, ht', Matrix.neg_mul, trace_neg, trace_mul_comm] at e
    linarith
  unfold tangentProj
  rw [sub_sub_cancel, transpose_smul, transpose_mul, hs, Matrix.smul_mul,
    Matrix.mul_assoc, trace_smul, h, smul_zero]

theorem energy_le_of_mem_tangentSpace (W B Y : Mat m n) (hw : W ∈ stiefel m n)
    (hy : Y ∈ tangentSpace W) : energy W B ≤ trace ((B - Y)ᵀ * (B - Y)) := by
  have ht : tangentProj W B - Y ∈ tangentSpace W := by
    have hb := tangentProj_mem_tangentSpace W B hw
    unfold tangentSpace at *
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_sub, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, hb, hy, sub_self]
  have h := tangentProj_orthogonal W B _ ht
  have h' := h
  rw [← trace_transpose, transpose_mul, transpose_transpose] at h'
  have hp := (posSemidef_conjTranspose_mul_self (tangentProj W B - Y)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  have he : B - Y = (B - tangentProj W B) + (tangentProj W B - Y) := by abel
  unfold energy
  rw [he, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    trace_add, trace_add, trace_add, h, h']
  linarith

theorem trace_lower (D : Mat m n) (H : Mat n n) (δ : ℝ)
    (hd : (δ • (1 : Mat n n)) ≤ H) :
    δ * (Dᵀ * D).trace ≤ (H * (Dᵀ * D)).trace := by
  have h := ((Matrix.le_iff.mp hd).mul_mul_conjTranspose_same D).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, trace_mul_cycle, trace_mul_comm, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul] at h
  exact sub_nonneg.mp h

theorem trace_upper (D : Mat m n) (H : Mat n n) (hh : H ≤ (2 : ℝ) • (1 : Mat n n)) :
    (H * (Dᵀ * D)).trace ≤ 2 * (Dᵀ * D).trace := by
  have h := ((Matrix.le_iff.mp hh).mul_mul_conjTranspose_same D).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, trace_mul_cycle, trace_mul_comm, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul] at h
  exact sub_nonneg.mp h

private theorem polar_distance (A B : Mat m n) (H : Mat n n)
    (ha : A ∈ stiefel m n) (hb : B ∈ stiefel m n) (hh : H.PosDef) :
    trace ((A - B * H)ᵀ * (A - B * H)) - trace ((B - B * H)ᵀ * (B - B * H)) =
      trace (H * ((B - A)ᵀ * (B - A))) := by
  change Aᵀ * A = 1 at ha
  change Bᵀ * B = 1 at hb
  have hs : Hᵀ = H := by
    rw [← conjTranspose_eq_transpose_of_trivial, hh.isHermitian.eq]
  simp only [transpose_sub, transpose_mul, hs, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, Matrix.mul_assoc, ha, hb]
  rw [trace_mul_cycle' Aᵀ B H, trace_mul_cycle' Bᵀ B H, hb]
  ring

theorem sufficient_decrease (W A B : Mat m n) (H : Mat n n) (δ : ℝ)
    (hw : W ∈ stiefel m n) (ha : A ∈ stiefel m n) (hb : B ∈ stiefel m n)
    (hh : H.PosDef) (hy : tangentProj W A = B * H) (hd : (δ • (1 : Mat n n)) ≤ H) :
    δ * (Matrix.trace ((B-A)ᵀ * (B-A))) ≤ energy W A - energy W B := by
  have h := energy_le_of_mem_tangentSpace W B _ hw (tangentProj_mem_tangentSpace W A hw)
  rw [hy] at h
  refine (trace_lower (B - A) H δ hd).trans ?_
  rw [← polar_distance A B H ha hb hh]
  apply sub_le_sub _ h
  unfold energy
  rw [hy]

theorem energy_eq_trace (W A B : Mat m n) (H : Mat n n)
    (hw : W ∈ stiefel m n) (ha : A ∈ stiefel m n) (hb : B ∈ stiefel m n)
    (hh : H.PosDef) (hy : tangentProj W A = B * H) :
    energy W A = (n : ℝ) - (H ^ 2).trace ∧
      2 * (H.trace - (H ^ 2).trace) = (H * ((B-A)ᵀ * (B-A))).trace := by
  have he := polar_distance A B H ha hb hh
  change Aᵀ * A = 1 at ha
  change Bᵀ * B = 1 at hb
  have hs : Hᵀ = H := by
    rw [← conjTranspose_eq_transpose_of_trivial, hh.isHermitian.eq]
  have hg : (B * H)ᵀ * (B * H) = H ^ 2 := by
    rw [transpose_mul, hs, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B H,
      hb, Matrix.one_mul, sq]
  have ho := tangentProj_orthogonal W A _ (tangentProj_mem_tangentSpace W A hw)
  rw [hy, transpose_sub, Matrix.sub_mul, trace_sub, hg] at ho
  have ho' := trace_transpose (Aᵀ * (B * H))
  rw [transpose_mul, transpose_transpose] at ho'
  have heA : trace ((A - B * H)ᵀ * (A - B * H)) = (n : ℝ) - (H ^ 2).trace := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ha, hg,
      trace_sub, trace_sub, trace_sub, trace_one, Fintype.card_fin]
    linarith
  constructor
  · unfold energy
    rw [hy, heA]
  · rw [← he, heA, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hb, hg, transpose_mul, hs, Matrix.mul_assoc, hb, ← Matrix.mul_assoc Bᵀ B H, hb,
      Matrix.one_mul, Matrix.mul_one, trace_sub, trace_sub, trace_sub, trace_one,
      Fintype.card_fin]
    ring

end CesistaStiefelAltProj
