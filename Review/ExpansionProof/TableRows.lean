module

public import Review.ExpansionProof.TableDefs

@[expose] public section

/-! # The ordered size and mass table at the cutoff -/

noncomputable section
namespace FiniteMath.Boundary.Classes

variable {i j k : ℕ}

set_option synthInstance.maxSize 512 in
/-- Integer arithmetic suffices for all comparisons. Every one of the
three coordinates is bounded by the size of the active set. -/
private theorem check_rows : ∀ i j k : Fin 17,
    0 < i.val → 0 < j.val → i.val + j.val + k.val ≤ 16 →
    let n := count i j k
    let d : ℕ := 2^(i.val+j.val+k.val)
    (d < 8*n → StrictShapes i j k (4*n = d) (16*n = 3*d) (32*n = 5*d)
      (64*n = 9*d) (256*n = 35*d)) ∧ (d = 8*n ↔ EighthRow i j k) := by
  unfold StrictShapes EighthRow
  dsimp only
  decide +kernel

private theorem rows (hi : 0 < i) (hj : 0 < j) (hb : i + j + k ≤ 16) :
    (1/8 < mass i j k → StrictRow i j k (mass i j k)) ∧
    (mass i j k = 1/8 ↔ EighthRow i j k) := by
  obtain ⟨hs, he⟩ := check_rows ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ hi hj hb
  constructor
  · intro h
    rw [mass, div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm] at h
    norm_cast at h
    specialize hs h
    unfold StrictRow mass
    convert hs using 1
    all_goals
      rw [div_eq_div_iff (by positivity) (by norm_num), mul_comm]
      norm_cast
    simp
  · rw [← he, mass, div_eq_div_iff (by positivity) (by norm_num), mul_comm, one_mul, eq_comm]
    norm_cast

set_option maxRecDepth 2048 in
private theorem of_strict {p : ℝ} (h : StrictRow i j k p) :
    1/8 < p ∧ mass i j k = p := by
  unfold StrictRow StrictShapes at h
  casesm* _ ∨ _
  all_goals
    rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨rfl, rfl, rfl, rfl⟩
    constructor
    · norm_num
    rw [mass, div_eq_div_iff (by positivity) (by norm_num)]
    norm_cast

theorem mass_strict_iff (hi : 0 < i) (hj : 0 < j) (hb : i + j + k ≤ 16) (p : ℝ) :
    1/8 < p ∧ mass i j k = p ↔ StrictRow i j k p := by
  refine ⟨?_, of_strict⟩
  rintro ⟨h, rfl⟩
  exact (rows hi hj hb).1 h

theorem mass_eighth_iff (hi : 0 < i) (hj : 0 < j) (hb : i + j + k ≤ 16) :
    mass i j k = 1/8 ↔ EighthRow i j k :=
  (rows hi hj hb).2

end FiniteMath.Boundary.Classes
end
