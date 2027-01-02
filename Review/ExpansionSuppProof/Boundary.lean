module

public import Review.ExpansionSuppProof.Sign
public import Review.ExpansionProof.Correction
public import Review.ExpansionSuppProof.Support

@[expose] public section

/-! # Matrices whose full relation space sits at the cutoff -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.S

open Module Finset Filter Topology Correction Window
open scoped Classical

variable {m n d j : ℕ} {ρ δ : ℝ}

/-- All relations between the rows. -/
def leftKernel (x : Draw m n) : Plane m where
  carrier := {u | ∀ j, ∑ i, u i * real x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv j
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    rw [hu j, hv j, add_zero]
  smul_mem' := by
    intro c u hu j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← mul_sum, hu j, mul_zero]

/-- All relations between the columns. -/
def rightKernel (x : Draw m n) : Plane n := leftKernel x.transpose

/-- Rank exactly `m - d`, with a full relation space of normalized mass 1/2 on a counted side. -/
def boundary (d m n : ℕ) : Set (Draw m n) :=
  {x | (real x).rank + d = m ∧
    (beta (leftKernel x) = 1/2 ∨ m = n ∧ beta (rightKernel x) = 1/2)}

def column (x : Draw m n) : Core.Space m := perp (leftKernel x)

theorem column_occurs (x : Draw m n) : occurs (column x) (flip x) := by
  intro j
  rw [column, mem_perp, word_apply]
  exact fun u hu => hu j

theorem column_eq (x : Draw m n) : column x = Submodule.span ℝ (Set.range (real x).col) := by
  rw [column, ← perp_perp (Submodule.span ℝ (Set.range (real x).col))]
  congr 1
  ext u
  rw [mem_perp]
  constructor
  · intro hu v hv
    have : Submodule.span ℝ (Set.range (real x).col) ≤ perp (Submodule.span ℝ {u}) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩ w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change ∑ i, (c * u i) * real x i j = 0
      simp only [mul_assoc, ← mul_sum]
      exact mul_eq_zero_of_right c (hu j)
    have h := mem_perp.mp (this hv) u (Submodule.mem_span_singleton_self u)
    rw [← h]
    exact sum_congr rfl fun i _ => mul_comm _ _
  · intro hu j
    have h := hu _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← h]
    exact sum_congr rfl fun i _ => mul_comm _ _

theorem finrank_column (x : Draw m n) : finrank ℝ (column x) = (real x).rank := by
  rw [column_eq, Matrix.finrank_span_range_col]

theorem column_le {x : Draw m n} {V : Core.Space m} (h : occurs V (flip x)) : column x ≤ V := by
  rw [column_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have := h j
  rwa [word_apply] at this

theorem column_closed (x : Draw m n) : closed true (column x) := by
  refine le_antisymm (gridSpan_le _ _) ?_
  refine column_le fun j => ?_
  exact mem_gridSpan (Or.inl rfl) (column_occurs x j)

/-- On exact rank an occurring space of the right dimension is the column space. -/
theorem column_unique {x : Draw m n} (hr : (real x).rank + d = m) {V : Core.Space m}
    (hd : finrank ℝ V + d ≤ m) (h : occurs V (flip x)) : V = column x := by
  refine (Submodule.eq_of_le_of_finrank_le (column_le h) ?_).symm
  rw [finrank_column]
  omega

theorem beta_column (x : Draw m n) (hr : (real x).rank + d = m) :
    beta (leftKernel x) = 1/2 ↔ fair (column x) = cutoff d := by
  have hd : finrank ℝ (leftKernel x) = d := by
    have h1 := finrank_perp (leftKernel x)
    have h2 := finrank_column x
    unfold column at h2
    omega
  have := beta_eq_half hd
  unfold Supp.beta at this
  unfold beta
  rw [fair_eq]
  exact this

theorem rank_transpose (x : Draw m n) : (real x.transpose).rank = (real x).rank := by
  rw [← Matrix.rank_transpose]
  rfl

/-- Same side: a kernel at the cutoff excludes a listed witness. -/
theorem not_listed {x : Draw m n} (hr : (real x).rank + d = m) (hb : beta (leftKernel x) = 1/2)
    {H : Plane m} (hH : H ∈ listed m d) : ¬ occurs (perp H) (flip x) := by
  intro h
  have hs := mem_strict.mp (mem_listed.mp hH)
  have he := column_unique hr hs.2.1.le h
  rw [he] at hs
  exact hs.2.2.ne' ((beta_column x hr).mp hb)

theorem column_listed {x : Draw m n} (hr : (real x).rank + d = m)
    (hf : cutoff d ≤ fair (column x)) :
    Expansion.listed true ((1/2)^(d+1)) d (column x) :=
  ⟨column_closed x, by rw [finrank_column, hr], hf⟩

/-- A kernel at the cutoff together with a listed witness needs both sides of a square. -/
theorem both_sides {x : Draw m n} (hx : x ∈ boundary d m n) (hu : x ∈ union (full d m n)) :
    m = n ∧ witnessed true ((1/2)^(d+1)) d (flip x) ∧
      witnessed true ((1/2)^(d+1)) d (transpose (flip x)) := by
  obtain ⟨hr, hb⟩ := hx
  obtain ⟨w, hw, hh⟩ := hu
  have hr' : m = n → (real x.transpose).rank + d = n := fun h => by
    rw [rank_transpose]
    omega
  have strictW : ∀ {k : ℕ} {H : Plane k}, H ∈ listed k d →
      Expansion.listed true ((1/2)^(d+1)) d (perp H) := fun hH => by
    obtain ⟨a, b, c⟩ := mem_strict.mp (mem_listed.mp hH)
    exact ⟨closed_of_sign a, b.le, c.le⟩
  cases w with
  | inl H =>
    have ho := holds_inl.mp hh
    rcases hb with hb | ⟨he, hb⟩
    · exact absurd ho (not_listed hr hb hw)
    · refine ⟨he, ⟨OrderDual.toDual ⟨_, strictW hw⟩, ho⟩,
        ⟨OrderDual.toDual ⟨_, column_listed (hr' he) ((beta_column _ (hr' he)).mp hb).ge⟩,
          column_occurs x.transpose⟩⟩
  | inr H =>
    obtain ⟨he, hw⟩ : m = n ∧ H ∈ listed n d := hw
    have ho := holds_inr.mp hh
    rcases hb with hb | ⟨-, hb⟩
    · exact ⟨he, ⟨OrderDual.toDual ⟨_, column_listed hr ((beta_column _ hr).mp hb).ge⟩,
        column_occurs x⟩, ⟨OrderDual.toDual ⟨_, strictW hw⟩, ho⟩⟩
    · exact absurd ho (not_listed (x := x.transpose) (hr' he) hb hw)

/-- A missed matrix outside the boundary event has no witness at the cutoff, except
for a copy system on the longer side. -/
theorem missed_cases {x : Draw m n} (hj : m + j = n) (hr : (real x).rank + d = m)
    (hu : x ∉ union (full d m n)) (hb : x ∉ boundary d m n)
    (he : eitherSide true ((1/2)^(d+1)) d (d+j) (flip x)) :
    ∃ W ∈ copies n d, j = 1 ∧ occurs W (transpose (flip x)) := by
  have side : ∀ {m n : ℕ} {x : Draw m n}, (real x).rank + d = m →
      (∀ H ∈ listed m d, ¬ occurs (perp H) (flip x)) → beta (leftKernel x) ≠ 1/2 →
      witnessed true ((1/2)^(d+1)) d (flip x) → False := by
    intro m n x hr hu hb ⟨w, hw⟩
    obtain ⟨-, hd, hf⟩ := space_listed w
    have he := column_unique hr hd hw
    rw [he] at hf hd
    rcases hf.eq_or_lt with h | h
    · exact hb ((beta_column x hr).mpr h.symm)
    · refine hu (leftKernel x) (mem_listed.mpr ?_) (column_occurs x)
      have hdim : finrank ℝ (column x) + d = m := by rw [finrank_column, hr]
      exact mem_strict.mpr ⟨span_of_strict hdim h, hdim, h⟩
  rcases he with he | he
  · exact (side hr (fun H hH ho => hu ⟨.inl H, hH, holds_inl.mpr ho⟩)
      (fun h => hb ⟨hr, Or.inl h⟩) he).elim
  · obtain ⟨w, hw⟩ := he
    obtain ⟨-, hd, hf⟩ := space_listed w
    have hle : n ≤ finrank ℝ (space w) + (d+1) := defect_le hf
    by_cases h0 : j = 0
    · subst h0
      obtain rfl : m = n := by omega
      refine (side (x := x.transpose) (by rw [rank_transpose, hr])
        (fun H hH ho => hu ⟨.inr H, ⟨rfl, hH⟩, holds_inr.mpr ho⟩)
        (fun h => hb ⟨hr, Or.inr ⟨rfl, h⟩⟩) ⟨w, hw⟩).elim
    · exact ⟨space w, copies_iff.mpr ⟨by omega, hf⟩, by omega, hw⟩

end FiniteMath.Boundary.Expansion.Supp.S
end
