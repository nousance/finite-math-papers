module

public import Review.BinaryProductProof.Slab

@[expose] public section

/-!
# Column types on one face of a parallel pair

On the augmented column space, restriction to either face has a
one-dimensional kernel. Thus vanishing on one side forces constancy
on the other. If two sign columns agree on one face and differ on the
other, the same argument applied to their sum forces one of them
to be constant throughout the table.
-/

noncomputable section
namespace SignProjection.Slab

open Finset Module
open scoped Classical

variable {I J : Type}

private abbrev ambient (M : Matrix I J ℝ) :=
  Submodule.span ℝ (Set.range (augment M).col)

private lemma col_mem (M : Matrix I J ℝ) (j : J) : M.col j ∈ ambient M :=
  Submodule.subset_span ⟨some j,rfl⟩

private lemma one_mem (M : Matrix I J ℝ) : (1 : I → ℝ) ∈ ambient M :=
  Submodule.subset_span ⟨none,rfl⟩

variable [Fintype I] {M : Matrix I J ℝ} {P : Finset J} {d : ℕ}

omit [Fintype I] in
private lemma sides (T : Table M P d) (j : J) (b : Bool) (i : I) :
    M i j = turn b 1 ∨ M i j = turn (!b) 1 := by
  cases b
  · exact T.signs i j
  · exact (T.signs i j).symm

/-- The column defining the faces, shifted to vanish on the chosen
face, spans the kernel of restriction. -/
private lemma opposite_constant (T : Table M P d) {j : J} (hj : j ∈ P) (b : Bool)
    {x : I → ℝ} (hx : x ∈ ambient M) (zero : ∀ i : Side M j b, x i.val = 0) :
    ∃ c : ℝ, ∀ i : Side M j (!b), x i.val = c := by
  let L : ambient M →ₗ[ℝ] (Side M j b → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).domRestrict (ambient M)
  have sub : Submodule.span ℝ (Set.range (face M j b).col) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨⟨M.col k,col_mem M k⟩,rfl⟩
  have cap : finrank ℝ (LinearMap.ker L) ≤ 1 := by
    have lo := Submodule.finrank_mono sub
    rw [Matrix.finrank_span_range_col,T.faces j hj b] at lo
    have null := L.finrank_range_add_finrank_ker
    rw [show finrank ℝ (ambient M) = d+1 from
      (augment M).finrank_span_range_col.trans T.rank] at null
    omega
  let v : ambient M := ⟨M.col j - turn b 1 • (1 : I → ℝ),
    (ambient M).sub_mem (col_mem M j) ((ambient M).smul_mem _ (one_mem M))⟩
  have val (i : I) : v.val i = M i j - turn b 1 := by
    change M i j - turn b 1 * 1 = _
    rw [mul_one]
  have mem : v ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    funext i
    change v.val i.val = 0
    rw [val,i.property,sub_self]
  have nz : v ≠ 0 := by
    obtain ⟨i⟩ := T.both j (!b)
    intro e
    have h : v.val i.val = 0 := congrArg (fun u : ambient M => u.val i.val) e
    rw [val,i.property] at h
    cases b <;> norm_num [turn] at h
  have ker : Submodule.span ℝ {v} = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mem))
      (by rw [finrank_span_singleton nz]; exact cap)
  have mx : (⟨x,hx⟩ : ambient M) ∈ Submodule.span ℝ {v} := by
    rw [ker,LinearMap.mem_ker]
    exact funext zero
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mx
  refine ⟨a*(turn (!b) 1 - turn b 1),fun i => ?_⟩
  have e : a * v.val i.val = x i.val := congrArg (fun u : ambient M => u.val i.val) ha
  rw [val,i.property] at e
  exact e.symm

omit [Fintype I] in
private lemma varies (T : Table M P d) (k : J) (s : Bool) (c : ℝ) :
    ¬ ∀ i, turn s (M i k) = c := by
  intro h
  obtain ⟨i⟩ := T.both k false
  obtain ⟨l⟩ := T.both k true
  have e := (h i.val).trans (h l.val).symm
  rw [i.property,l.property] at e
  cases s <;> norm_num [turn] at e

/-- Orient the columns to agree on the first face. If their difference
is nonzero on the opposite face, there they must be negatives. Hence
their sum is constant on the first face by the reverse restriction. -/
private lemma agree_global (T : Table M P d) {j : J} (hj : j ∈ P) (b : Bool)
    (k l : J) (s : Bool) (agree : ∀ i : Side M j b, M i.val k = turn s (M i.val l)) :
    ∀ i, M i k = turn s (M i l) := by
  let f := M.col k
  let g := fun i => turn s (M i l)
  have hf : f ∈ ambient M := col_mem _ _
  have hg : g ∈ ambient M := by
    unfold g
    cases s
    · exact col_mem _ _
    · exact (ambient M).neg_mem (col_mem _ _)
  obtain ⟨c,hc⟩ := opposite_constant T hj b ((ambient M).sub_mem hf hg)
    (fun i => sub_eq_zero.mpr (agree i))
  by_cases zero : c = 0
  · intro i
    rcases sides T j b i with hi|hi
    · exact agree ⟨i,hi⟩
    · exact sub_eq_zero.mp ((hc ⟨i,hi⟩).trans zero)
  have opp (i : Side M j (!b)) : f i.val = -g i.val := by
    apply sign_neg_of_ne (T.signs i.val k) (Labels.turn_sign s (T.signs i.val l))
    exact fun e => zero ((hc i).symm.trans (sub_eq_zero.mpr e))
  obtain ⟨a,ha⟩ := opposite_constant T hj (!b) ((ambient M).add_mem hf hg)
    (fun i => by rw [Pi.add_apply,opp i,neg_add_cancel])
  rw [Bool.not_not] at ha
  have first (i : Side M j b) : f i.val = a/2 ∧ g i.val = a/2 := by
    have e : f i.val = g i.val := agree i
    have sum : f i.val + g i.val = a := ha i
    constructor <;> linarith only [sum,e]
  have second (i : Side M j (!b)) : f i.val = c/2 ∧ g i.val = -(c/2) := by
    have diff : f i.val - g i.val = c := hc i
    constructor <;> linarith only [diff,opp i]
  obtain ⟨u⟩ := T.both j b
  obtain ⟨v⟩ := T.both j (!b)
  have sa : IsSign (a/2) := by rw [← (first u).1]; exact T.signs _ _
  have sc : IsSign (c/2) := by rw [← (second v).1]; exact T.signs _ _
  exfalso
  rcases sa.eq_or_neg sc with e|e
  · apply varies T k false (a/2)
    intro i
    rcases sides T j b i with hi|hi
    · exact (first ⟨i,hi⟩).1
    · exact (second ⟨i,hi⟩).1.trans e.symm
  · apply varies T l s (a/2)
    intro i
    rcases sides T j b i with hi|hi
    · exact (first ⟨i,hi⟩).2
    · exact (second ⟨i,hi⟩).2.trans e.symm

/-- Restriction to either face of a parallel pair preserves the distinct
projective column types. -/
lemma Table.projected (T : Table M P d) {j : J} (hj : j ∈ P) (b : Bool) :
    Reduced (face M j b).col :=
  ⟨fun k l h => T.cols.1 k l (agree_global T hj b k l false h),
    fun k l h => T.cols.2 k l (agree_global T hj b k l true h)⟩

end SignProjection.Slab
end
