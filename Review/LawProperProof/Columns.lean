module

public import Review.LawProperProof.Shapes
public import FiniteMath.FiniteLaw.Moving.Moments

/-! The probability that one column satisfies a pattern is a product over the
free and the zero indices. Summing its `n`th power over all patterns gives the
explicit sum over block sizes. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Finset Matrix JSS.Moving
open scoped Classical

variable {α : Type} [LinearOrder α] [Fintype α]
variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {a : ι → F} {w : ι → ℝ} {k n : ℕ}

abbrev Row (α : Type) (a : ι → F) := α → Mark α (ratios a)

/-- A vector satisfies a pattern. -/
def Sat (f : Row α a) (y : α → F) : Prop :=
  ∀ i, (f i = some none → y i = 0) ∧ ∀ r g, f i = some (some (r,g)) → y i = (g:F) * y r

def colMass (a : ι → F) (w : ι → ℝ) (f : Row α a) : ℝ :=
  ∑ x : α → ι, if Sat f (fun i => a (x i)) then ∏ i, w (x i) else 0

/-- The probability that a block has the prescribed multipliers. -/
def blockMass (a : ι → F) (w : ι → ℝ) (h : α → Option (ratios a)) : ℝ :=
  ∑ x, w x * ∏ l, (h l).elim 1 (fun g => atom a w ((g:F) * a x))

private def free (f : Row α a) (i : α) : Prop := f i = none

private def cond (f : Row α a) (y : {i // free f i} → ι) (i : α) (z : ι) : Prop :=
  match f i with
  | none => True
  | some none => a z = 0
  | some (some (r,g)) => ∃ h : free f r, a z = (g:F) * a (y ⟨r,h⟩)

private theorem cond_sum {f : Row α a} (hf : Admissible univ f) (y : {i // free f i} → ι)
    (i : α) (hi : ¬free f i) :
    (∑ z, if cond f y i z then w z else 0) =
      (if f i = some none then atom a w 0 else 1) *
        ∏ r : {i // free f i}, (copies f r.val i).elim 1 (fun g => atom a w ((g:F) * a (y r))) := by
  rcases h : f i with _ | _ | ⟨r,g⟩
  · exact (hi h).elim
  · have hc (r : α) : copies f r i = none := by simp [copies,h]
    simp [cond,h,hc,atom]
  · have hr : free f r := (hf.2 i r g h).2.2
    have hc : ∀ s : {i // free f i}, s ≠ ⟨r,hr⟩ → copies f s.val i = none := by
      intro s hs
      have : r ≠ s.val := fun e => hs (Subtype.ext e.symm)
      simp [copies,h,this]
    rw [ite_eq_right (by simp),one_mul,prod_eq_single_of_mem ⟨r,hr⟩ (mem_univ _)
      (fun s _ hs => by rw [hc s hs]; rfl),show copies f r i = some g from copies_eq_some.mpr h]
    simp only [cond,h,Option.elim,atom]
    apply sum_congr rfl
    intro z _
    congr 1
    exact propext ⟨fun ⟨_,e⟩ => e,fun e => ⟨hr,e⟩⟩

theorem colMass_eq {f : Row α a} (hf : Admissible univ f) :
    colMass a w f = ∏ i, factor (atom a w 0) (blockMass a w) f i := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => free f i) (fun _ => ι)
  have split : colMass a w f = ∑ p : ({i // free f i} → ι) × ({i // ¬free f i} → ι),
      (∏ i, w (p.1 i)) * ∏ i, if cond f p.1 i.val (p.2 i) then w (p.2 i) else 0 := by
    apply Fintype.sum_equiv e
    intro x
    have hsat : Sat f (fun i => a (x i)) ↔ ∀ i : {i // ¬free f i}, cond f (e x).1 i.val ((e x).2 i) := by
      constructor
      · intro h i
        obtain ⟨h1,h2⟩ := h i.val
        change cond f (fun j => x j.val) i.val (x i.val)
        rcases hi : f i.val with _ | _ | ⟨r,g⟩
        · simp [cond,hi]
        · simpa [cond,hi] using h1 hi
        · have hr : free f r := (hf.2 i.val r g hi).2.2
          simpa [cond,hi,hr] using h2 r g hi
      · intro h i
        by_cases hi : free f i
        · have : f i = none := hi
          exact ⟨fun h => by simp [this] at h,fun r g h => by simp [this] at h⟩
        have h' : cond f (fun j => x j.val) i (x i) := h ⟨i,hi⟩
        refine ⟨fun h0 => by simpa [cond,h0] using h',fun r g hr => ?_⟩
        simp only [cond,hr] at h'
        exact h'.2
    rw [Fintype.prod_ite_zero]
    simp only [hsat]
    split
    · exact (Fintype.prod_subtype_mul_prod_subtype (fun i => free f i) (fun i => w (x i))).symm
    · rw [mul_zero]
  rw [split,Fintype.sum_prod_type]
  have inner (y : {i // free f i} → ι) :
      (∑ z : {i // ¬free f i} → ι, (∏ i, w (y i)) *
        ∏ i, if cond f y i.val (z i) then w (z i) else 0) =
      (∏ i : {i // ¬free f i}, if f i.val = some none then atom a w 0 else 1) *
        ∏ r : {i // free f i}, w (y r) *
          ∏ l, (copies f r.val l).elim 1 (fun g => atom a w ((g:F) * a (y r))) := by
    rw [← mul_sum,← Fintype.prod_sum (fun (i : {i // ¬free f i}) z => if cond f y i.val z then w z else 0)]
    simp_rw [fun i : {i // ¬free f i} => cond_sum (w := w) hf y i.val i.property]
    rw [prod_mul_distrib,prod_mul_distrib]
    have hall : (∏ i : {i // ¬free f i}, ∏ r : {i // free f i},
        (copies f r.val i.val).elim 1 (fun g => atom a w ((g:F) * a (y r)))) =
        ∏ i, ∏ r : {i // free f i}, (copies f r.val i).elim 1 (fun g => atom a w ((g:F) * a (y r))) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => free f i)
        (fun i => ∏ r : {i // free f i}, (copies f r.val i).elim 1 (fun g => atom a w ((g:F) * a (y r))))]
      rw [prod_eq_one (s := (univ : Finset {i // free f i})),one_mul]
      intro i _
      apply prod_eq_one
      intro r _
      have h : f i.val = none := i.property
      simp [copies,h]
    rw [hall,prod_comm]
    ring
  simp_rw [inner]
  rw [← mul_sum,← Fintype.prod_sum (fun (r : {i // free f i}) z => w z *
    ∏ l, (copies f r.val l).elim 1 (fun g => atom a w ((g:F) * a z)))]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => free f i)
    (fun i => factor (atom a w 0) (blockMass a w) f i),mul_comm]
  congr 1
  · apply prod_congr rfl
    intro r _
    have h : f r.val = none := r.property
    simp only [factor,h]
    rfl
  · apply prod_congr rfl
    intro i _
    rcases h : f i.val with _ | _ | ⟨r,g⟩
    · exact (i.property h).elim
    · simp [factor,h]
    · simp [factor,h]

/-- The sum over the multipliers of a block with `j` copies. -/
def blockSum (a : ι → F) (w : ι → ℝ) (n j : ℕ) : ℝ := ∑ g : Fin j → ratios a, (pattern a w g)^n

theorem blockSum_support (J : Finset α) (n : ℕ) :
    ∑ h ∈ {h : α → Option (ratios a) | support h = J}, blockMass a w h ^ n = blockSum a w n #J := by
  unfold blockSum
  rw [← reindex a w (I := J) (Fintype.card_coe J) n]
  refine sum_bij' (fun h hh => fun i : J => (h i.val).get (by
      have : i.val ∈ support h := (mem_filter.mp hh).2.symm ▸ i.property
      exact Option.isSome_iff_ne_none.mpr (mem_support.mp this)))
    (fun g _ => fun i => if h : i ∈ J then some (g ⟨i,h⟩) else none) ?_ ?_ ?_ ?_ ?_
  · intro h hh; exact mem_univ _
  · intro g _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    ext i
    rw [mem_support]
    by_cases h : i ∈ J <;> simp [h]
  · intro h hh
    funext i
    have hs := (mem_filter.mp hh).2
    by_cases hi : i ∈ J
    · simp [hi]
    · rw [dite_eq_right hi]
      have : i ∉ support h := hs ▸ hi
      simpa [mem_support,eq_comm] using this
  · intro g _
    funext i
    simp
  · intro h hh
    have hs := (mem_filter.mp hh).2
    congr 1
    unfold blockMass pattern
    apply sum_congr rfl
    intro x _
    congr 1
    rw [← prod_subset (subset_univ J)]
    · rw [← prod_coe_sort J]
      apply prod_congr rfl
      intro i _
      have : i.val ∈ support h := hs.symm ▸ i.property
      obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp (mem_support.mp this)
      simp [hg]
    · intro i _ hi
      have : i ∉ support h := hs.symm ▸ hi
      have : h i = none := by simpa [mem_support] using this
      simp [this]

/-- The expected number of patterns with `k` marked rows. -/
theorem colMass_sum (hs : ∑ i, w i = 1) (n K k : ℕ) (hk : k ≤ K) :
    ∑ f ∈ patterns (α := α) (G := ratios a) univ k, colMass a w f ^ n =
      Count.total (blockSize K) (blockLoss K) (blockWeight K (atom a w 0 ^ n) (blockSum a w n))
        (Fintype.card α) k := by
  have h0 : blockSum a w n 0 = 1 := by
    unfold blockSum pattern
    simp [hs]
  rw [← card_univ,← weightSum_eq (α := α) (G := ratios a) (φ := fun h => blockMass a w h ^ n) h0
    (fun J => blockSum_support J n) K univ k hk]
  unfold weightSum
  apply sum_congr rfl
  intro f hf
  rw [colMass_eq (mem_patterns.mp hf).1,← prod_pow]
  apply prod_congr rfl
  intro i _
  unfold factor
  rcases f i with _ | _ | _ <;> simp

end JSS.Proper
