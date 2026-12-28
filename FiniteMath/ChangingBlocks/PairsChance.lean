module

public import FiniteMath.ChangingBlocks.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# What a report does not see, and a pair of mixtures from it

A renaming of the slots of a block changes no report with this block. A report with a
pooled block depends only on the probabilities outside the block and on the total.

The last theorem turns this into two mixtures: if every block has a change of the points
that turns even points into odd ones and is not seen by the reports with this block, then
the even and the odd points have the same reports.
-/

open Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-! ## Renaming slots inside the block -/

omit [Fintype ι] in
/-- Counts after the slots are renamed. -/
theorem count_perm {n : ℕ} (τ : Equiv.Perm ι) (y : Fin n → ι) (i : ι) :
    count (fun j => τ (y j)) i = count y (τ.symm i) := by
  unfold count
  congr 1
  exact Finset.filter_congr fun j _ => τ.eq_symm_apply.symm

omit [Fintype ι] in
theorem symm_fixes {B : Finset ι} {τ : Equiv.Perm ι} (fix : ∀ i ∉ B, τ i = i) :
    ∀ i ∉ B, τ.symm i = i := fun i hi => by rw [Equiv.symm_apply_eq, fix i hi]

omit [Fintype ι] in
/-- Results of the trials look the same after a renaming inside the lost block. -/
theorem lost_perm {B : Finset ι} {τ : Equiv.Perm ι} (fix : ∀ i ∉ B, τ i = i) (n : ℕ)
    (x y : Fin n → ι) (h : lost B n x y) : lost B n x fun j => τ (y j) := by
  obtain ⟨σ, hσ, e⟩ := h
  refine ⟨τ.symm.trans σ, fun i hi => ?_, fun i => ?_⟩
  · rw [Equiv.trans_apply, symm_fixes fix i hi, hσ i hi]
  · rw [count_perm, Equiv.trans_apply, e]

omit [Fintype ι] in
/-- The same for a pooled block. -/
theorem pooled_perm {B : Finset ι} {τ : Equiv.Perm ι} (fix : ∀ i ∉ B, τ i = i) (n : ℕ)
    (x y : Fin n → ι) (h : pooled B n x y) : pooled B n x fun j => τ (y j) := fun i hi => by
  rw [count_perm, symm_fixes fix i hi, h i hi]

/-- If renaming by τ and back does not change how results look, then renaming the slot
probabilities does not change the chance of a report. -/
theorem chance_perm {R : Kind ι} {B : Finset ι} {τ : Equiv.Perm ι} {n : ℕ} {x : Fin n → ι}
    (there : ∀ y, R B n x y → R B n x fun j => τ (y j))
    (back : ∀ y, R B n x y → R B n x fun j => τ.symm (y j)) (p : ι → ℝ) :
    chance R B x (fun i => p (τ i)) = chance R B x p := by
  unfold chance
  refine Finset.sum_nbij' (fun y j => τ (y j)) (fun y j => τ.symm (y j)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr ⟨mem_univ _, there y (Finset.mem_filter.mp hy).2⟩
  · intro y hy
    exact Finset.mem_filter.mpr ⟨mem_univ _, back y (Finset.mem_filter.mp hy).2⟩
  · intro y _; simp
  · intro y _; simp
  · intro y _; rfl

theorem chance_lost_perm {B : Finset ι} {τ : Equiv.Perm ι} (fix : ∀ i ∉ B, τ i = i) {n : ℕ}
    (x : Fin n → ι) (p : ι → ℝ) :
    chance lost B x (fun i => p (τ i)) = chance lost B x p :=
  chance_perm (lost_perm fix n x) (lost_perm (symm_fixes fix) n x) p

theorem chance_pooled_perm {B : Finset ι} {τ : Equiv.Perm ι} (fix : ∀ i ∉ B, τ i = i) {n : ℕ}
    (x : Fin n → ι) (p : ι → ℝ) :
    chance pooled B x (fun i => p (τ i)) = chance pooled B x p :=
  chance_perm (pooled_perm fix n x) (pooled_perm (symm_fixes fix) n x) p

/-! ## Pooled blocks -/

/-- The slot as a report with B pooled shows it: `none` for all slots of B. -/
noncomputable def seen (B : Finset ι) (k : ι) : Option ι := if k ∈ B then none else some k

omit [Fintype ι] in
theorem seen_eq_some {B : Finset ι} {i : ι} (hi : i ∉ B) (k : ι) :
    seen B k = some i ↔ k = i := by
  unfold seen
  split_ifs with h
  · simp only [false_iff]
    rintro rfl
    exact hi h
  · exact Option.some_inj

omit [Fintype ι] in
/-- Results that are seen alike have the same counts outside B. -/
theorem count_seen {B : Finset ι} {n : ℕ} {y z : Fin n → ι}
    (h : ∀ j, seen B (y j) = seen B (z j)) {i : ι} (hi : i ∉ B) : count y i = count z i := by
  unfold count
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  rw [← seen_eq_some hi, ← seen_eq_some hi, h j]

/-- The total probability of the slots that are seen as o depends only on the
probabilities outside B and on the total. -/
theorem sum_seen {B : Finset ι} {p q : ι → ℝ} (out : ∀ i ∉ B, p i = q i)
    (sums : ∑ i, p i = ∑ i, q i) (o : Option ι) :
    ∑ k with seen B k = o, p k = ∑ k with seen B k = o, q k := by
  cases o with
  | none =>
    have e : (univ.filter fun k => seen B k = none) = B := by
      ext k
      simp [seen]
    rw [e]
    have hp := Finset.sum_add_sum_compl B p
    have hq := Finset.sum_add_sum_compl B q
    have := Finset.sum_congr (rfl : Bᶜ = Bᶜ) fun i hi => out i (Finset.mem_compl.mp hi)
    linarith
  | some i =>
    refine Finset.sum_congr rfl fun k hk => out k fun hB => ?_
    have := (Finset.mem_filter.mp hk).2
    simp [seen, hB] at this

/-- A report with B pooled depends only on the probabilities outside B and the total. -/
theorem chance_pooled_congr {B : Finset ι} {p q : ι → ℝ} (out : ∀ i ∉ B, p i = q i)
    (sums : ∑ i, p i = ∑ i, q i) {n : ℕ} (x : Fin n → ι) :
    chance pooled B x p = chance pooled B x q := by
  unfold chance
  rw [← Finset.sum_fiberwise _ (fun (y : Fin n → ι) j => seen B (y j)),
    ← Finset.sum_fiberwise _ (fun (y : Fin n → ι) j => seen B (y j))]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : ∃ z : Fin n → ι, pooled B n x z ∧ (fun j => seen B (z j)) = c
  · -- the results seen as c are a product, so the sum is a product of sums
    obtain ⟨z, hz, rfl⟩ := h
    have e : ((univ.filter fun y : Fin n → ι => pooled B n x y).filter
        fun y => (fun j => seen B (y j)) = fun j => seen B (z j)) =
        Fintype.piFinset fun j => univ.filter fun k => seen B k = seen B (z j) := by
      ext y
      simp only [Finset.mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
      exact ⟨fun h => h.2, fun h => ⟨fun i hi => (hz i hi).trans (count_seen h hi).symm, h⟩⟩
    rw [e, ← Finset.prod_univ_sum _ fun _ k => p k, ← Finset.prod_univ_sum _ fun _ k => q k]
    exact Finset.prod_congr rfl fun j _ => sum_seen out sums _
  · have none : ∀ y ∈ (univ.filter fun y : Fin n → ι => pooled B n x y).filter
        fun y => (fun j => seen B (y j)) = c, False := fun y hy => by
      obtain ⟨hy, e⟩ := Finset.mem_filter.mp hy
      exact h ⟨y, (Finset.mem_filter.mp hy).2, e⟩
    rw [Finset.sum_eq_zero fun y hy => (none y hy).elim,
      Finset.sum_eq_zero fun y hy => (none y hy).elim]

/-! ## Even and odd points -/

/-- Let the 2N points q a, for a in G, be even or odd. Suppose that for every block in O
some involution t of G exchanges even and odd and does not change the reports of the
kinds in K. Then the N even points and the N odd points have the same reports. -/
theorem exists_pair {α : Type*} (G : Finset α) (even : α → Prop) (q : α → ι → ℝ)
    (inj : Set.InjOn q G) (mem : ∀ a ∈ G, q a ∈ simplex ι) {O : Set (Finset ι)}
    (ne : O.Nonempty) (K : Set (Kind ι))
    (turn : ∀ B ∈ O, ∃ t : α → α, ∀ a ∈ G, t a ∈ G ∧ t (t a) = a ∧ (even (t a) ↔ ¬ even a) ∧
      ∀ R ∈ K, ∀ (n : ℕ) (x : Fin n → ι), chance R B x (q (t a)) = chance R B x (q a))
    {N : ℕ} (hN : G.card = 2 * N) :
    ∃ p r : Fin N → ι → ℝ, (∀ i, p i ∈ simplex ι) ∧ (∀ i, r i ∈ simplex ι) ∧
      p.Injective ∧ r.Injective ∧ (∀ i j, p i ≠ r j) ∧
      ∀ B ∈ O, ∀ R ∈ K, ∀ (n : ℕ) (x : Fin n → ι),
        ∑ i, chance R B x (p i) = ∑ i, chance R B x (r i) := by
  -- t maps the even elements one to one to the odd ones
  have maps : ∀ B ∈ O, ∃ t : α → α,
      (∀ a ∈ G.filter even, t a ∈ G.filter fun a => ¬ even a) ∧
      (∀ a ∈ G.filter fun a => ¬ even a, t a ∈ G.filter even) ∧ (∀ a ∈ G, t (t a) = a) ∧
      ∀ a ∈ G, ∀ R ∈ K, ∀ (n : ℕ) (x : Fin n → ι),
        chance R B x (q (t a)) = chance R B x (q a) := by
    intro B hB
    obtain ⟨t, ht⟩ := turn B hB
    refine ⟨t, fun a ha => ?_, fun a ha => ?_, fun a ha => (ht a ha).2.1,
      fun a ha => (ht a ha).2.2.2⟩
    · obtain ⟨hG, he⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(ht a hG).1, fun h => (ht a hG).2.2.1.mp h he⟩
    · obtain ⟨hG, he⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(ht a hG).1, (ht a hG).2.2.1.mpr he⟩
  have half : (G.filter even).card = (G.filter fun a => ¬ even a).card := by
    obtain ⟨B, hB⟩ := ne
    obtain ⟨t, there, back, inv, _⟩ := maps B hB
    exact Finset.card_nbij' t t there back (fun a ha => inv a (Finset.mem_filter.mp ha).1)
      fun a ha => inv a (Finset.mem_filter.mp ha).1
  have total := Finset.card_filter_add_card_filter_not (s := G) even
  have cE : (G.filter even).card = N := by omega
  have cD : (G.filter fun a => ¬ even a).card = N := by omega
  let e := ((G.filter even).equivFinOfCardEq cE).symm
  let d := ((G.filter fun a => ¬ even a).equivFinOfCardEq cD).symm
  have he : ∀ i, (e i : α) ∈ G ∧ even (e i) := fun i => Finset.mem_filter.mp (e i).2
  have hd : ∀ i, (d i : α) ∈ G ∧ ¬ even (d i) := fun i => Finset.mem_filter.mp (d i).2
  refine ⟨fun i => q (e i), fun i => q (d i), fun i => mem _ (he i).1, fun i => mem _ (hd i).1,
    fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun B hB R hR n x => ?_⟩
  · exact e.injective (Subtype.ext (inj (he i).1 (he j).1 h))
  · exact d.injective (Subtype.ext (inj (hd i).1 (hd j).1 h))
  · exact (hd j).2 (inj (he i).1 (hd j).1 h ▸ (he i).2)
  · rw [e.sum_comp (fun a => chance R B x (q a)), d.sum_comp (fun a => chance R B x (q a)),
      Finset.sum_coe_sort _ (fun a => chance R B x (q a)),
      Finset.sum_coe_sort _ (fun a => chance R B x (q a))]
    obtain ⟨t, there, back, inv, same⟩ := maps B hB
    exact Finset.sum_nbij' t t there back (fun a ha => inv a (Finset.mem_filter.mp ha).1)
      (fun a ha => inv a (Finset.mem_filter.mp ha).1)
      fun a ha => (same a (Finset.mem_filter.mp ha).1 R hR n x).symm

end ChangingBlocks
