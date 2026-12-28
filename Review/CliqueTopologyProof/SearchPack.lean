module

public import Review.CliqueMoreProof.CliqueRows
public import Review.CliqueMoreProof.CliqueSets
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Many small numbers in one number

`pack b s f` has the value `f i` in the field `i < 2^s` of `b` binary digits. The operations of the search
act on all fields at once. A set of points of a list has a code, and a function on such sets gives a
packed number. -/

noncomputable section
namespace CliqueTopology.Search

open Finset
open scoped Classical

/-! ## Packed numbers -/

def pack (b s : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range (2^s), f i * 2^(b*i)

variable {b s : ℕ} {f g : ℕ → ℕ}

lemma pack_zero : pack b 0 f = f 0 := by simp [pack]

lemma pack_succ : pack b (s+1) f = pack b s f + 2^(b*2^s) * pack b s (fun i => f (2^s+i)) := by
  unfold pack
  rw [CliqueMore.sum_two, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add, pow_add]; ring

lemma pack_congr (h : ∀ i < 2^s, f i = g i) : pack b s f = pack b s g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma pack_lt (h : ∀ i < 2^s, f i < 2^b) : pack b s f < 2^(b*2^s) := by
  induction s generalizing f with
  | zero => rw [pack_zero]; simpa using h 0 (by simp)
  | succ s ih =>
    rw [pack_succ]
    have h1 := ih (f := f) fun i hi => h i (hi.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self s)))
    have h2 := ih (f := fun i => f (2^s+i)) fun i hi => h _ (by rw [pow_succ]; omega)
    have h3 : 2^(b*2^(s+1)) = 2^(b*2^s) * 2^(b*2^s) := by rw [← pow_add]; congr 1; rw [pow_succ]; ring
    rw [h3]
    calc _ < 2^(b*2^s) + 2^(b*2^s) * pack b s (fun i => f (2^s+i)) := Nat.add_lt_add_right h1 _
      _ = 2^(b*2^s) * (pack b s (fun i => f (2^s+i)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2

lemma pack_land (hf : ∀ i < 2^s, f i < 2^b) (hg : ∀ i < 2^s, g i < 2^b) :
    Nat.land (pack b s f) (pack b s g) = pack b s (fun i => Nat.land (f i) (g i)) := by
  induction s generalizing f g with
  | zero => simp only [pack_zero]
  | succ s ih =>
    have low {f : ℕ → ℕ} (h : ∀ i < 2^(s+1), f i < 2^b) : ∀ i < 2^s, f i < 2^b := fun i hi =>
      h i (hi.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self s)))
    have high {f : ℕ → ℕ} (h : ∀ i < 2^(s+1), f i < 2^b) : ∀ i < 2^s, f (2^s+i) < 2^b := fun i hi =>
      h _ (by rw [pow_succ]; omega)
    rw [pack_succ, pack_succ, pack_succ, ← ih (low hf) (low hg), ← ih (high hf) (high hg)]
    exact CliqueMore.land_split (pack_lt (low hf)) (pack_lt (low hg))

lemma pack_add : pack b s f + pack b s g = pack b s (fun i => f i + g i) := by
  unfold pack; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (add_mul _ _ _).symm

lemma pack_sub (h : ∀ i < 2^s, g i ≤ f i) : pack b s f - pack b s g = pack b s (fun i => f i - g i) := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [pack_add]
  exact pack_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm

lemma pack_mul (K : ℕ) : K * pack b s f = pack b s (fun i => K * f i) := by
  unfold pack; rw [mul_sum]; exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

lemma pack_shift {j : ℕ} (h : ∀ i < 2^s, 2^j ∣ f i) :
    Nat.shiftRight (pack b s f) j = pack b s (fun i => f i / 2^j) := by
  change pack b s f >>> j = _
  rw [Nat.shiftRight_eq_div_pow]
  refine Nat.div_eq_of_eq_mul_right (Nat.two_pow_pos j) ?_
  rw [pack_mul]
  exact pack_congr fun i hi => (Nat.mul_div_cancel' (h i hi)).symm

lemma pack_mod (h : ∑ i ∈ range (2^s), f i < 2^b-1) :
    Nat.mod (pack b s f) (2^b-1) = ∑ i ∈ range (2^s), f i := by
  have hb : 2^b ≡ 1 [MOD 2^b-1] := by
    have := Nat.two_pow_pos b
    exact ((Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl).symm
  have h1 : pack b s f ≡ ∑ i ∈ range (2^s), f i [MOD 2^b-1] := by
    unfold pack Nat.ModEq
    rw [sum_nat_mod, sum_nat_mod (range (2^s)) _ f]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have h2 := (hb.pow i).mul_left (f i)
    rwa [one_pow, mul_one, ← pow_mul] at h2
  have h3 : pack b s f % (2^b-1) = _ := h1
  rw [Nat.mod_eq_of_lt h] at h3
  exact h3

/-! ## Codes of sets -/

variable {α : Type*}

/-- The code of a set: the point with `k` points after it in the list has the weight `2^k`. -/
def code : List α → Finset α → ℕ
  | [], _ => 0
  | x :: l, S => code l S + if x ∈ S then 2^l.length else 0

/-- The set of points with a code. -/
def sub : List α → ℕ → Finset α
  | [], _ => ∅
  | x :: l, i => if i.testBit l.length then insert x (sub l i) else sub l i

variable {l : List α} {S S' : Finset α} {x : α}

lemma code_lt : code l S < 2^l.length := by
  induction l with
  | nil => simp [code]
  | cons x l ih =>
    rw [List.length_cons, pow_succ, code]
    split_ifs <;> omega

lemma sub_congr {i j : ℕ} : ∀ {l : List α}, (∀ k < l.length, i.testBit k = j.testBit k) → sub l i = sub l j
  | [], _ => rfl
  | x :: l, h => by
    rw [sub, sub, h _ (by simp), sub_congr fun k hk => h k (by rw [List.length_cons]; omega)]

lemma sub_low {i : ℕ} (hi : i < 2^l.length) : sub (x :: l) i = sub l i := by
  rw [sub, Nat.testBit_lt_two_pow hi]; simp

lemma sub_high {i : ℕ} (hi : i < 2^l.length) : sub (x :: l) (2^l.length + i) = insert x (sub l i) := by
  rw [sub, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
  simp only [Bool.not_false, ite_true]
  rw [sub_congr fun k hk => Nat.testBit_two_pow_add_gt hk i]

lemma sub_sub (l : List α) (i : ℕ) : sub l i ⊆ l.toFinset := by
  induction l with
  | nil => simp [sub]
  | cons x l ih =>
    rw [sub, List.toFinset_cons]
    split_ifs
    · exact insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)

lemma sum_sub {M : Type*} [AddCommMonoid M] (h : l.Nodup) (g : Finset α → M) :
    ∑ i ∈ range (2^l.length), g (sub l i) = ∑ S ∈ l.toFinset.powerset, g S := by
  induction l generalizing g with
  | nil => rw [List.length_nil, pow_zero, sum_range_one]; simp [sub]
  | cons x l ih =>
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, sum_powerset_insert (by simpa using hx), ← ih h, ← ih h, List.length_cons,
      pow_succ, mul_two, sum_range_add]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [sub_low (mem_range.mp hi)]
    · exact sum_congr rfl fun i hi => by rw [sub_high (mem_range.mp hi)]

lemma code_congr (h : ∀ p ∈ l, p ∈ S ↔ p ∈ S') : code l S = code l S' := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [code, code, ih fun p hp => h p (List.mem_cons_of_mem _ hp)]
    simp only [h x List.mem_cons_self]

lemma sub_code (h : l.Nodup) (hS : S ⊆ l.toFinset) : sub l (code l S) = S := by
  induction l generalizing S with
  | nil => simpa [sub, eq_comm] using hS
  | cons x l ih =>
    obtain ⟨hx, h⟩ := List.nodup_cons.mp h
    have hx' : x ∉ l.toFinset := by simpa using hx
    rw [List.toFinset_cons] at hS
    by_cases hxS : x ∈ S
    · rw [code, ite_eq_left hxS, add_comm, sub_high code_lt]
      have h1 : code l S = code l (S.erase x) := code_congr fun p hp => by
        rw [mem_erase]; exact ⟨fun h => ⟨fun e => hx (e ▸ hp), h⟩, fun h => h.2⟩
      rw [h1, ih h, insert_erase hxS]
      exact fun p hp => (mem_insert.mp (hS (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
    · rw [code, ite_eq_right hxS, add_zero, sub_low code_lt, ih h]
      exact fun p hp => (mem_insert.mp (hS hp)).resolve_left fun e => hxS (e ▸ hp)

lemma code_land (l : List α) (S S' : Finset α) : Nat.land (code l S) (code l S') = code l (S ∩ S') := by
  induction l with
  | nil => exact Nat.zero_and 0
  | cons x l ih =>
    have e (T : Finset α) : code (x :: l) T = code l T + 2^l.length * (if x ∈ T then 1 else 0) := by
      rw [code]; split_ifs <;> simp
    rw [e, e, e, ← ih]
    refine (CliqueMore.land_split code_lt code_lt).trans ?_
    congr 2
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ S' <;> simp [h1, h2]

lemma code_split (l : List α) (S S' : Finset α) : code l S = code l (S ∩ S') + code l (S \ S') := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [code, code, code, ih]
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ S' <;> simp [h1, h2] <;> ring

lemma code_diff (l : List α) (S S' : Finset α) : Nat.sub (code l S) (Nat.land (code l S') (code l S)) = code l (S \ S') := by
  rw [code_land, inter_comm]
  exact Nat.sub_eq_of_eq_add ((code_split l S S').trans (add_comm _ _))

lemma code_all : ∀ {l : List α}, (∀ p ∈ l, p ∈ S) → code l S = 2^l.length - 1
  | [], _ => rfl
  | x :: l, h => by
    rw [code, code_all fun p hp => h p (List.mem_cons_of_mem _ hp), ite_eq_left (h x List.mem_cons_self),
      List.length_cons, pow_succ]
    have := Nat.two_pow_pos l.length
    omega

lemma code_zero : code l S = 0 ↔ ∀ p ∈ l, p ∉ S := by
  induction l with
  | nil => simp [code]
  | cons x l ih =>
    rw [code, Nat.add_eq_zero_iff, ih]
    by_cases h : x ∈ S <;> simp [h]

lemma code_inj (h : l.Nodup) (hS : S ⊆ l.toFinset) (hS' : S' ⊆ l.toFinset) (e : code l S = code l S') : S = S' := by
  rw [← sub_code h hS, e, sub_code h hS']

lemma sub_card (hS : S ⊆ l.toFinset) (hx : x ∉ l) : #(insert x S) = #S + 1 :=
  card_insert_of_notMem fun h' => hx (by simpa using hS h')

/-! ## Functions on sets of points -/

/-- A function on the sets of points of a list, packed. -/
def pk (b : ℕ) (l : List α) (g : Finset α → ℕ) : ℕ := pack b l.length (fun i => g (sub l i))

variable {F : ℕ} {g g' : Finset α → ℕ}

lemma pk_nil : pk b [] g = g ∅ := pack_zero

lemma pk_congr (h : ∀ S ⊆ l.toFinset, g S = g' S) : pk b l g = pk b l g' :=
  pack_congr fun i _ => h _ (sub_sub l i)

lemma pk_cons : pk b (x :: l) g = pk b l g + 2^(b*2^l.length) * pk b l (fun S => g (insert x S)) := by
  unfold pk
  rw [List.length_cons, pack_succ]
  congr 1
  · exact pack_congr fun i hi => by rw [sub_low hi]
  · congr 1; exact pack_congr fun i hi => by rw [sub_high hi]

lemma pk_land (hg : ∀ S ⊆ l.toFinset, g S < 2^b) (hg' : ∀ S ⊆ l.toFinset, g' S < 2^b) :
    Nat.land (pk b l g) (pk b l g') = pk b l (fun S => Nat.land (g S) (g' S)) :=
  pack_land (fun i _ => hg _ (sub_sub l i)) fun i _ => hg' _ (sub_sub l i)

lemma pk_add : pk b l g + pk b l g' = pk b l (fun S => g S + g' S) := pack_add

lemma pk_sub (h : ∀ S ⊆ l.toFinset, g' S ≤ g S) : Nat.sub (pk b l g) (pk b l g') = pk b l (fun S => g S - g' S) :=
  pack_sub fun i _ => h _ (sub_sub l i)

lemma pk_mul (K : ℕ) : K * pk b l g = pk b l (fun S => K * g S) := pack_mul K

lemma pk_shift {j : ℕ} (h : ∀ S ⊆ l.toFinset, 2^j ∣ g S) :
    Nat.shiftRight (pk b l g) j = pk b l (fun S => g S / 2^j) := pack_shift fun i _ => h _ (sub_sub l i)

lemma pk_mod (h : l.Nodup) (hg : ∑ S ∈ l.toFinset.powerset, g S < 2^b-1) :
    Nat.mod (pk b l g) (2^b-1) = ∑ S ∈ l.toFinset.powerset, g S := by
  rw [← sum_sub h g] at hg ⊢
  exact pack_mod hg

end CliqueTopology.Search
