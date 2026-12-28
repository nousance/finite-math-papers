module

public import Review.CliqueCountProof.CliqueAddresses
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! # Addresses in a block of an order

No address contains another one, and a proper subset of an address misses clearly more weight. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

variable {ℓ t g : ℕ}

/-- The set `P` of a block: two parity points, the positions `1, …, ℓ-1` (where `i` stands for the
position `i + 1`), and `g` pairs of checks. -/
abbrev Names (ℓ g : ℕ) := Bool ⊕ Fin (ℓ-1) ⊕ Fin g × Bool

/-- The positions with digit zero in `r`. -/
def zeros (ℓ r : ℕ) : Finset (Fin (ℓ-1)) := univ.filter fun i => r.testBit (i.val+1) = false

/-- The address of `r`. -/
def address (ℓ g r : ℕ) : Finset (Names ℓ g) :=
  univ.filter fun x => match x with
    | .inl b => b = r.testBit 0
    | .inr (.inl i) => i ∈ zeros ℓ r
    | .inr (.inr (j, b)) => (#(zeros ℓ r)).testBit j = b

/-- The weight of a point of `P`. -/
def weight (t : ℕ) : Names ℓ g → ℕ
  | .inl b => if b then 2*t else 3*t
  | .inr (.inl i) => t*2^(i.val+1)
  | .inr (.inr _) => 2*t

theorem mem_parity {r : ℕ} {b : Bool} : .inl b ∈ address ℓ g r ↔ b = r.testBit 0 := by
  simp [address]

theorem mem_position {r : ℕ} {i : Fin (ℓ-1)} :
    .inr (.inl i) ∈ address ℓ g r ↔ r.testBit (i.val+1) = false := by
  simp [address, zeros]

theorem mem_check {r : ℕ} {j : Fin g} {b : Bool} :
    .inr (.inr (j, b)) ∈ address ℓ g r ↔ (#(zeros ℓ r)).testBit j = b := by
  simp [address]

/-- No address contains another one. -/
theorem address_apart (hℓ : 1 ≤ ℓ) (room : ℓ ≤ 2^g) {r r' : ℕ} (hr : r < 2^ℓ) (hr' : r' < 2^ℓ)
    (h : address ℓ g r ⊆ address ℓ g r') : r = r' := by
  have low (i : ℕ) : #(zeros ℓ i) < 2^g := by
    have := card_le_univ (zeros ℓ i)
    rw [Fintype.card_fin] at this
    omega
  have parity : r.testBit 0 = r'.testBit 0 := mem_parity.mp (h (mem_parity.mpr rfl))
  have number : #(zeros ℓ r) = #(zeros ℓ r') :=
    CliqueCounts.Addresses.same_digits (low _) (low _) fun j =>
      (mem_check.mp (h (mem_check.mpr rfl))).symm
  have sub : zeros ℓ r ⊆ zeros ℓ r' := by
    intro i hi
    have hit := h (mem_position.mpr (mem_filter.mp hi).2)
    exact mem_filter.mpr ⟨mem_univ _, mem_position.mp hit⟩
  have he := eq_of_subset_of_card_le sub number.ge
  refine CliqueCounts.Addresses.same_digits hr hr' fun i => ?_
  rcases i with ⟨_ | i, hi⟩
  · exact parity
  · have key : (⟨i, by omega⟩ : Fin (ℓ-1)) ∈ zeros ℓ r ↔ (⟨i, by omega⟩ : Fin (ℓ-1)) ∈ zeros ℓ r' := by
      rw [he]
    simp only [zeros, mem_filter, mem_univ, true_and] at key
    change r.testBit (i+1) = r'.testBit (i+1)
    cases h1 : r.testBit (i+1) <;> cases h2 : r'.testBit (i+1) <;> simp_all

/-- The missing weight of an address. -/
theorem missing_weight (hℓ : 1 ≤ ℓ) {r : ℕ} (hr : r < 2^ℓ) :
    ∑ p ∈ (address ℓ g r)ᶜ, weight t p = t*(r+2*g+2) := by
  have h0 : ∑ p ∈ (address ℓ g r)ᶜ, weight t p =
      ∑ p, if p ∈ address ℓ g r then 0 else weight t p := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ address ℓ g r)
      (fun p => if p ∈ address ℓ g r then 0 else weight t p),
      sum_eq_zero fun p hp => ite_eq_left (mem_filter.mp hp).2, zero_add]
    refine sum_congr (by ext; simp) fun p hp => (ite_eq_right (mem_filter.mp hp).2).symm
  have parity : (∑ b, if .inl b ∈ address ℓ g r then 0 else weight (ℓ := ℓ) (g := g) t (.inl b)) =
      2*t + t*(r%2) := by
    simp only [mem_parity, Fintype.sum_bool, weight, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
    omega
  have positions : (∑ i, if .inr (.inl i) ∈ address ℓ g r then 0 else
      weight (ℓ := ℓ) (g := g) t (.inr (.inl i))) = t*(2*(r/2)) := by
    have hv : r/2 < 2^(ℓ-1) := by
      have : 2^ℓ = 2^(ℓ-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hℓ]
      omega
    have hd := CliqueCounts.Addresses.digits (ℓ-1) (r/2) hv
    rw [← Fin.sum_univ_eq_sum_range (fun j => if (r/2).testBit j then 2^j else 0)] at hd
    conv_rhs => rw [← hd, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [mem_position, weight, Nat.testBit_succ]
    cases (r/2).testBit i.val
    · simp
    · simp [pow_succ, mul_comm]
  have checks : (∑ x : Fin g × Bool, if .inr (.inr x) ∈ address ℓ g r then 0 else
      weight (ℓ := ℓ) (g := g) t (.inr (.inr x))) = g*(2*t) := by
    rw [Fintype.sum_prod_type]
    have one (i : Fin g) : (∑ b, if .inr (.inr (i, b)) ∈ address ℓ g r then 0 else
        weight (ℓ := ℓ) (g := g) t (.inr (.inr (i, b)))) = 2*t := by
      rw [Fintype.sum_bool]
      cases h : (#(zeros ℓ r)).testBit i <;> simp [mem_check, weight, h]
    simp_rw [one]
    simp
  rw [h0, Fintype.sum_sum_type, Fintype.sum_sum_type, parity, positions, checks]
  have := Nat.mod_add_div r 2
  calc 2*t + t*(r%2) + (t*(2*(r/2)) + g*(2*t)) = t*((r%2 + 2*(r/2)) + 2*g + 2) := by ring
    _ = _ := by rw [this]

theorem weight_two_le (p : Names ℓ g) : 2*t ≤ weight t p := by
  rcases p with b | i | x
  · cases b <;> simp [weight]; omega
  · simp only [weight, pow_succ]
    have := Nat.two_pow_pos i.val
    calc 2*t = t*(1*2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
  · exact le_rfl

/-- The missing weight of a proper subset of an address. -/
theorem missing_proper (hℓ : 1 ≤ ℓ) {r : ℕ} (hr : r < 2^ℓ) {S : Finset (Names ℓ g)}
    (h : S ⊂ address ℓ g r) : t*(r+2*g+2) + 2*t ≤ ∑ p ∈ Sᶜ, weight t p := by
  obtain ⟨p, hp, hpS⟩ := exists_of_ssubset h
  have hn : p ∉ (address ℓ g r)ᶜ := fun h => mem_compl.mp h hp
  calc t*(r+2*g+2) + 2*t ≤ ∑ q ∈ insert p (address ℓ g r)ᶜ, weight t q := by
        rw [sum_insert hn, missing_weight hℓ hr, add_comm]
        exact Nat.add_le_add_right (weight_two_le p) _
    _ ≤ _ := by
        refine sum_le_sum_of_subset fun q hq => mem_compl.mpr fun hqS => ?_
        rcases mem_insert.mp hq with rfl | hq
        · exact hpS hqS
        · exact mem_compl.mp hq (h.1 hqS)

/-- The lemma on addresses, as in the paper. -/
theorem order_addresses (hℓ : 1 ≤ ℓ) (_ : 1 ≤ t) (room : ℓ ≤ 2^g) (r : Fin (2^ℓ)) :
    (∀ r' : Fin (2^ℓ), address ℓ g r ⊆ address ℓ g r' → r = r') ∧
    ∑ p ∈ (address ℓ g r)ᶜ, weight t p = t*(r.val+2*g+2) ∧
    ∀ S, S ⊂ address ℓ g r → t*(r.val+2*g+2) + 2*t ≤ ∑ p ∈ Sᶜ, weight t p :=
  ⟨fun r' h => Fin.ext (address_apart hℓ room r.2 r'.2 h), missing_weight hℓ r.2,
    fun _ h => missing_proper hℓ r.2 h⟩

end CliqueTopology
