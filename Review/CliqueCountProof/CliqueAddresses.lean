module

public import Review.CliqueCountProof.CliqueResidues

@[expose] public section
/-!
# The antichain of addresses

The zero positions name a binary integer by the weights they omit.
The paired vertices store the number of zeros. Containment of two
addresses forces those numbers, then all the zero positions, to agree.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

structure Addresses (W : Type) [Fintype W] [DecidableEq W] (q g : ℕ) where
  weight : W → ℕ
  select : Fin q → Finset W
  positive : ∀ i, 0 < weight i
  antichain : ∀ v w, select v ⊆ select w → v = w
  missing : ∀ v, (∑ i, if i ∈ select v then 0 else weight i) = v.val + g
  total : (∑ i, weight i) + 1 = q + 2*g

namespace Addresses

abbrev Slots (ℓ g : ℕ) := Fin ℓ ⊕ Fin g × Bool

lemma digits (ℓ v : ℕ) (h : v < 2^ℓ) :
    (∑ j ∈ range ℓ, if v.testBit j then 2^j else 0) = v := by
  induction ℓ generalizing v with
  | zero => simp at h; simp [h]
  | succ ℓ ih =>
    rw [pow_succ] at h
    have hv : v/2 < 2^ℓ := by omega
    rw [sum_range_succ']
    have eq (j : ℕ) :
        (if v.testBit (j+1) then 2^(j+1) else 0) =
          (if (v/2).testBit j then 2^j else 0)*2 := by
      rw [Nat.testBit_succ,pow_succ]
      split <;> simp
    simp_rw [eq]
    rw [← sum_mul,ih _ hv,Nat.testBit_zero]
    split <;> simp_all only [decide_eq_true_eq,pow_zero] <;> omega

lemma same_digits {ℓ v w : ℕ} (hv : v < 2^ℓ) (hw : w < 2^ℓ)
    (he : ∀ i : Fin ℓ, v.testBit i = w.testBit i) : v = w := by
  calc
    v = _ := (digits ℓ v hv).symm
    _ = ∑ i ∈ range ℓ, if w.testBit i then 2^i else 0 := by
      exact sum_congr rfl fun i hi => by rw [he ⟨i,mem_range.mp hi⟩]
    _ = w := digits ℓ w hw

def zeros (ℓ v : ℕ) : Finset (Fin ℓ) :=
  univ.filter fun i => v.testBit i.val = false

def address (ℓ g v : ℕ) : Finset (Slots ℓ g) :=
  univ.filter fun x => match x with
    | .inl i => i ∈ zeros ℓ v
    | .inr (j,b) => (#(zeros ℓ v)).testBit j = b

def weigh {ℓ g : ℕ} : Slots ℓ g → ℕ
  | .inl i => 2^i.val
  | .inr _ => 1

lemma incomparable {ℓ g : ℕ} (room : ℓ < 2^g) (v w : Fin (2^ℓ))
    (h : address ℓ g v ⊆ address ℓ g w) : v = w := by
  have low (i : ℕ) : #(zeros ℓ i) < 2^g :=
    (card_le_univ _).trans_lt (by simpa using room)
  have eq : #(zeros ℓ v) = #(zeros ℓ w) := by
    refine same_digits (low _) (low _) fun j => ?_
    have hit : Sum.inr (j,(#(zeros ℓ v)).testBit j) ∈ address ℓ g w :=
      h (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    exact (mem_filter.mp hit).2.symm
  have sub : zeros ℓ v ⊆ zeros ℓ w := by
    intro i hi
    have hit : Sum.inl i ∈ address ℓ g w := h (mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact (mem_filter.mp hit).2
  have he := eq_of_subset_of_card_le sub eq.ge
  apply Fin.ext
  apply same_digits v.isLt w.isLt
  intro i
  have key : i ∈ zeros ℓ v ↔ i ∈ zeros ℓ w := by rw [he]
  simp only [zeros,mem_filter,mem_univ,true_and] at key
  cases hx : v.val.testBit i <;> cases hy : w.val.testBit i <;> simp_all

lemma missing_count (ℓ g : ℕ) (v : Fin (2^ℓ)) :
    (∑ i : Slots ℓ g, if i ∈ address ℓ g v then 0 else weigh i) = v.val + g := by
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Eq.trans ?_ (digits ℓ v.val v.isLt)
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    cases h : v.val.testBit i <;> simp [address,zeros,weigh,h]
  · rw [Fintype.sum_prod_type]
    have one (i : Fin g) :
        (∑ b, if Sum.inr (i,b) ∈ address ℓ g v then 0 else weigh (ℓ := ℓ) (.inr (i,b))) = 1 := by
      rw [Fintype.sum_bool]
      cases h : (#(zeros ℓ v)).testBit i <;> simp [address,weigh,h]
    simp_rw [one]
    simp

lemma total_weight (ℓ g : ℕ) :
    (∑ i : Slots ℓ g, weigh i)+1 = 2^ℓ + 2*g := by
  have sum (n : ℕ) : (∑ i ∈ range n, (2:ℕ)^i)+1 = 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ]; omega
  rw [Fintype.sum_sum_type]
  simp only [weigh,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (2^·)]
  have := sum ℓ
  omega

def binary (ℓ g : ℕ) (room : ℓ < 2^g) : Addresses (Slots ℓ g) (2^ℓ) g where
  weight := weigh
  select v := address ℓ g v
  positive := by rintro (i|p); exact Nat.two_pow_pos _; exact Nat.zero_lt_one
  antichain := incomparable room
  missing := missing_count ℓ g
  total := total_weight ℓ g

end Addresses
end CliqueCounts
