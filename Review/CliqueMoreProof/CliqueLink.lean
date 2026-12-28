module

public import Review.CliqueMoreProof.CliqueRecipe
public import Review.CliqueCountProof.CliqueAddresses
public import Mathlib.Data.Nat.ModEq

@[expose] public section
/-!
# One changed bit of a block

The core vertices that see selector i and exactly the address r number a + i 2^ℓ + r before
the bit at this place is set. All other affected cliques have more core vertices.
-/
namespace CliqueMore
open Finset

variable {w w' g m a ℓ t i r : ℕ}

/-! ## Addresses -/

lemma zeros_eq (ℓ r : ℕ) : zeros ℓ r = #(CliqueCounts.Addresses.zeros ℓ r) := by
  classical
  rw [CliqueCounts.Addresses.zeros, card_filter, zeros, ← Fin.sum_univ_eq_sum_range
    (fun x => if r.testBit x then 0 else 1)]
  refine sum_congr rfl fun x _ => ?_
  cases r.testBit x <;> simp

lemma address_check (ℓ r : ℕ) {c : ℕ} : address ℓ r (ℓ+c) = ((zeros ℓ r).testBit (c/2) == decide (c%2 = 1)) := by
  simp [address]

lemma address_low {x : ℕ} (h : x < ℓ) : address ℓ r x = !r.testBit x := by simp [address, h]

lemma antichain (room : ℓ < 2^g) {r r' : ℕ} (hr : r < 2^ℓ) (hr' : r' < 2^ℓ)
    (h : ∀ x < ℓ+2*g, address ℓ r x → address ℓ r' x) : r = r' := by
  classical
  have key := CliqueCounts.Addresses.incomparable (g := g) room ⟨r, hr⟩ ⟨r', hr'⟩ (by
    rintro (x | ⟨j, b⟩) hx
    · have := h x (by omega)
      rw [address_low x.isLt, address_low x.isLt] at this
      simp only [CliqueCounts.Addresses.address, CliqueCounts.Addresses.zeros, mem_filter,
        mem_univ, true_and] at hx ⊢
      simpa [hx] using this
    · have := h (ℓ + (2*j.val + b.toNat)) (by have := j.isLt; have := b.toNat_lt; omega)
      rw [address_check, address_check, show (2*j.val + b.toNat)/2 = j.val by
        have := b.toNat_lt; omega, show (2*j.val+b.toNat)%2 = b.toNat by
        have := b.toNat_lt; omega] at this
      simp only [CliqueCounts.Addresses.address, mem_filter, mem_univ, true_and] at hx ⊢
      rw [← zeros_eq] at hx ⊢
      cases b <;> simp_all)
  exact congrArg Fin.val key

/-! ## The groups of core vertices -/

/-- The vertex that core vertex o + u does not see. -/
def slot (ℓ u : ℕ) : ℕ := if u+1 < 2^ℓ then (u+1).size-1 else ℓ+(u+1-2^ℓ)

lemma link_offset {d x : ℕ} (h : d < a-g+(t-1)*2^ℓ) :
    link w g a ℓ t d x = (decide (x < ℓ+2*g) || decide (d < a - g + (x-(ℓ+2*g))*2^ℓ)) := by
  simp [link, h]

lemma link_slot {u x : ℕ} (h : u+1 < 2^ℓ+2*g) :
    link w g a ℓ t (a-g+(t-1)*2^ℓ+u) x = (decide (ℓ+2*g ≤ x) || decide (x ≠ slot ℓ u)) := by
  by_cases h' : u+1 < 2^ℓ <;> simp [link, h, slot, h']

lemma link_data {v x : ℕ} (h : v < 2^ℓ) :
    link w g a ℓ t (a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+v)) x =
      if x < ℓ+2*g then address ℓ v x else w.testBit (a + (x-(ℓ+2*g))*2^ℓ + v) := by
  have p := Nat.two_pow_pos ℓ
  have h1 : ¬ (2^ℓ-1+2*g+v+1 < 2^ℓ+2*g) := by omega
  have h2 : 2^ℓ-1+2*g+v+1-(2^ℓ+2*g) = v := by omega
  simp [link, h1, h2, h]

lemma link_far {d x : ℕ} (h : a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+2^ℓ) ≤ d) : link w g a ℓ t d x = false := by
  have p := Nat.two_pow_pos ℓ
  have h0 : ¬ d < a-g+(t-1)*2^ℓ := by omega
  have h1 : ¬ (d-(a-g+(t-1)*2^ℓ)+1 < 2^ℓ+2*g) := by omega
  have h2 : ¬ (d-(a-g+(t-1)*2^ℓ)+1-(2^ℓ+2*g) < 2^ℓ) := by omega
  simp only [link, h0, h1, h2, if_false]

/-- Position i has 2^i core vertices of its own. -/
lemma sum_slots (ℓ : ℕ) (f : ℕ → ℕ) :
    ∑ u ∈ range (2^ℓ-1), f ((u+1).size-1) = ∑ j ∈ range ℓ, 2^j * f j := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have p := Nat.two_pow_pos ℓ
    rw [show 2^(ℓ+1)-1 = 2^ℓ-1+2^ℓ by rw [pow_succ]; omega, sum_range_add, ih, sum_range_succ]
    rw [show 2^ℓ * f ℓ = ∑ _u ∈ range (2^ℓ), f ℓ by simp]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    have hu : u < 2^ℓ := mem_range.mp hu
    have : (2^ℓ-1+u+1).size = ℓ+1 := by
      apply le_antisymm
      · rw [Nat.size_le, pow_succ]; omega
      · rw [Nat.succ_le_iff, Nat.lt_size]; omega
    rw [this, Nat.add_sub_cancel]

lemma sum_checks (g : ℕ) (f : ℕ → ℕ) : ∑ c ∈ range (2*g), f c = ∑ j ∈ range g, (f (2*j) + f (2*j+1)) := by
  induction g with
  | zero => simp
  | succ g ih => rw [show 2*(g+1) = 2*g+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-! ## The number of core vertices that see an address -/

/-- The test in the definition of `seen`. -/
def Sees (w g a ℓ t i T d : ℕ) : Prop :=
  (i = t ∨ link w g a ℓ t d (ℓ+2*g+i)) ∧ ∀ x < ℓ+2*g, T.testBit x → link w g a ℓ t d x

instance (w g a ℓ t i T d : ℕ) : Decidable (Sees w g a ℓ t i T d) := by
  unfold Sees; infer_instance

lemma seen_eq (w g m a ℓ t i T : ℕ) : seen w g m a ℓ t i T = #{d ∈ range m | Sees w g a ℓ t i T d} := by
  unfold seen Sees; congr

/-- T is the set of digits of address r. -/
def Names (g ℓ r T : ℕ) : Prop := ∀ x < ℓ+2*g, T.testBit x = address ℓ r x

theorem seen_address (room : ℓ < 2^g) (hg : g ≤ a) (core : a+(t+1)*2^ℓ+g-1 ≤ m)
    (hi : i < t) (hr : r < 2^ℓ) {T : ℕ} (hT : Names g ℓ r T) (hw : w.testBit (a+i*2^ℓ+r) = false) :
    seen w g m a ℓ t i T = a+i*2^ℓ+r := by
  have p := Nat.two_pow_pos ℓ
  have hit : i*2^ℓ ≤ (t-1)*2^ℓ := Nat.mul_le_mul_right _ (by omega)
  have ht : (t+1)*2^ℓ = (t-1)*2^ℓ + 2^ℓ + 2^ℓ := by
    obtain ⟨t, rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  obtain ⟨rem, hm⟩ : ∃ k, m = a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+2^ℓ) + k := ⟨m - _, (Nat.add_sub_of_le (by omega)).symm⟩
  have ne : i ≠ t := by omega
  rw [seen_eq, card_filter, hm, sum_range_add _ _ rem, sum_range_add _ (a-g+(t-1)*2^ℓ) (2^ℓ-1+2*g+2^ℓ),
    sum_range_add _ (2^ℓ-1+2*g) (2^ℓ), sum_range_add _ (2^ℓ-1) (2*g)]
  have h1 : (∑ d ∈ range (a-g+(t-1)*2^ℓ), if Sees w g a ℓ t i T d then 1 else 0) = a-g+i*2^ℓ := by
    rw [← card_filter]
    convert card_range (a-g+i*2^ℓ) using 2
    ext d
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hd, h, _⟩
      rw [link_offset hd] at h
      simpa [ne] using h
    · intro hd
      have hd' : d < a-g+(t-1)*2^ℓ := by omega
      refine ⟨hd', .inr ?_, fun x hx _ => ?_⟩
      · rw [link_offset hd']; simpa using hd
      · rw [link_offset hd']; simp [hx]
  have hs (u : ℕ) (hu : u+1 < 2^ℓ+2*g) (hx : slot ℓ u < ℓ+2*g) :
      Sees w g a ℓ t i T (a-g+(t-1)*2^ℓ+u) ↔ address ℓ r (slot ℓ u) = false := by
    unfold Sees
    simp only [link_slot hu]
    constructor
    · intro h
      have := h.2 _ hx
      rw [hT _ hx] at this
      by_contra hn
      have := this (by simpa using hn)
      simp at this
      omega
    · intro h
      refine ⟨.inr (by simp), fun x hx' hb => ?_⟩
      have : x ≠ slot ℓ u := by
        rintro rfl
        rw [hT _ hx, h] at hb
        simp at hb
      simp [this]
  have h2 : (∑ u ∈ range (2^ℓ-1), if Sees w g a ℓ t i T (a-g+(t-1)*2^ℓ+u) then 1 else 0) = r := by
    calc _ = ∑ u ∈ range (2^ℓ-1), if r.testBit ((u+1).size-1) then 1 else 0 := by
          refine sum_congr rfl fun u hu => ?_
          have hu : u+1 < 2^ℓ := by have := mem_range.mp hu; omega
          have hz : (u+1).size ≤ ℓ := Nat.size_le.mpr hu
          have hz' : 0 < (u+1).size := Nat.size_pos.mpr (by omega)
          have he : slot ℓ u = (u+1).size-1 := by simp [slot, hu]
          refine if_congr ?_ rfl rfl
          rw [hs u (by omega) (by omega), he, address_low (by omega)]
          simp
      _ = _ := by
          rw [sum_slots ℓ (fun j => if r.testBit j then 1 else 0)]
          simpa using CliqueCounts.Addresses.digits ℓ r hr
  have h3 : (∑ c ∈ range (2*g), if Sees w g a ℓ t i T (a-g+(t-1)*2^ℓ+(2^ℓ-1+c)) then 1 else 0) = g := by
    calc _ = ∑ c ∈ range (2*g), if (zeros ℓ r).testBit (c/2) = decide (c%2 = 1) then 0 else 1 := by
          refine sum_congr rfl fun c hc => ?_
          have hc := mem_range.mp hc
          have he : slot ℓ (2^ℓ-1+c) = ℓ+c := by
            have : ¬ 2^ℓ-1+c+1 < 2^ℓ := by omega
            simp only [slot, this, if_false]; omega
          rw [if_congr ((hs _ (by omega) (by omega)).trans (by rw [he, address_check])) rfl rfl]
          cases (zeros ℓ r).testBit (c/2) <;> cases decide (c%2 = 1) <;> rfl
      _ = ∑ j ∈ range g, 1 := by
          rw [sum_checks]
          refine sum_congr rfl fun j _ => ?_
          rw [show (2*j)/2 = j by omega, show (2*j+1)/2 = j by omega, show (2*j)%2 = 0 by omega,
            show (2*j+1)%2 = 1 by omega]
          cases (zeros ℓ r).testBit j <;> rfl
      _ = g := by simp
  have h4 : (∑ v ∈ range (2^ℓ), if Sees w g a ℓ t i T (a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+v)) then 1 else 0) = 0 := by
    refine sum_eq_zero fun v hv => if_neg ?_
    have hv := mem_range.mp hv
    rintro ⟨h, hx⟩
    have e : r = v := antichain room hr hv fun x hx' hb => by
      have := hx x hx' (by rw [hT x hx']; exact hb)
      rwa [link_data hv, if_pos hx'] at this
    subst e
    rw [link_data hv] at h
    simp [ne, hw] at h
  have h5 : (∑ d ∈ range rem, if Sees w g a ℓ t i T (a-g+(t-1)*2^ℓ+(2^ℓ-1+2*g+2^ℓ)+d) then 1 else 0) = 0 := by
    refine sum_eq_zero fun d _ => if_neg ?_
    rintro ⟨h, _⟩
    rw [link_far (by omega)] at h
    simp [ne] at h
  rw [h1, h2, h3, h4, h5]
  omega

end CliqueMore
