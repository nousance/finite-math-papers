module

public import Review.CubeSectionProof.FibreClasses

@[expose] public section
/-!
# Counting the descriptions

The exponent at loss zero has bounded distance from k. Each remaining
exponent has at most k+1 possibilities. Pad with zero coefficients.
-/
noncomputable section
namespace CubeSections.Description
open Finset

def term (k H r : ℕ) :=
  (range (r+1) ×ˢ range (2^H+1)).image fun p => 2^(k-p.1) * p.2

def tail (k H : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | m+1 => (term k H k ×ˢ tail k H m).image fun p => p.1+p.2

def book (k H d : ℕ) :=
  (term k H H ×ˢ tail k H (2^d-1)).image fun p => p.1+p.2

def constant (H d : ℕ) := (H+1)*(2^H+1)*(2^H+1)^(2^d-1)

lemma term_bound (k H r : ℕ) : #(term k H r) ≤ (r+1)*(2^H+1) := by
  unfold term
  apply card_image_le.trans
  rw [card_product,card_range,card_range]

lemma tail_bound (k H m : ℕ) : #(tail k H m) ≤ ((k+1)*(2^H+1))^m := by
  induction m with
  | zero => simp [tail]
  | succ m ih =>
    rw [tail,pow_succ']
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (term_bound ..) ih

theorem book_bound (k H d : ℕ) :
    #(book k H d) ≤ constant H d * (k+1)^(2^d-1) := by
  unfold book
  apply card_image_le.trans
  rw [card_product]
  apply (Nat.mul_le_mul (term_bound ..) (tail_bound ..)).trans
  rw [mul_pow,mul_comm ((k+1)^(2^d-1)),← mul_assoc]
  exact le_rfl

variable {k H m r d n : ℕ}

lemma term_mem {i u : ℕ} (hi : i ≤ r) (hu : u ≤ 2^H) : 2^(k-i)*u ∈ term k H r :=
  mem_image.mpr ⟨(i,u),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩

lemma tail_mono (k H : ℕ) : Monotone (tail k H) := by
  apply monotone_nat_of_le_succ
  intro m n hn
  have hz : 0 ∈ term k H k := by
    simpa using term_mem (k := k) (Nat.zero_le k) (Nat.zero_le (2^H))
  exact mem_image.mpr ⟨(0,n),mem_product.mpr ⟨hz,hn⟩,zero_add _⟩

private lemma fill (L : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ L, f i ∈ term k H k) :
    ∑ i ∈ L, f i ∈ tail k H #L := by
  induction L using Finset.induction_on with
  | empty => simp [tail]
  | @insert i L hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,tail]
    exact mem_image.mpr ⟨(f i,∑ j ∈ L, f j),mem_product.mpr ⟨hf i (mem_insert_self ..),
      ih (fun j hj => hf j (mem_insert_of_mem hj))⟩,rfl⟩

theorem mem_book (h : Description k H d n) : n ∈ book k H d := by
  obtain ⟨a,ha,L,h0,hl,w,hw,rfl⟩ := h
  let f := fun i => 2^(k-a-i)*w i
  have h1 : f 0 ∈ term k H H := term_mem ha (hw _)
  have h2 : ∀ i ∈ L.erase 0, f i ∈ term k H k := by
    intro i _
    have eq : k-a-i = k-(k-(k-a-i)) := by omega
    unfold f
    rw [eq]
    exact term_mem (Nat.sub_le _ _) (hw i)
  have low : #(L.erase 0) ≤ 2^d-1 := by rw [card_erase_of_mem h0]; omega
  change (∑ i ∈ L, f i) ∈ _
  rw [← add_sum_erase L f h0]
  exact mem_image.mpr ⟨(f 0,∑ i ∈ L.erase 0, f i),
    mem_product.mpr ⟨h1,tail_mono k H low (fill _ _ h2)⟩,rfl⟩

end CubeSections.Description
