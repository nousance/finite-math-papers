module

public import Review.CubeSectionProof.CliquePairs
public import Review.CubeSectionProof.TripleSection

@[expose] public section
/-!
# Decoding a sorted string of one-bit and two-bit coefficients
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

def put (a : ℕ) (b : Bool) (t : Finset ℕ) := insert a (if b then insert (a+1) t else t)
def letter (b : Bool) := if b then 3 else 1
def width (b : Bool) := if b then 2 else 1

def Room (a : ℕ) (t : Finset ℕ) := ∀ i ∈ t, a+1 < i

variable {a a' : ℕ} {t t' : Finset ℕ} {b b' : Bool}

lemma mem_put {i : ℕ} : i ∈ put a b t ↔ i = a ∨ (b ∧ i = a+1) ∨ i ∈ t := by
  cases b <;> simp [put]

lemma below (h : Room a t) {i : ℕ} (hi : i ∈ put a b t) : a ≤ i := by
  rw [mem_put] at hi
  rcases hi with rfl|⟨_,rfl⟩|ht
  · exact le_rfl
  · omega
  · exact le_of_lt ((Nat.lt_succ_self _).trans (h _ ht))

lemma advance (h : Room a t) (b : Bool) (lt : a'+1 < a) : Room a' (put a b t) :=
  fun _ hi => lt.trans_le (below h hi)

lemma put_count (h : Room a t) (b : Bool) :
    #(put a b t) = width b + #t ∧
    binarySum (put a b t) = letter b * 2^a + binarySum t := by
  have x : a ∉ t := fun he => (show ¬ a+1 < a by omega) (h _ he)
  have y : a+1 ∉ t := fun he => (lt_irrefl _) (h _ he)
  cases b
  · simp [width,letter,put,x,binarySum,add_comm]
  · have z : a ∉ insert (a+1) t := by simp [x]
    simp only [width,letter,put,↓reduceIte,binarySum,card_insert_of_notMem y,
      card_insert_of_notMem z,sum_insert z,sum_insert y,pow_succ]
    omega

lemma read_put (h : Room a t) (h' : Room a' t') (eq : put a b t = put a' b' t') :
    a = a' ∧ b = b' ∧ t = t' := by
  have x : a ∈ put a' b' t' := eq ▸ (show a ∈ put a b t from mem_insert_self ..)
  have y : a' ∈ put a b t := eq.symm ▸ (show a' ∈ put a' b' t' from mem_insert_self ..)
  have e := le_antisymm (below h y) (below h' x)
  subst a'
  have at_next : a+1 ∈ put a b t ↔ a+1 ∈ put a b' t' := by rw [eq]
  have hb : b = b' := by
    have u : a+1 ∉ t := fun he => (lt_irrefl _) (h _ he)
    have v : a+1 ∉ t' := fun he => (lt_irrefl _) (h' _ he)
    simpa [mem_put,u,v] using at_next
  refine ⟨rfl,hb,?_⟩
  ext i
  have he : i ∈ put a b t ↔ i ∈ put a b' t' := by rw [eq]
  rw [mem_put,mem_put] at he
  by_cases le : i ≤ a+1
  · exact iff_of_false (fun hi => le.not_gt (h i hi)) (fun hi => le.not_gt (h' i hi))
  simpa [show i ≠ a by omega,show i ≠ a+1 by omega] using he

end CliqueCounts.Triples
