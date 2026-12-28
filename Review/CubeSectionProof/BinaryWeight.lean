module

public import Review.CubeSectionProof.SeparatedDigits

@[expose] public section
/-!
# A sum of at most n powers of two has at most n set bits
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

def Weight (x n : ℕ) := ∃ E : Finset ℕ, x = binarySum E ∧ #E ≤ n

lemma add_pow (E : Finset ℕ) (j : ℕ) : Weight (binarySum E + 2^j) (#E+1) := by
  induction E using Finset.strongInductionOn generalizing j with
  | _ E ih =>
    by_cases hj : j ∈ E
    · obtain ⟨A,hA,ha⟩ := ih (E.erase j) (erase_ssubset hj) (j+1)
      have e : binarySum E = binarySum (E.erase j) + 2^j := (sum_erase_add _ _ hj).symm
      have := card_erase_add_one hj
      refine ⟨A,?_,by omega⟩
      rw [e,←hA,pow_succ]
      omega
    · refine ⟨insert j E,?_,card_insert_le ..⟩
      rw [binarySum,binarySum,sum_insert hj,add_comm]

lemma Weight.mono {x m n : ℕ} (h : Weight x m) (le : m ≤ n) : Weight x n := by
  obtain ⟨E,he,hs⟩ := h
  exact ⟨E,he,hs.trans le⟩

lemma add_set {x n : ℕ} (h : Weight x n) (E : Finset ℕ) : Weight (x+binarySum E) (n+#E) := by
  induction E using Finset.induction_on with
  | empty => simpa [binarySum] using h
  | @insert j E hj ih =>
    obtain ⟨A,ha,le⟩ := ih
    have e : binarySum (insert j E) = binarySum E + 2^j := by
      rw [binarySum,sum_insert hj,add_comm]; rfl
    rw [e,←add_assoc,ha,card_insert_of_notMem hj]
    exact (add_pow A j).mono (by omega)

lemma Weight.add {x y m n : ℕ} (h : Weight x m) (h' : Weight y n) :
    Weight (x+y) (m+n) := by
  obtain ⟨E,rfl,hs⟩ := h'
  exact (add_set h E).mono (by omega)

lemma zero_weight (n : ℕ) : Weight 0 n := ⟨∅,by simp [binarySum],by simp⟩
lemma power_weight (i : ℕ) : Weight (2^i) 1 := ⟨{i},by simp [binarySum],by simp⟩

lemma Weight.count {E : Finset ℕ} {n : ℕ} (h : Weight (binarySum E) n) : #E ≤ n := by
  obtain ⟨A,ha,le⟩ := h
  rwa [Digits.unique ha]

lemma sum_weight {ι : Type*} (A : Finset ι) (f : ι → ℕ) {n : ℕ}
    (h : ∀ i ∈ A, Weight (f i) n) : Weight (∑ i ∈ A, f i) (#A*n) := by
  induction A using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero_weight _
  | @insert i A hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (#A*n)]
    exact (h i (mem_insert_self ..)).add (ih fun _ hx => h _ (mem_insert_of_mem hx))

end CliqueCounts.Triples
