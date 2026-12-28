module

public import Review.CubeSectionExtraProof.Assembly

@[expose] public section
/-!
# The families of words account for all but quadratically many sizes
-/
noncomputable section
namespace CubeSections.Compare
open Finset Filter Signs CliqueCounts Deletion Triples
open scoped Classical

variable {k : ℕ} {α : ℝ}

/-- Letters of a word as numbers. -/
def coefficients (w : Word) : ℕ × ℕ × ℕ := (letter w.2.1,letter w.2.2.1,letter w.2.2.2)

def Balanced (W : Set (ℕ × ℕ × ℕ)) (k : ℕ) : Set ℕ :=
  {q | ∃ w ∈ W, ∃ a b c, a + b + c ≤ k - 4 ∧
    q = 3 * 2^(k-4) + w.1 * 2^(a+c) + w.2.1 * 2^(b+c) + w.2.2 * 2^c}

def Free (k : ℕ) : Set ℕ :=
  {q | ∃ a b c, a + b + c ≤ k - 2 ∧ q = 2^(k-2) + 2^(a+c) + 2^(b+c) + 2^c}

theorem free_sub (hk : 2 ≤ k) : Free k ⊆ spectrum k := by
  rintro _ ⟨a,b,c,h,rfl⟩
  have := free_word h
  rwa [Nat.sub_add_cancel hk] at this

theorem balanced_sub (hk : 4 ≤ k) :
    Balanced {(1,1,1),(3,1,1),(1,3,1),(3,3,3)} k ⊆ spectrum k := by
  rintro _ ⟨w,hw,a,b,c,h,rfl⟩
  have f (p q : Bool) := pair_word p q h
  rw [Nat.sub_add_cancel hk] at f
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact f false false
  · exact f true false
  · exact f false true
  · exact f true true

private lemma top_small {w : Word} (hw : w.1 = true) {i j e z : ℕ} (h : Spaced i j e) :
    3*2^(i+j+e+z) ≤ w.value i j e z ∧ w.value i j e z < 4*2^(i+j+e+z) := by
  obtain ⟨hi,hj,he⟩ := h
  have a : 2^(j+z)*2^4 ≤ 2^(i+j+e+z) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : 2^(i+z)*2^4 ≤ 2^(i+j+e+z) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : 2^z*2^4 ≤ 2^(i+j+e+z) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have p := Nat.two_pow_pos (i+j+e+z)
  have l (t : Bool) (x : ℕ) : letter t*x ≤ 3*x :=
    Nat.mul_le_mul_right _ (by unfold letter; split <;> omega)
  have h1 := l w.2.1 (2^(j+z))
  have h2 := l w.2.2.1 (2^(i+z))
  have h3 := l w.2.2.2 (2^z)
  rw [Word.value,hw,show letter true = 3 from rfl]
  omega

/-- The number of sizes in a set that contains the free word and the words in `A`. -/
private theorem many (A : Finset Word) (hA : ∀ w ∈ A, w.1 = true) (hk : 4 ≤ k) {T : Set ℕ}
    (hT : T.Finite)
    (free : ∀ i j e z, Spaced i j e → 4+i+j+e+z = k+2 →
      Word.value (false,false,false,false) i j e z ∈ T)
    (top : ∀ w ∈ A, ∀ i j e z, Spaced i j e → 4+i+j+e+z = k → w.value i j e z ∈ T) :
    #A*(k-167).choose 3 + (k-165).choose 3 ≤ 2*T.ncard := by
  have a := Word.count {(false,false,false,false)} (k := k+2) (T := {n ∈ T | 2^(k-2) ≤ n})
    (hT.subset (Set.sep_subset ..)) (by
      intro w hw i j e z hs hk
      rw [mem_singleton.mp hw]
      refine ⟨free _ _ _ _ hs hk,?_⟩
      rw [show k-2 = i+j+e+z by omega,Word.value]
      simp only [letter,Bool.false_eq_true,↓reduceIte]
      omega)
  have b := Word.count A (k := k) (T := {n ∈ T | n < 2^(k-2)})
    (hT.subset (Set.sep_subset ..)) (by
      intro w hw i j e z hs hk
      refine ⟨top _ hw _ _ _ _ hs hk,?_⟩
      have := (top_small (z := z) (hA w hw) hs).2
      rw [show k-2 = i+j+e+z+2 by omega,pow_add]
      omega)
  rw [card_singleton,one_mul,show k+2-167 = k-165 by omega] at a
  have : ({n ∈ T | n < 2^(k-2)}).ncard + ({n ∈ T | 2^(k-2) ≤ n}).ncard ≤ T.ncard := by
    rw [← Set.ncard_union_eq _ (hT.subset (Set.sep_subset ..)) (hT.subset (Set.sep_subset ..))]
    · exact Set.ncard_le_ncard (Set.union_subset (Set.sep_subset ..) (Set.sep_subset ..)) hT
    · rw [Set.disjoint_left]
      exact fun _ h k => h.2.not_ge k.2
  omega

private lemma free_mem {i j e z : ℕ} (h : 4+i+j+e+z = k+2) :
    Word.value (false,false,false,false) i j e z ∈ Free k := by
  refine ⟨j,i,z,by omega,?_⟩
  rw [show k-2 = i+j+e+z by omega,Word.value]
  simp [letter]

private lemma top_mem {W : Set (ℕ × ℕ × ℕ)} {w : Word} (hw : w.1 = true) (h : coefficients w ∈ W)
    {i j e z : ℕ} (hk : 4+i+j+e+z = k) : w.value i j e z ∈ Balanced W k := by
  refine ⟨_,h,j,i,z,by omega,?_⟩
  rw [show k-4 = i+j+e+z by omega,Word.value,hw]
  rfl

private lemma dense_free (h : α ≤ 1/4) {i j e z : ℕ} (hk : 4+i+j+e+z = k+2) :
    α*2^k ≤ (Word.value (false,false,false,false) i j e z : ℝ) := by
  refine above_threshold (d := 2) (by norm_num; linarith) (by omega) ?_
  rw [show k-2 = i+j+e+z by omega,Word.value]
  simp only [letter,Bool.false_eq_true,↓reduceIte]
  omega

private lemma dense_top (h : α ≤ 3/16) {w : Word} (hw : w.1 = true) {i j e z : ℕ}
    (hs : Spaced i j e) (hk : 4+i+j+e+z = k) : α*2^k ≤ (w.value i j e z : ℝ) := by
  have : (3:ℝ)*2^(i+j+e+z) ≤ w.value i j e z := by exact_mod_cast (top_small (z := z) hw hs).1
  apply le_trans _ this
  rw [show k = i+j+e+z+4 by omega,pow_add]
  have : (0:ℝ) < 2^(i+j+e+z) := by positivity
  nlinarith

private lemma split_ncard {T X : Set ℕ} (hT : T.Finite) :
    (T \ X).ncard + (T ∩ X).ncard = T.ncard := by
  rw [add_comm]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard T X hT

theorem free_rest (lo : 3/16 < α) (hi : α ≤ 1/4) : ∃ C, ∀ k ≥ 4,
    (linearTail k α \ Free k).ncard ≤ C*(k+1)^2 := by
  obtain ⟨C,hC⟩ := cubic_upper (by linarith : 5/32 < α)
  refine ⟨C+498,fun k hk => ?_⟩
  have a := hC k hk
  rw [ite_eq_right (by linarith),one_mul] at a
  have b := many (k := k) ∅ (by simp) hk ((linear_finite k α).inter_of_left (Free k))
    (fun i j e z _ h => ⟨⟨graph_linear_mem (free_sub (by omega) (free_mem h)),dense_free hi h⟩,
      free_mem h⟩) (by simp)
  have c := choose_lower 165 k
  have l := linear_le k α
  have s := split_ncard (X := Free k) (linear_finite k α)
  rw [card_empty,zero_mul,zero_add] at b
  rw [add_mul]
  omega

def graphWords : Finset Word := balancedWords
def allWords : Finset Word := univ.filter fun w => w.1 = true

def GraphLetters : Set (ℕ × ℕ × ℕ) := {(1,1,1),(3,1,1),(1,3,1),(3,3,3)}
def AllLetters : Set (ℕ × ℕ × ℕ) :=
  {w | w.1 ∈ ({1,3} : Set ℕ) ∧ w.2.1 ∈ ({1,3} : Set ℕ) ∧ w.2.2 ∈ ({1,3} : Set ℕ)}

private lemma graph_top {w : Word} (h : w ∈ graphWords) : w.1 = true ∧ coefficients w ∈ GraphLetters := by
  simp only [graphWords,balancedWords,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [coefficients,letter,GraphLetters]

private lemma all_letters (w : Word) : coefficients w ∈ AllLetters := by
  rcases w with ⟨_,_|_,_|_,_|_⟩ <;> simp [coefficients,letter,AllLetters]

private lemma all_real {w : Word} (h : w.1 = true) {i j e z : ℕ} (hs : Spaced i j e)
    (hk : 4+i+j+e+z = k) : w.value i j e z ∈ linearSizes k := by
  by_cases hw : w ∈ balancedWords
  · exact graph_linear_mem (balanced_graph hw hk)
  have r (p : Pattern) := realized p i j e z hs.pos
  rw [hk] at r
  rcases w with ⟨a,b,c,d⟩
  simp only at h
  subst h
  cases b <;> cases c <;> cases d <;> simp only [balancedWords,mem_insert,mem_singleton,
    Prod.mk.injEq,Bool.false_eq_true,and_true,and_false,or_false,or_true,not_true_eq_false,
    Bool.true_eq_false,not_false_eq_true] at hw
  · exact r (true,true)
  · exact r (true,false)
  · exact r (false,true)
  · exact r (false,false)

theorem words_rest (lo : 5/32 < α) (hi : α ≤ 3/16) : ∃ C, ∀ k ≥ 4,
    (graphTail k α \ (Free k ∪ Balanced GraphLetters k)).ncard ≤ C*(k+1)^2 ∧
    (linearTail k α \ (Free k ∪ Balanced AllLetters k)).ncard ≤ C*(k+1)^2 := by
  obtain ⟨C,hC⟩ := cubic_row lo hi
  refine ⟨C+9*504,fun k hk => ?_⟩
  obtain ⟨a,_,m⟩ := hC k hk
  have g := many (k := k) graphWords (fun w hw => (graph_top hw).1) hk
    ((graph_finite k α).inter_of_left (Free k ∪ Balanced GraphLetters k))
    (fun i j e z _ h => ⟨⟨free_sub (by omega) (free_mem h),dense_free (by linarith) h⟩,
      .inl (free_mem h)⟩)
    (fun w hw i j e z hs h => ⟨⟨balanced_graph hw h,dense_top hi (graph_top hw).1 hs h⟩,
      .inr (top_mem (graph_top hw).1 (graph_top hw).2 h)⟩)
  have l := many (k := k) allWords (fun w hw => (mem_filter.mp hw).2) hk
    ((linear_finite k α).inter_of_left (Free k ∪ Balanced AllLetters k))
    (fun i j e z _ h => ⟨⟨graph_linear_mem (free_sub (by omega) (free_mem h)),
      dense_free (by linarith) h⟩,.inl (free_mem h)⟩)
    (fun w hw i j e z hs h => ⟨⟨all_real (mem_filter.mp hw).2 hs h,
      dense_top hi (mem_filter.mp hw).2 hs h⟩,
      .inr (top_mem (mem_filter.mp hw).2 (all_letters w) h)⟩)
  rw [show #graphWords = 4 by decide] at g
  rw [show #allWords = 8 by decide] at l
  have c := choose_lower 165 k
  have c' := choose_lower 167 k
  have s := split_ncard (X := Free k ∪ Balanced GraphLetters k) (graph_finite k α)
  have s' := split_ncard (X := Free k ∪ Balanced AllLetters k) (linear_finite k α)
  have e := missing_add k α
  have u := linear_le k α
  rw [add_mul]
  exact ⟨by omega,by omega⟩

end CubeSections.Compare
