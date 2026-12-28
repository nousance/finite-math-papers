module

public import Review.CubeSectionProof.TripleWords

@[expose] public section
/-!
# The four missing words and their exact binary positions
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset
open scoped Classical

abbrev Pattern := Bool × Bool

def bottom (r : Pattern) := r.1 || r.2

def digits (r : Pattern) (i j e z : ℕ) :=
  put z (bottom r) (put (i+z) (!r.2) (put (j+z) (!r.1) (put (i+j+e+z) true ∅)))

def value (r : Pattern) (i j e z : ℕ) :=
  3*2^(i+j+e+z) + letter (!r.1)*2^(j+z) + letter (!r.2)*2^(i+z) + letter (bottom r)*2^z

structure Spaced (i j e : ℕ) : Prop where
  low : 55 ≤ i
  next : i+55 ≤ j
  pos : 1 ≤ e

variable {r r' : Pattern} {i j e z i' j' e' z' : ℕ}

lemma room (h : Spaced i j e) (r : Pattern) (z : ℕ) :
    let t := put (i+j+e+z) true ∅
    let m := put (j+z) (!r.1) t
    let b := put (i+z) (!r.2) m
    Room (i+j+e+z) ∅ ∧ Room (j+z) t ∧ Room (i+z) m ∧ Room z b := by
  intro t m b
  obtain ⟨hi,hj,he⟩ := h
  have a : Room (i+j+e+z) ∅ := by simp [Room]
  have l : Room (j+z) t := advance a _ (by omega)
  have k : Room (i+z) m := advance l _ (by omega)
  exact ⟨a,l,k,advance k _ (by omega)⟩

lemma formula (h : Spaced i j e) (r : Pattern) (z : ℕ) :
    #(digits r i j e z) = (if r.1 && r.2 then 6 else 7) ∧
    binarySum (digits r i j e z) = value r i j e z := by
  obtain ⟨a,b,c,d⟩ := room h r z
  unfold digits
  constructor
  · rw [(put_count d _).1,(put_count c _).1,(put_count b _).1,(put_count a _).1]
    rcases r with ⟨_|_,_|_⟩ <;> decide
  rw [(put_count d _).2,(put_count c _).2,(put_count b _).2,(put_count a _).2]
  have e0 : binarySum ∅ = 0 := by simp [binarySum]
  rw [e0,show letter true = 3 by rfl,value]
  omega

lemma gaps (h : Spaced i j e) (r : Pattern) (z : ℕ) :
    separatedFour (digits r i j e z) := by
  obtain ⟨hi,hj,he⟩ := h
  refine ⟨{z,i+z,j+z,i+j+e+z},?_,?_,?_⟩
  · intro p hp
    simp only [digits,mem_put,mem_insert,mem_singleton] at hp ⊢
    tauto
  · have x : z ∉ ({i+z,j+z,i+j+e+z} : Finset ℕ) := by simp; omega
    have y : i+z ∉ ({j+z,i+j+e+z} : Finset ℕ) := by simp; omega
    have w : j+z ∉ ({i+j+e+z} : Finset ℕ) := by simp; omega
    rw [card_insert_of_notMem x,card_insert_of_notMem y,card_insert_of_notMem w,card_singleton]
  · unfold Separated
    simp only [mem_insert,mem_singleton]
    omega

lemma recover (h : Spaced i j e) (h' : Spaced i' j' e')
    (eq : value r i j e z = value r' i' j' e' z') :
    r = r' ∧ i = i' ∧ j = j' ∧ e = e' ∧ z = z' := by
  rw [←(formula h r z).2,←(formula h' r' z').2] at eq
  obtain ⟨a,b,c,d⟩ := room h r z
  obtain ⟨a',b',c',d'⟩ := room h' r' z'
  obtain ⟨hz,_,w⟩ := read_put d d' (Digits.unique eq)
  obtain ⟨hi,hu,w⟩ := read_put c c' w
  obtain ⟨hj,hv,w⟩ := read_put b b' w
  obtain ⟨he,_,_⟩ := read_put a a' w
  exact ⟨Prod.ext (by simpa using hv) (by simpa using hu),by omega,by omega,by omega,hz⟩

theorem realized (r : Pattern) (i j e z : ℕ) (he : 1 ≤ e) :
    value r i j e z ∈ CubeSections.linearSizes (4+i+j+e+z) := by
  rcases r with ⟨_|_,_|_⟩
  · simpa [amount,value,letter,bottom] using in_cube false i j 0 e z he
  · have h := in_cube false 0 j i e z he
    rw [show 4+0+j+i+e+z=4+i+j+e+z by omega] at h
    convert h using 1
    simp [amount,value,letter,bottom,add_comm i j]
    omega
  · have h := in_cube false 0 i j e z he
    rw [show 4+0+i+j+e+z=4+i+j+e+z by omega] at h
    convert h using 1
    simp [amount,value,letter,bottom]
    omega
  · have h := in_cube true i 0 j e z he
    rw [show 4+i+0+j+e+z=4+i+j+e+z by omega] at h
    convert h using 1
    simp [amount,value,letter,bottom]
    omega

lemma base_indivisible (i j e z : ℕ) : ¬3 ∣ value (false,false) i j e z := by
  have h : ¬3 ∣ 2^z := by
    induction z with
    | zero => decide
    | succ z ih => rw [pow_succ]; omega
  simp only [value,letter,bottom,Bool.not_false,Bool.false_or,↓reduceIte,one_mul,
    Bool.false_eq_true]
  omega

lemma large (k : ℕ) (r : Pattern) (hk : 4+i+j+e+z = k) :
    3*2^(k-4) < value r i j e z := by
  have p : 0 < letter (bottom r)*2^z := Nat.mul_pos
    (by unfold letter; split <;> decide) (Nat.two_pow_pos _)
  rw [value,show k-4=i+j+e+z by omega]
  omega

theorem excluded {k : ℕ} (r : Pattern) (h : Spaced i j e) (hk : 4+i+j+e+z = k) :
    value r i j e z ∉ spectrum k := by
  intro hg
  obtain ⟨G,hG⟩ := mem_spectrum.mp hg
  obtain ⟨sz,eq⟩ := formula h r z
  have sep := gaps h r z
  have hn : 5 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; have := h.pos; omega
  have big : 3*2^(Fintype.card (Fin k)-4) < binarySum (digits r i j e z) := by
    rw [Fintype.card_fin,eq]
    exact large k r hk
  by_cases hb : bottom r = true
  · have hd : startsDouble (digits r i j e z) := by
      refine ⟨z,mem_put.mpr (.inl rfl),mem_put.mpr (.inr (.inl ⟨hb,rfl⟩)),?_⟩
      exact fun _ hi => below (room h r z).2.2.2 hi
    have hh := graph_bottom hn (hG.trans eq.symm) big sep (by split at sz <;> omega) hd
    split at sz <;> omega
  have hr : r = (false,false) := by
    rcases r with ⟨_|_,_|_⟩ <;> first | rfl | exact (hb rfl).elim
  subst r
  have he := graph_test hn (hG.trans eq.symm) big sep (by simpa using sz.ge)
  rw [eq] at he
  exact base_indivisible i j e z he

end CliqueCounts.Triples
