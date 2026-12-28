module

public import Review.CubeSectionProof.TripleCount
public import Review.CubeSectionExtraProof.Attached
public import Review.CubeSectionExtraProof.NoGraph

@[expose] public section
/-!
# Many graph counts above 1/2, 3/8, 1/4 and 3/16
-/
noncomputable section
namespace CliqueCounts.Triples
open Finset CubeSections Deletion
open scoped Classical

/-- Four letters, from the highest exponent to the lowest. -/
abbrev Word := Bool × Bool × Bool × Bool

def Word.value (w : Word) (i j e z : ℕ) : ℕ :=
  letter w.1*2^(i+j+e+z) + letter w.2.1*2^(j+z) + letter w.2.2.1*2^(i+z) + letter w.2.2.2*2^z

private def Word.digits (w : Word) (i j e z : ℕ) : Finset ℕ :=
  put z w.2.2.2 (put (i+z) w.2.2.1 (put (j+z) w.2.1 (put (i+j+e+z) w.1 ∅)))

variable {i j e z i' j' e' z' : ℕ}

private lemma Word.room (h : Spaced i j e) (w : Word) (z : ℕ) :
    Room (i+j+e+z) ∅ ∧ Room (j+z) (put (i+j+e+z) w.1 ∅) ∧
    Room (i+z) (put (j+z) w.2.1 (put (i+j+e+z) w.1 ∅)) ∧
    Room z (put (i+z) w.2.2.1 (put (j+z) w.2.1 (put (i+j+e+z) w.1 ∅))) := by
  obtain ⟨hi,hj,he⟩ := h
  have a : Room (i+j+e+z) ∅ := by simp [Room]
  have b := advance (a' := j+z) a w.1 (by omega)
  have c := advance (a' := i+z) b w.2.1 (by omega)
  exact ⟨a,b,c,advance c _ (by omega)⟩

private lemma Word.sum (h : Spaced i j e) (w : Word) (z : ℕ) :
    binarySum (w.digits i j e z) = w.value i j e z := by
  obtain ⟨a,b,c,d⟩ := w.room h z
  unfold Word.digits
  rw [(put_count d _).2,(put_count c _).2,(put_count b _).2,(put_count a _).2,
    show binarySum ∅ = 0 by simp [binarySum],Word.value]
  omega

lemma Word.recover {w w' : Word} (h : Spaced i j e) (h' : Spaced i' j' e')
    (eq : w.value i j e z = w'.value i' j' e' z') :
    w = w' ∧ i = i' ∧ j = j' ∧ e = e' ∧ z = z' := by
  rw [← w.sum h,← w'.sum h'] at eq
  obtain ⟨a,b,c,d⟩ := w.room h z
  obtain ⟨a',b',c',d'⟩ := w'.room h' z'
  obtain ⟨hz,h1,x⟩ := read_put d d' (Digits.unique eq)
  obtain ⟨hi,h2,x⟩ := read_put c c' x
  obtain ⟨hj,h3,x⟩ := read_put b b' x
  obtain ⟨he,h4,_⟩ := read_put a a' x
  exact ⟨Prod.ext h4 (Prod.ext h3 (Prod.ext h2 h1)),by omega,by omega,by omega,hz⟩

/-- Sizes with prescribed words are counted by three-element sets, up to one bit. -/
theorem Word.count (A : Finset Word) {k : ℕ} {T : Set ℕ} (hT : T.Finite)
    (h : ∀ w ∈ A, ∀ i j e z, Spaced i j e → 4+i+j+e+z = k → w.value i j e z ∈ T) :
    #A*(k-167).choose 3 ≤ 2*T.ncard := by
  let f : A × Selections k → Bool × ℕ := fun s =>
    ((shape s.2).flip,s.1.val.value (shape s.2).i (shape s.2).j (shape s.2).e (shape s.2).z)
  have inj : Function.Injective f := by
    rintro ⟨a,s⟩ ⟨b,t⟩ h
    obtain ⟨eq,hi,hj,he,hz⟩ := Word.recover (format s).1 (format t).1 (Prod.mk.inj h).2
    refine Prod.ext (Subtype.ext eq) (shape_inj ?_)
    have hf : (shape s).flip = (shape t).flip := (Prod.mk.inj h).1
    exact (congrArg₂ (fun a b => Shape.mk a b (shape s).e (shape s).z (shape s).flip) hi hj).trans
      (by rw [he,hz,hf])
  have sub : Set.range f ⊆ (Set.univ : Set Bool) ×ˢ T := by
    rintro _ ⟨s,rfl⟩
    exact ⟨Set.mem_univ _,h _ s.1.property _ _ _ _ (format s.2).1 (format s.2).2⟩
  have le := Set.ncard_le_ncard sub (Set.finite_univ.prod hT)
  rw [Set.ncard_prod,Set.ncard_univ,Set.ncard_range_of_injective inj,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_bool] at le
  simpa only [Selections,Fintype.card_prod,Fintype.card_coe,card_powersetCard,card_range] using le

def balancedWords : Finset Word :=
  {(true,false,false,false),(true,true,false,false),(true,false,true,false),(true,true,true,true)}

def freeWords : Finset Word := {(false,false,false,false)}

lemma balanced_graph {w : Word} (hw : w ∈ balancedWords) {k : ℕ} (h : 4+i+j+e+z = k) :
    w.value i j e z ∈ spectrum k := by
  have f (p q : Bool) := pair_word (f := i+j+e+z) (a := j) (b := i) (c := z) p q (by omega)
  rw [show i+j+e+z+4 = k by omega] at f
  simp only [balancedWords,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · simpa [Word.value,letter,flag] using f false false
  · simpa [Word.value,letter,flag] using f true false
  · simpa [Word.value,letter,flag] using f false true
  · simpa [Word.value,letter,flag] using f true true

lemma balanced_small {w : Word} (hw : w ∈ balancedWords) (h : Spaced i j e) :
    3*2^(i+j+e+z) ≤ w.value i j e z ∧ w.value i j e z < 4*2^(i+j+e+z) := by
  obtain ⟨hi,hj,he⟩ := h
  have a : 2^(j+z)*2^4 ≤ 2^(i+j+e+z) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : 2^(i+z)*2^4 ≤ 2^(i+j+e+z) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : 2^z*2^4 ≤ 2^(i+j+e+z) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have p := Nat.two_pow_pos (i+j+e+z)
  simp only [balancedWords,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> simp only [Word.value,letter,↓reduceIte,Bool.false_eq_true] <;>
    omega

lemma free_graph {w : Word} (hw : w ∈ freeWords) {k : ℕ} (h : 4+i+j+e+z = k+2) :
    w.value i j e z ∈ spectrum k := by
  have f := free_word (f := i+j+e+z) (a := j) (b := i) (c := z) (by omega)
  rw [show i+j+e+z+2 = k by omega] at f
  rw [mem_singleton.mp hw]
  simpa [Word.value,letter] using f

variable {k : ℕ} {α : ℝ}

theorem cubic_free (h : α ≤ 1/4) (hk : 2 ≤ k) :
    (k-165).choose 3 ≤ 2*({n ∈ graphTail k α | 2^(k-2) ≤ n}).ncard := by
  have fin : ({n ∈ graphTail k α | 2^(k-2) ≤ n}).Finite :=
    (linear_finite k α).subset fun _ h => graph_subset _ _ h.1
  have := Word.count freeWords (k := k+2) fin fun w hw i j e z hs hk => by
    have g := free_graph hw hk
    have big : 2^(k-2) ≤ w.value i j e z := by
      rw [show k-2 = i+j+e+z by omega,mem_singleton.mp hw,Word.value]
      simp only [letter,Bool.false_eq_true,↓reduceIte]
      omega
    exact ⟨⟨g,above_threshold (d := 2) (by linarith) (by omega) big⟩,big⟩
  simpa [freeWords] using this

theorem cubic_balanced (h : α ≤ 3/16) (hk : 4 ≤ k) :
    4*(k-167).choose 3 ≤ 2*({n ∈ graphTail k α | n < 2^(k-2)}).ncard := by
  have fin : ({n ∈ graphTail k α | n < 2^(k-2)}).Finite :=
    (linear_finite k α).subset fun _ h => graph_subset _ _ h.1
  have := Word.count balancedWords (k := k) fin fun w hw i j e z hs hk => by
    have g := balanced_graph hw hk
    obtain ⟨lo,hi⟩ := balanced_small (z := z) hw hs
    refine ⟨⟨g,?_⟩,?_⟩
    · have : (3:ℝ)*2^(i+j+e+z) ≤ w.value i j e z := by exact_mod_cast lo
      apply le_trans _ this
      rw [show k = i+j+e+z+4 by omega,pow_add]
      have : (0:ℝ) < 2^(i+j+e+z) := by positivity
      nlinarith
    · rw [show k-2 = i+j+e+z+2 by omega,pow_add]
      omega
  exact this

theorem graph_cubic (h : α ≤ 3/16) (hk : 4 ≤ k) :
    4*(k-167).choose 3 + (k-165).choose 3 ≤ 2*(graphTail k α).ncard := by
  have a := cubic_free (by linarith : α ≤ 1/4) (by omega : 2 ≤ k)
  have b := cubic_balanced h hk
  have fin : (graphTail k α).Finite := (linear_finite k α).subset (graph_subset _ _)
  have : ({n ∈ graphTail k α | n < 2^(k-2)}).ncard + ({n ∈ graphTail k α | 2^(k-2) ≤ n}).ncard ≤
      (graphTail k α).ncard := by
    rw [← Set.ncard_union_eq _ (fin.subset (Set.sep_subset ..)) (fin.subset (Set.sep_subset ..))]
    · exact Set.ncard_le_ncard (Set.union_subset (fun _ h => h.1) fun _ h => h.1) fin
    · rw [Set.disjoint_left]
      exact fun _ h k => h.2.not_ge k.2
  omega

/-- The graph counts above one quarter. -/
lemma star_mem (hk : 1 ≤ k) (h : α ≤ 1/2) {e : ℕ} (he : e < k) :
    2^(k-1)+2^e ∈ graphTail k α := by
  have g := star (f := k-1) (e := e) (by omega)
  rw [Nat.sub_add_cancel hk] at g
  exact ⟨g,above_threshold (d := 1) (by linarith) hk (Nat.le_add_right _ _)⟩

lemma pair_mem (hk : 3 ≤ k) (h : α ≤ 3/8) (b : Bool) {e : ℕ} (he : e ≤ k-3) :
    3*2^(k-3)+(1+2*flag b)*2^e ∈ graphTail k α := by
  have g := pair_star (f := k-3) b he
  rw [Nat.sub_add_cancel hk] at g
  refine ⟨g,?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel,pow_add]
  push_cast
  have : (0:ℝ) < 2^m := by positivity
  have : (0:ℝ) ≤ (1+2*flag b)*2^e := by positivity
  nlinarith

theorem graph_linear (hk : 1 ≤ k) (h : α ≤ 1/2) :
    k ≤ (graphTail k α).ncard := by
  have fin : (graphTail k α).Finite := (linear_finite k α).subset (graph_subset _ _)
  let A := (range k).image fun e => 2^(k-1)+2^e
  have hA : #A = k := by
    rw [card_image_of_injective,card_range]
    intro e e' h
    exact Nat.pow_right_injective le_rfl (Nat.add_left_cancel h)
  have sub : (A : Set ℕ) ⊆ graphTail k α := by
    intro n hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hn
    exact star_mem hk h (mem_range.mp he)
  have := Set.ncard_le_ncard sub fin
  rwa [Set.ncard_coe_finset,hA] at this

theorem graph_triple (hk : 5 ≤ k) (h : α ≤ 3/8) :
    3*k ≤ (graphTail k α).ncard + 8 := by
  have fin : (graphTail k α).Finite := (linear_finite k α).subset (graph_subset _ _)
  let A := (range k).image fun e => 2^(k-1)+2^e
  let B := (range (k-4)).image fun e => 3*2^(k-3)+1*2^e
  let C := (range (k-4)).image fun e => 3*2^(k-3)+3*2^e
  have inj {n a c : ℕ} (hc : 0 < c) : #((range n).image fun e => a+c*2^e) = n := by
    rw [card_image_of_injective,card_range]
    intro e e' h
    exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left hc (Nat.add_left_cancel h))
  have hA : #A = k := by simpa using inj (n := k) (a := 2^(k-1)) (c := 1) one_pos
  have hB : #B = k-4 := inj (by decide)
  have hC : #C = k-4 := inj (by decide)
  have small {e : ℕ} (he : e < k-4) : 2^e*4 ≤ 2^(k-3) := by
    have : 2^e*2^2 ≤ 2^(k-3) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have top : 2^(k-1) = 4*2^(k-3) := by
    rw [show k-1 = k-3+2 by omega,pow_add]; ring
  have bc : Disjoint B C := by
    rw [disjoint_left]
    intro n hb hc
    obtain ⟨e,_,rfl⟩ := mem_image.mp hb
    obtain ⟨e',_,h⟩ := mem_image.mp hc
    have : 3 ∣ 2^e := ⟨2^e',by omega⟩
    exact three_free e this
  have abc : Disjoint A (B ∪ C) := by
    rw [disjoint_left]
    intro n ha hb
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    have p := Nat.two_pow_pos e
    rcases mem_union.mp hb with hb|hb <;> obtain ⟨e',he',h⟩ := mem_image.mp hb <;>
      have := small (mem_range.mp he') <;> omega
  have sub : ((A ∪ (B ∪ C) : Finset ℕ) : Set ℕ) ⊆ graphTail k α := by
    intro n hn
    rcases mem_union.mp hn with hn|hn
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hn
      exact star_mem (by omega) (by linarith) (mem_range.mp he)
    rcases mem_union.mp hn with hn|hn <;> obtain ⟨e,he,rfl⟩ := mem_image.mp hn <;>
      have he := mem_range.mp he
    · simpa [flag] using pair_mem (by omega) h false (e := e) (by omega)
    · simpa [flag] using pair_mem (by omega) h true (e := e) (by omega)
  have := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset,card_union_of_disjoint abc,card_union_of_disjoint bc,hA,hB,hC] at this
  omega

end CliqueCounts.Triples
