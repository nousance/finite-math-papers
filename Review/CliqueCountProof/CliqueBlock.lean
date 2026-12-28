module

public import Review.CliqueCountProof.CliqueAddresses

@[expose] public section
/-!
# One block on a shared clique

W consists of the position and check vertices. The core is a disjoint
sum of the offset vertices, one set of witnesses per member of W,
and the data vertices. An edge of the last group records one bit.
-/
noncomputable section
namespace CliqueCounts.Addresses
open Finset
open scoped Classical

variable {W : Type} [Fintype W] [DecidableEq W] {q g a t : ℕ}

abbrev Shell (t : ℕ) (W : Type) := Fin t ⊕ W

abbrev Local (B : Addresses W q g) (a t : ℕ) :=
  Fin (a-g+(t-1)*q) ⊕ (Σ j : W, Fin (B.weight j)) ⊕ Fin q

def position (i : Fin t) (v : Fin q) := i.val * q + v.val

lemma position_eq {i j : Fin t} {u v : Fin q} :
    position i u = position j v ↔ i = j ∧ u = v := by
  refine ⟨fun he => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  have hm := congrArg (fun z => z % q) he
  dsimp only [position] at hm
  rw [add_comm,add_comm (j.val*q),Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] at hm
  obtain rfl := Fin.ext hm
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by have := u.isLt; omega)
    (Nat.add_right_cancel he)),rfl⟩

def shellGraph (t : ℕ) (W : Type) : SimpleGraph (Shell t W) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => x ≠ y
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := by constructor; rintro (x|x); exact id; exact fun h => h rfl

def block (B : Addresses W q g) (a t : ℕ) (w : Finset ℕ) : Part (B.Local a t) (Shell t W) where
  edges := shellGraph t W
  link
    | .inl d, .inl i => d.val < a-g+i.val*q
    | .inl _, .inr _ => True
    | .inr (.inl _), .inl _ => True
    | .inr (.inl d), .inr y => d.1 ≠ y
    | .inr (.inr v), .inl i => position i v ∈ w
    | .inr (.inr v), .inr y => y ∈ B.select v

theorem core_size (B : Addresses W q g) (ha : g ≤ a) (ht : 0 < t) :
    Fintype.card (B.Local a t) = a + (t+1)*q + g - 1 := by
  simp only [Local,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  have := B.total
  rw [Nat.sub_mul,one_mul,add_mul,one_mul]
  have h := Nat.le_mul_of_pos_left q ht
  omega

def choice (A : Type) (i : Fin t) (S : Finset W) : Finset (A ⊕ Shell t W) :=
  insert (.inr (.inl i)) (S.map (Function.Embedding.inr.trans Function.Embedding.inr))

omit [Fintype W] in
@[simp] lemma not_core_choice {A : Type} (d : A) (i : Fin t) (S : Finset W) :
    Sum.inl d ∉ choice A i S := by
  intro h
  rcases mem_insert.mp h with h|h
  · cases h
  · obtain ⟨x,_,hx⟩ := mem_map.mp h
    cases hx

omit [Fintype W] in
@[simp] lemma selector_choice {A : Type} (i j : Fin t) (S : Finset W) :
    Sum.inr (.inl j) ∈ choice A i S ↔ j = i := by
  rw [choice,mem_insert]
  simp only [Sum.inr.injEq,Sum.inl.injEq,or_iff_left_iff_imp]
  intro h
  obtain ⟨x,_,hx⟩ := mem_map.mp h
  cases hx

omit [Fintype W] in
@[simp] lemma slot_choice {A : Type} (i : Fin t) (S : Finset W) (x : W) :
    Sum.inr (.inr x) ∈ choice A i S ↔ x ∈ S := by
  rw [choice,mem_insert]
  simp only [Sum.inr.injEq,reduceCtorEq,false_or]
  exact mem_map' (Function.Embedding.inr.trans Function.Embedding.inr)

lemma choice_clique (B : Addresses W q g) (w : Finset ℕ) (i : Fin t) (S : Finset W) (a : ℕ) :
    choice (B.Local a t) i S ∈ outside (partGraph (B.block a t w))
      (core (B.Local a t) (Shell t W)) := by
  apply mem_outside.mpr
  constructor
  · rintro (d|j|x) hj (e|k|y) hk h <;>
      simp only [mem_coe,not_core_choice,selector_choice,slot_choice] at hj hk
    · exact (h (congrArg (fun z => Sum.inr (Sum.inl z)) (hj.trans hk.symm))).elim
    · trivial
    · trivial
    · exact fun eq => h (congrArg (fun z => Sum.inr (Sum.inr z)) eq)
  · apply disjoint_left.mpr
    rintro (d|y) h
    · exact (not_core_choice d i S h).elim
    · exact inr_core _

lemma at_choice {A : Type} [Fintype A] (P : Part A (Shell t W))
    (i : Fin t) (S : Finset W) :
    #(common (partGraph P) (core A _) (choice A i S)) =
      ∑ d, if P.link d (.inl i) ∧ (∀ x ∈ S, P.link d (.inr x)) then 1 else 0 := by
  rw [← card_filter]
  symm
  apply card_bij (fun d _ => Sum.inl d)
  · intro d hd
    obtain ⟨_,hi,hw⟩ := mem_filter.mp hd
    refine mem_common.mpr ⟨inl_core d,?_⟩
    rintro (e|j|x) h
    · exact (not_core_choice e i S h).elim
    · obtain rfl := (selector_choice ..).mp h
      exact hi
    · exact hw x ((slot_choice ..).mp h)
  · exact fun _ _ _ _ h => Sum.inl.inj h
  · intro z hz
    obtain ⟨hc,h⟩ := mem_common.mp hz
    obtain ⟨d,_,rfl⟩ := mem_map.mp hc
    refine ⟨d,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩
    · exact h (.inr (.inl i)) ((selector_choice ..).mpr rfl)
    · exact fun x hx => h (.inr (.inr x)) ((slot_choice ..).mpr hx)

private lemma count_cut {n k : ℕ} (h : k ≤ n) :
    (∑ d : Fin n, if d.val < k then 1 else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0)]
  have he : (range n).filter (· < k) = range k := by
    ext i
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun hi => hi.trans_le h
  rw [← card_filter,he,card_range]

theorem places (B : Addresses W q g) (ha : g ≤ a)
    (i : Fin t) (v : Fin q) (w : Finset ℕ) (hw : position i v ∉ w) :
    #(common (partGraph (B.block a t w)) (core _ _)
      (choice _ i (B.select v))) = a + position i v := by
  rw [at_choice,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have offset := count_cut (Nat.add_le_add_left
    (Nat.mul_le_mul_right q (show i.val ≤ t-1 by omega)) (a-g))
  have data : (∑ x : Fin q, if (B.block a t w).link (.inr (.inr x)) (.inl i) ∧
      (∀ j ∈ B.select v, (B.block a t w).link (.inr (.inr x)) (.inr j)) then 1 else 0) = 0 := by
    refine sum_eq_zero fun x _ => ite_eq_right ?_
    rintro ⟨hm,hx⟩
    obtain rfl := B.antichain v x (fun j hj => hx j hj)
    exact hw hm
  have missing : (∑ d : Σ j : W, Fin (B.weight j),
      if ∀ x ∈ B.select v, d.1 ≠ x then 1 else 0) = v.val + g := by
    rw [Fintype.sum_sigma,← B.missing]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ B.select v <;> simp [hj]
  rw [data]
  simp only [block,implies_true,and_true,true_and]
  rw [offset,missing]
  unfold position
  omega

end CliqueCounts.Addresses
