module

public import Review.CorankLowProof.FourRows

@[expose] public section

/-! # Linear forms that are signs on many sign vectors -/

noncomputable section
namespace CorankLow

open Finset Matrix
open scoped Classical

variable {r M : ℕ}

def joinE (S : Finset (Fin r)) :
    Col r ≃ (S → Bool) × ({a // ¬ a ∈ S} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun a : Fin r => a ∈ S) fun _ => Bool

theorem fiber_card (S : Finset (Fin r)) (K : Col r → Prop)
    (h : ∀ w, #(univ.filter fun u : S → Bool => K ((joinE S).symm (u, w))) ≤ M) :
    #(univ.filter K) ≤ M * 2^(r - #S) := by
  have e : #(univ.filter K) = #(univ.filter fun z => K ((joinE S).symm z)) := by
    refine card_equiv (joinE S) fun v => ?_
    simp
  rw [e]
  have : (univ.filter fun z => K ((joinE S).symm z)) ⊆ univ.biUnion fun w : {a // ¬ a ∈ S} → Bool =>
      (univ.filter fun u : S → Bool => K ((joinE S).symm (u, w))).image fun u => (u, w) := by
    rintro ⟨u, w⟩ hz
    exact mem_biUnion.2 ⟨w, mem_univ _, mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ _,
      (mem_filter.1 hz).2⟩, rfl⟩⟩
  refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ M fun w _ =>
    card_image_le.trans (h w)).trans_eq ?_)
  rw [mul_comm]
  congr 1
  simp [Fintype.card_subtype_compl]

theorem split_sum (S : Finset (Fin r)) (f : Fin r → ℝ) :
    ∑ i, f i = ∑ a : S, f a + ∑ a : {a // ¬ a ∈ S}, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ S)]
  congr!

theorem dot_join (S : Finset (Fin r)) (c : Fin r → ℝ) (u : S → Bool) (w : {a // ¬ a ∈ S} → Bool) :
    c ⬝ᵥ vec ((joinE S).symm (u, w)) = ∑ a : S, c a * sg (u a) + ∑ a : {a // ¬ a ∈ S}, c a * sg (w a) := by
  rw [dotProduct, split_sum S]
  have e := (joinE S).apply_symm_apply (u, w)
  have e1 (a : S) : (joinE S).symm (u, w) a = u a := congrFun (congrArg Prod.fst e) a
  have e2 (a : {a // ¬ a ∈ S}) : (joinE S).symm (u, w) a = w a := congrFun (congrArg Prod.snd e) a
  congr 1
  · exact sum_congr rfl fun a _ => by rw [vec, e1]
  · exact sum_congr rfl fun a _ => by rw [vec, e2]

def Sign (x : ℝ) : Prop := x = 1 ∨ x = -1

theorem Sign.neg {x : ℝ} (h : Sign x) : Sign (-x) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · left; ring

/-- A set on which the values differ meets two levels at most twice. -/
theorem two_levels {α : Type} (C : Finset α) (g : α → ℝ) (t : ℝ)
    (inj : ∀ x ∈ C, ∀ y ∈ C, g x = g y → x = y) : #(C.filter fun x => Sign (g x + t)) ≤ 2 := by
  refine (card_le_card_of_injOn (t := ({1 - t, -1 - t} : Finset ℝ)) g ?_ ?_).trans card_le_two
  · intro x hx
    rcases (mem_filter.1 (mem_coe.1 hx)).2 with h | h
    · exact mem_coe.2 (mem_insert.2 (Or.inl (by linarith)))
    · exact mem_coe.2 (mem_insert.2 (Or.inr (mem_singleton.2 (by linarith))))
  · exact fun x hx y hy e => inj x (mem_filter.1 (mem_coe.1 hx)).1 y (mem_filter.1 (mem_coe.1 hy)).1 e

/-- Six chains cover the subsets of four elements, and each meets the two levels at most twice. -/
theorem four_pos {c : Fin 4 → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    #(univ.filter fun u : Fin 4 → Bool => Sign (∑ i, c i * sg (u i) + t)) ≤ 10 := by
  let g : (Fin 4 → Bool) → ℝ := fun u => ∑ i, c i * sg (u i)
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  let P : (Fin 4 → Bool) → Prop := fun u => Sign (g u + t)
  let C1 : Finset (Fin 4 → Bool) := {![false,false,false,false], ![true,false,false,false],
    ![true,true,false,false], ![true,true,true,false], ![true,true,true,true]}
  let C2 : Finset (Fin 4 → Bool) := {![false,true,false,false], ![false,true,true,false],
    ![false,true,true,true]}
  let C3 : Finset (Fin 4 → Bool) := {![false,false,true,false], ![true,false,true,false],
    ![true,false,true,true]}
  let C4 : Finset (Fin 4 → Bool) := {![false,false,false,true], ![true,false,false,true],
    ![true,true,false,true]}
  let C5 : Finset (Fin 4 → Bool) := {![false,true,false,true]}
  let C6 : Finset (Fin 4 → Bool) := {![false,false,true,true]}
  have cover : (univ : Finset (Fin 4 → Bool)) = C1 ∪ (C2 ∪ (C3 ∪ (C4 ∪ (C5 ∪ C6)))) := by decide
  have i1 : #(C1.filter P) ≤ 2 := two_levels C1 g t fun x hx y hy e => by
    simp only [C1, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (simp [g, Fin.sum_univ_four, sg] at e; linarith)
  have i2 : #(C2.filter P) ≤ 2 := two_levels C2 g t fun x hx y hy e => by
    simp only [C2, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | rfl
      | (simp [g, Fin.sum_univ_four, sg] at e; linarith)
  have i3 : #(C3.filter P) ≤ 2 := two_levels C3 g t fun x hx y hy e => by
    simp only [C3, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | rfl
      | (simp [g, Fin.sum_univ_four, sg] at e; linarith)
  have i4 : #(C4.filter P) ≤ 2 := two_levels C4 g t fun x hx y hy e => by
    simp only [C4, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | rfl
      | (simp [g, Fin.sum_univ_four, sg] at e; linarith)
  have i5 : #(C5.filter P) ≤ 1 := (card_filter_le _ _).trans (card_singleton _).le
  have i6 : #(C6.filter P) ≤ 1 := (card_filter_le _ _).trans (card_singleton _).le
  change #(univ.filter P) ≤ 10
  rw [cover, filter_union, filter_union, filter_union, filter_union, filter_union]
  have a := card_union_le (C5.filter P) (C6.filter P)
  have b := card_union_le (C4.filter P) (C5.filter P ∪ C6.filter P)
  have c := card_union_le (C3.filter P) (C4.filter P ∪ (C5.filter P ∪ C6.filter P))
  have d := card_union_le (C2.filter P) (C3.filter P ∪ (C4.filter P ∪ (C5.filter P ∪ C6.filter P)))
  have e := card_union_le (C1.filter P)
    (C2.filter P ∪ (C3.filter P ∪ (C4.filter P ∪ (C5.filter P ∪ C6.filter P))))
  omega

theorem four_any {c : Fin 4 → ℝ} (hc : ∀ i, c i ≠ 0) (t : ℝ) :
    #(univ.filter fun u : Fin 4 → Bool => Sign (∑ i, c i * sg (u i) + t)) ≤ 10 := by
  refine le_trans (le_of_eq ?_) (four_pos (c := fun i => |c i|) (fun i => abs_pos.2 (hc i)) t)
  let f : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun u i => xor (decide (c i < 0)) (u i)
      invFun := fun u i => xor (decide (c i < 0)) (u i)
      left_inv := fun u => by simp
      right_inv := fun u => by simp }
  refine card_equiv f fun u => ?_
  have : ∑ i, |c i| * sg (f u i) = ∑ i, c i * sg (u i) := sum_congr rfl fun i _ => by
    change |c i| * sg (xor (decide (c i < 0)) (u i)) = _
    rw [sg_xor]
    by_cases h : c i < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (not_lt.1 h)]
  simp [this]

theorem four_words : ∀ u v : Fin 3 → Bool, (u ≠ v ∧ u ≠ fun i => !(v i)) →
    #({u, fun i => !(u i), v, fun i => !(v i)} : Finset (Fin 3 → Bool)) = 4 := by decide

theorem Sign.iff_neg {x : ℝ} : Sign (-x) ↔ Sign x := ⟨fun h => by simpa using h.neg, Sign.neg⟩

theorem solve_three {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (a : Sign (-x + y + z))
    (b : Sign (x + -y + z)) (c : Sign (x + y + -z)) : Sign x ∧ Sign y ∧ Sign z := by
  have ex : x = ((x + -y + z) + (x + y + -z))/2 := by ring
  have ey : y = ((-x + y + z) + (x + y + -z))/2 := by ring
  have ez : z = ((-x + y + z) + (x + -y + z))/2 := by ring
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    rw [b, c] at ex <;> rw [a, c] at ey <;> rw [a, b] at ez <;> norm_num at ex ey ez <;>
    first
    | exact absurd ex hx
    | exact absurd ey hy
    | exact ⟨Or.inl ex, Or.inl ey, Or.inl ez⟩
    | exact ⟨Or.inr ex, Or.inr ey, Or.inr ez⟩

theorem three_any {c : Fin 3 → ℝ} (hc : ∀ i, c i ≠ 0)
    (h : 5 < #(univ.filter fun u : Fin 3 → Bool => Sign (∑ i, c i * sg (u i)))) :
    ∀ i, Sign (c i) := by
  let P : (Fin 3 → Bool) → Prop := fun u => Sign (∑ i, c i * sg (u i))
  have neg (u : Fin 3 → Bool) (hu : ¬ P u) : ¬ P fun i => !(u i) := fun p => hu <| by
    have := p.neg
    simpa only [sg_not, mul_neg, sum_neg_distrib, neg_neg] using this
  have two (u v : Fin 3 → Bool) (huv : u ≠ v ∧ u ≠ fun i => !(v i)) : P u ∨ P v := by
    by_contra! no
    have s : ({u, fun i => !(u i), v, fun i => !(v i)} : Finset (Fin 3 → Bool)) ⊆
        univ.filter fun u => ¬ P u := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact no.1
      · exact neg _ no.1
      · exact no.2
      · exact neg _ no.2
    have k := card_le_card s
    have k4 : #({u, fun i => !(u i), v, fun i => !(v i)} : Finset (Fin 3 → Bool)) = 4 := four_words u v huv
    have t := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3 → Bool))) P
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at t
    change 5 < #(univ.filter P) at h
    omega
  have v0 : P ![false,false,false] ↔ Sign (c 0 + c 1 + c 2) := by simp [P, Fin.sum_univ_three, sg]
  have v1 : P ![true,false,false] ↔ Sign (-c 0 + c 1 + c 2) := by simp [P, Fin.sum_univ_three, sg]
  have v2 : P ![false,true,false] ↔ Sign (c 0 + -c 1 + c 2) := by simp [P, Fin.sum_univ_three, sg]
  have v3 : P ![false,false,true] ↔ Sign (c 0 + c 1 + -c 2) := by simp [P, Fin.sum_univ_three, sg]
  have a01 := two ![false,false,false] ![true,false,false] (by decide)
  have a02 := two ![false,false,false] ![false,true,false] (by decide)
  have a03 := two ![false,false,false] ![false,false,true] (by decide)
  have a12 := two ![true,false,false] ![false,true,false] (by decide)
  have a13 := two ![true,false,false] ![false,false,true] (by decide)
  have a23 := two ![false,true,false] ![false,false,true] (by decide)
  rw [v0, v1] at a01
  rw [v0, v2] at a02
  rw [v0, v3] at a03
  rw [v1, v2] at a12
  rw [v1, v3] at a13
  rw [v2, v3] at a23
  have h0 := hc 0
  have h1 := hc 1
  have fin (A : Sign (c 0) ∧ Sign (c 1) ∧ Sign (c 2)) : ∀ i, Sign (c i) := by
    intro i; fin_cases i
    · exact A.1
    · exact A.2.1
    · exact A.2.2
  apply fin
  have key : (Sign (c 0 + c 1 + c 2) ∧ Sign (-c 0 + c 1 + c 2) ∧ Sign (c 0 + -c 1 + c 2)) ∨
      (Sign (c 0 + c 1 + c 2) ∧ Sign (-c 0 + c 1 + c 2) ∧ Sign (c 0 + c 1 + -c 2)) ∨
      (Sign (c 0 + c 1 + c 2) ∧ Sign (c 0 + -c 1 + c 2) ∧ Sign (c 0 + c 1 + -c 2)) ∨
      (Sign (-c 0 + c 1 + c 2) ∧ Sign (c 0 + -c 1 + c 2) ∧ Sign (c 0 + c 1 + -c 2)) := by
    clear h two neg fin
    rcases a01 with x | x
    · rcases a12 with y | y
      · rcases a23 with z | z
        · exact Or.inl ⟨x, y, z⟩
        · exact Or.inr (Or.inl ⟨x, y, z⟩)
      · rcases a13 with z | z
        · exact Or.inl ⟨x, z, y⟩
        · exact Or.inr (Or.inr (Or.inl ⟨x, y, z⟩))
    · rcases a02 with y | y
      · rcases a23 with z | z
        · exact Or.inl ⟨y, x, z⟩
        · exact Or.inr (Or.inl ⟨y, x, z⟩)
      · rcases a03 with z | z
        · exact Or.inl ⟨z, x, y⟩
        · exact Or.inr (Or.inr (Or.inr ⟨x, y, z⟩))
  rcases key with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · have := solve_three (z := -c 2) h0 h1 (Sign.iff_neg.1 (by convert z using 1; ring))
      (Sign.iff_neg.1 (by convert y using 1; ring)) (by convert x using 1; ring)
    exact ⟨this.1, this.2.1, Sign.iff_neg.1 this.2.2⟩
  · have := solve_three (z := c 2) h0 (neg_ne_zero.2 h1) (Sign.iff_neg.1 (by convert z using 1; ring))
      (by convert x using 1; ring) (Sign.iff_neg.1 (by convert y using 1; ring))
    exact ⟨this.1, Sign.iff_neg.1 this.2.1, this.2.2⟩
  · have := solve_three (z := c 2) (neg_ne_zero.2 h0) h1 (by convert x using 1; ring)
      (Sign.iff_neg.1 (by convert z using 1; ring)) (Sign.iff_neg.1 (by convert y using 1; ring))
    exact ⟨Sign.iff_neg.1 this.1, this.2.1, this.2.2⟩
  · exact solve_three h0 h1 x y z

/-- A form that is a sign on more than `5/8` of all sign vectors is a sign or has three
coefficients, all of them signs. -/
theorem form {c : Fin r → ℝ} {A : Finset (Col r)} (hA : 5 * 2^r < 8 * #A)
    (h : ∀ v ∈ A, Sign (c ⬝ᵥ vec v)) (no : ∀ k, ∀ e : Bool, c ≠ sg e • Pi.single k 1) :
    ∃ S : Finset (Fin r), #S = 3 ∧ ∃ e : Col r, c = fun k => if k ∈ S then sg (e k) else 0 := by
  let S := univ.filter fun k => c k ≠ 0
  have hS (k) : k ∈ S ↔ c k ≠ 0 := by simp [S]
  have sub : A ⊆ univ.filter fun v => Sign (c ⬝ᵥ vec v) := fun v hv =>
    mem_filter.2 ⟨mem_univ _, h v hv⟩
  have le := card_le_card sub
  have pw {s : ℕ} (hs : s ≤ r) : 2^r = 2^s * 2^(r - s) := by rw [← pow_add]; congr 1; omega
  have cr (X : Finset (Fin r)) : #X ≤ r := by simpa using card_le_univ X
  -- reindexing the part of the form on a set of places
  have re {X : Finset (Fin r)} {s : ℕ} (hX : #X = s) (t : ℝ) :
      #(univ.filter fun u : X → Bool => Sign (∑ a : X, c a * sg (u a) + t)) =
      #(univ.filter fun u : Fin s → Bool =>
        Sign (∑ i, c ((X.equivFinOfCardEq hX).symm i) * sg (u i) + t)) := by
    let e := X.equivFinOfCardEq hX
    refine card_equiv (e.arrowCongr (Equiv.refl _)) fun u => ?_
    simp only [mem_filter, mem_univ, true_and]
    rw [← e.sum_comp]
    simp [e]
  rcases lt_trichotomy #S 3 with lt | eq | gt
  · exfalso
    have c3 : #S = 0 ∨ #S = 1 ∨ #S = 2 := by omega
    rcases c3 with z | o | t
    · have : A = ∅ := eq_empty_of_forall_notMem fun v hv => by
        have c0 : c = 0 := funext fun k => by
          by_contra ne
          have := (hS k).2 ne
          rw [card_eq_zero.1 z] at this
          exact notMem_empty _ this
        rcases h v hv with e | e <;> rw [c0, zero_dotProduct] at e <;> norm_num at e
      rw [this, card_empty] at hA
      omega
    · obtain ⟨k, hk⟩ := card_eq_one.1 o
      have ck : c = c k • Pi.single k 1 := funext fun j => by
        by_cases e : j = k
        · subst e; simp
        · have : j ∉ S := by rw [hk, mem_singleton]; exact e
          rw [hS, not_not] at this
          simp [this, Pi.single_eq_of_ne e]
      have : A.Nonempty := by rw [← card_pos]; omega
      obtain ⟨v, hv⟩ := this
      have := h v hv
      rw [ck, smul_dotProduct, single_one_dotProduct, smul_eq_mul] at this
      have sk : Sign (c k) := by
        rcases sg_or (v k) with x | x
        · change Sign (c k * sg (v k)) at this
          rwa [x, mul_one] at this
        · change Sign (c k * sg (v k)) at this
          rw [x] at this
          have := this.neg
          rwa [mul_neg, mul_one, neg_neg] at this
      exact no k (bitOf (c k)) (by rw [sg_bitOf sk]; exact ck)
    · have b := fiber_card (M := 2) S (fun v => Sign (c ⬝ᵥ vec v)) fun w => by
        simp only [dot_join]
        have z : ∑ a : {a // ¬ a ∈ S}, c a * sg (w a) = 0 := sum_eq_zero fun a _ => by
          have := a.2
          rw [hS, not_not] at this
          rw [this, zero_mul]
        rw [z, re t]
        set d : Fin 2 → ℝ := fun i => c ((S.equivFinOfCardEq t).symm i) with hd
        have dn (i) : d i ≠ 0 := (hS _).1 ((S.equivFinOfCardEq t).symm i).2
        simp only [add_zero, Fin.sum_univ_two]
        by_contra! big
        have d0 := dn 0
        have d1 := dn 1
        by_cases x : Sign (d 0 + d 1)
        · by_cases y : Sign (d 0 - d 1)
          · rcases x with x | x <;> rcases y with y | y
            · exact d1 (by linarith)
            · exact d0 (by linarith)
            · exact d0 (by linarith)
            · exact d1 (by linarith)
          · have : (univ.filter fun u : Fin 2 → Bool => Sign (d 0 * sg (u 0) + d 1 * sg (u 1))) ⊆
                {![false,false], ![true,true]} := by
              intro u hu
              have hu := (mem_filter.1 hu).2
              have eu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
              rw [eu]
              cases h0 : u 0 <;> cases h1 : u 1 <;> rw [h0, h1] at hu
              · simp
              · exact absurd (by simpa [sub_eq_add_neg] using hu) y
              · refine absurd ?_ y
                have := hu.neg
                simpa [sub_eq_add_neg, add_comm] using this
              · simp
            exact absurd ((card_le_card this).trans card_le_two) (not_le.2 big)
        · have : (univ.filter fun u : Fin 2 → Bool => Sign (d 0 * sg (u 0) + d 1 * sg (u 1))) ⊆
                {![false,true], ![true,false]} := by
              intro u hu
              have hu := (mem_filter.1 hu).2
              have eu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
              rw [eu]
              cases h0 : u 0 <;> cases h1 : u 1 <;> rw [h0, h1] at hu
              · exact absurd (by simpa using hu) x
              · simp
              · simp
              · refine absurd ?_ x
                have := hu.neg
                simpa [add_comm] using this
          exact absurd ((card_le_card this).trans card_le_two) (not_le.2 big)
      rw [t] at b
      have := pw (s := 2) (t ▸ cr S)
      omega
  · refine ⟨S, eq, fun k => bitOf (c k), ?_⟩
    have ze : ∀ v, c ⬝ᵥ vec v = ∑ a : S, c a * sg (v a) := fun v => by
      rw [dotProduct, split_sum S]
      rw [sum_eq_zero (s := (univ : Finset {a // ¬ a ∈ S})) fun a _ => ?_, add_zero]
      · rfl
      · have := a.2
        rw [hS, not_not] at this
        rw [this, zero_mul]
    simp only [ze] at le
    rw [local_card S fun u : S → Bool => Sign (∑ a : S, c a * sg (u a)), eq] at le
    have r3 := re eq 0
    simp only [add_zero] at r3
    rw [r3] at le
    have p := pw (s := 3) (eq ▸ cr S)
    have k := three_any (c := fun i => c ((S.equivFinOfCardEq eq).symm i))
      (fun i => (hS _).1 ((S.equivFinOfCardEq eq).symm i).2) (by
        by_contra! m
        have := Nat.mul_le_mul_right (2^(r-3)) m
        omega)
    funext a
    split_ifs with ha
    · have := k (S.equivFinOfCardEq eq ⟨a, ha⟩)
      rw [Equiv.symm_apply_apply] at this
      exact (sg_bitOf this).symm
    · rwa [hS, not_not] at ha
  · exfalso
    obtain ⟨X, hX, h4⟩ := exists_subset_card_eq (show 4 ≤ #S from gt)
    have b := fiber_card (M := 10) X (fun v => Sign (c ⬝ᵥ vec v)) fun w => by
      simp only [dot_join]
      rw [re h4]
      exact four_any (fun i => (hS _).1 (hX ((X.equivFinOfCardEq h4).symm i).2)) _
    rw [h4] at b
    have := pw (s := 4) (h4 ▸ cr X)
    omega

/-- The sign vectors that agree with `e` on `S` up to sign. -/
def Forb (S : Finset (Fin r)) (e : Col r) : Finset (Col r) :=
  univ.filter fun v => ∃ t : Bool, ∀ a ∈ S, v a = xor t (e a)

theorem Forb_card {S : Finset (Fin r)} (hS : #S = 3) (e : Col r) : #(Forb S e) = 2 * 2^(r-3) := by
  have : Forb S e = univ.filter fun v : Col r =>
      (fun u : S → Bool => ∃ t : Bool, ∀ a : S, u a = xor t (e a)) fun a => v a.1 := by
    ext v; simp [Forb]
  rw [this]
  have lc := local_card S fun u : S → Bool => ∃ t : Bool, ∀ a : S, u a = xor t (e a)
  rw [hS] at lc
  refine Eq.trans (by congr!) (lc.trans ?_)
  congr 1
  have ne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha⟩ := ne
  have : (univ.filter fun u : S → Bool => ∃ t : Bool, ∀ a : S, u a = xor t (e a)) =
      {(fun a : S => e a), fun a : S => !(e a)} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨t, h⟩
      cases t
      · left; funext a; simpa using h a
      · right; funext a; simpa using h a
    · rintro (rfl | rfl)
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
  have two : #({(fun a : S => e a), fun a : S => !(e a)} : Finset (S → Bool)) = 2 := by
    refine card_pair fun h => ?_
    have := congrFun h ⟨a, ha⟩
    simp at this
  rw [← two, ← this]
  congr!

theorem Forb_dot {S : Finset (Fin r)} (hS : #S = 3) (e : Col r) {v : Col r} (hv : v ∈ Forb S e) :
    ¬ Sign ((fun k => if k ∈ S then sg (e k) else 0) ⬝ᵥ vec v) := by
  obtain ⟨t, h⟩ := (mem_filter.1 hv).2
  have : (fun k => if k ∈ S then sg (e k) else 0) ⬝ᵥ vec v = 3 * sg t := by
    rw [dotProduct]
    simp only [ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, sum_congr rfl (g := fun _ => sg t)]
    · rw [sum_const, hS]; simp
    · intro a ha
      rw [vec, h a ha, sg_xor]
      linear_combination sg t * sg_sq (e a)
  rw [this]
  rintro (h | h) <;> cases t <;> norm_num [sg] at h

/-- Two different forms of this kind are signs together on at most `5/8` of all sign vectors. -/
theorem two_forms {S S' : Finset (Fin r)} (hS : #S = 3) (hS' : #S' = 3) {e e' : Col r}
    {A : Finset (Col r)} (hA : 5 * 2^r < 8 * #A)
    (h : ∀ v ∈ A, Sign ((fun k => if k ∈ S then sg (e k) else 0) ⬝ᵥ vec v))
    (h' : ∀ v ∈ A, Sign ((fun k => if k ∈ S' then sg (e' k) else 0) ⬝ᵥ vec v)) :
    S = S' ∧ ∃ t : Bool, ∀ a ∈ S, e a = xor t (e' a) := by
  by_contra no
  have three : 3 ≤ r := by
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  have inter : #(Forb S e ∩ Forb S' e') ≤ 2^(r-3) := by
    by_cases s : S = S'
    · subst s
      have : Forb S e ∩ Forb S e' = ∅ := eq_empty_of_forall_notMem fun v hv => by
        obtain ⟨a, b⟩ := mem_inter.1 hv
        obtain ⟨t, a⟩ := (mem_filter.1 a).2
        obtain ⟨t', b⟩ := (mem_filter.1 b).2
        refine no ⟨rfl, xor t t', fun x hx => ?_⟩
        have := (a x hx).symm.trans (b x hx)
        revert this
        cases t <;> cases t' <;> cases e x <;> cases e' x <;> decide
      rw [this, card_empty]
      exact Nat.zero_le _
    · obtain ⟨i, hi, hn⟩ : ∃ i ∈ S', i ∉ S := by
        by_contra! sub
        exact s (eq_of_subset_of_card_le sub (by omega)).symm
      let fl : Col r → Col r := fun v => Function.update v i (!(v i))
      have flinj : Function.Injective fl := fun v w h => by
        funext x
        have hx := congrFun h x
        by_cases e : x = i
        · subst e
          simpa [fl] using hx
        · simpa [fl, Function.update_of_ne e] using hx
      have sub : (Forb S e ∩ Forb S' e').image fl ⊆ Forb S e \ Forb S' e' := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
        obtain ⟨a, b⟩ := mem_inter.1 hv
        obtain ⟨t, a⟩ := (mem_filter.1 a).2
        obtain ⟨t', b⟩ := (mem_filter.1 b).2
        refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, t, fun x hx => ?_⟩, fun q => ?_⟩
        · have : x ≠ i := fun e => hn (e ▸ hx)
          rw [← a x hx]
          exact Function.update_of_ne this _ _
        · obtain ⟨u, q⟩ := (mem_filter.1 q).2
          obtain ⟨j, hj, ji⟩ := exists_mem_ne (show 1 < #S' by omega) i
          have q1 := q j hj
          have q2 := q i hi
          have b1 := b j hj
          have b2 := b i hi
          change Function.update v i (!(v i)) j = _ at q1
          change Function.update v i (!(v i)) i = _ at q2
          rw [Function.update_of_ne ji] at q1
          rw [Function.update_self, b2] at q2
          rw [b1] at q1
          revert q1 q2
          cases t' <;> cases u <;> cases e' i <;> cases e' j <;> decide
      have k := card_le_card sub
      rw [card_image_of_injective _ flinj] at k
      have := card_sdiff_add_card_inter (Forb S e) (Forb S' e')
      rw [Forb_card hS] at this
      omega
  have dis : Disjoint A (Forb S e ∪ Forb S' e') := by
    rw [disjoint_right]
    intro v hv hvA
    rcases mem_union.1 hv with q | q
    · exact Forb_dot hS e q (h v hvA)
    · exact Forb_dot hS' e' q (h' v hvA)
  have t := card_le_univ (A ∪ (Forb S e ∪ Forb S' e'))
  rw [card_union_of_disjoint dis] at t
  have u := card_union_add_card_inter (Forb S e) (Forb S' e')
  rw [Forb_card hS, Forb_card hS'] at u
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at t
  have p : 2^r = 2^3 * 2^(r-3) := by rw [← pow_add]; congr 1; omega
  omega

end CorankLow
