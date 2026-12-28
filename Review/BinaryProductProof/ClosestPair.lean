module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Closest pairs of sign columns

The first projection of the private product draft, with both orientations
of the columns retained. The rows need only be distinct. No maximality or
prior binary product theorem is assumed.

The row capacity argument adapts the basis restriction in
`FiniteMath/Corank/SignExact.lean` to arbitrary finite index types.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

variable {I : Type} [Fintype I]

def IsSign (x : ℝ) : Prop := x = 1 ∨ x = -1

def Signs (B : Finset (I → ℝ)) : Prop := ∀ f ∈ B, ∀ i, IsSign (f i)

def Closed (B : Finset (I → ℝ)) : Prop := ∀ f ∈ B, -f ∈ B

def Separates (B : Finset (I → ℝ)) : Prop :=
  ∀ i j, (∀ f ∈ B, f i = f j) → i = j

def space (B : Finset (I → ℝ)) := Submodule.span ℝ (B : Set (I → ℝ))

def dim (B : Finset (I → ℝ)) := finrank ℝ (space B)

lemma sign_ne_zero {x : ℝ} (h : IsSign x) : x ≠ 0 := by
  rcases h with rfl | rfl <;> simp

lemma sign_neg_of_ne {x y : ℝ} (hx : IsSign x) (hy : IsSign y) (h : x ≠ y) :
    x = -y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

lemma sign_bit {x y : ℝ} (hx : IsSign x) (hy : IsSign y)
    (eq : decide (x = 1) = decide (y = 1)) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

/-- Restrict to a basis of the column set. -/
lemma row_bound {B : Finset (I → ℝ)} (hs : Signs B) (hd : Separates B) :
    Fintype.card I ≤ 2 ^ dim B := by
  obtain ⟨b, hb, hspan, hlin⟩ := exists_linearIndependent ℝ (B : Set (I → ℝ))
  let : Fintype b := (B.finite_toSet.subset hb).fintype
  have hcard := finrank_span_eq_card hlin
  rw [Subtype.range_val, hspan] at hcard
  let code : I → b → Bool := fun i u => decide (u.val i = 1)
  have inj : Function.Injective code := by
    intro i j e
    have same (v : I → ℝ) (hv : v ∈ Submodule.span ℝ b) : v i = v j := by
      induction hv using Submodule.span_induction with
      | mem v hv => exact sign_bit (hs v (hb hv) i) (hs v (hb hv) j) (congrFun e ⟨v, hv⟩)
      | zero => rfl
      | add v w _ _ hv hw => simp only [Pi.add_apply, hv, hw]
      | smul a v _ hv => simp only [Pi.smul_apply, hv]
    refine hd i j fun f hf => same f ?_
    rw [hspan]
    exact Submodule.subset_span hf
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_fun, Fintype.card_bool, ← hcard] at h
  exact h

/-- Transpose the table to bound the number of columns. -/
lemma col_bound {B : Finset (I → ℝ)} (hs : Signs B) :
    #B ≤ 2 ^ dim B := by
  let M : Matrix I B ℝ := Matrix.of fun i f => f.val i
  let C := (univ : Finset I).image M.row
  have hc : Signs C := by
    intro f hf u
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    exact hs u.val u.property i
  have hsep : Separates C := by
    intro f g h
    apply Subtype.ext
    funext i
    exact h (M.row i) (mem_image_of_mem _ (mem_univ _))
  have h := row_bound hc hsep
  have eq : dim C = dim B := by
    have hr : Set.range M.col = (B : Set (I → ℝ)) := by
      change Set.range (fun f : B => f.val) = _
      exact Subtype.range_val
    unfold dim space C
    rw [coe_image, coe_univ, Set.image_univ, Matrix.finrank_span_range_row,
      ← Matrix.finrank_span_range_col, hr]
  rwa [Fintype.card_coe, eq] at h

def restrict (s : Finset I) : (I → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun f i := f i.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def project (s : Finset I) (B : Finset (I → ℝ)) := B.image (restrict s)

omit [Fintype I] in
lemma signs_project {B : Finset (I → ℝ)} (s : Finset I) (h : Signs B) :
    Signs (project s B) := by
  intro f hf i
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hf
  exact h b hb i.val

omit [Fintype I] in
lemma closed_project {B : Finset (I → ℝ)} (s : Finset I) (h : Closed B) :
    Closed (project s B) := by
  intro f hf
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨-b, h b hb, rfl⟩

omit [Fintype I] in
lemma separates_project {B : Finset (I → ℝ)} (s : Finset I) (h : Separates B) :
    Separates (project s B) := by
  intro i j he
  apply Subtype.ext
  exact h i.val j.val fun b hb => he (restrict s b) (mem_image_of_mem _ hb)

def projection (s : Finset I) (B : Finset (I → ℝ)) :=
  (restrict s).domRestrict (space B)

lemma rank_nullity (s : Finset I) (B : Finset (I → ℝ)) :
    dim (project s B) + finrank ℝ (LinearMap.ker (projection s B)) = dim B := by
  have h := (projection s B).finrank_range_add_finrank_ker
  have eq : LinearMap.range (projection s B) = space (project s B) := by
    unfold projection space project
    rw [LinearMap.range_domRestrict, Submodule.map_span, coe_image]
  rwa [eq] at h

def disagreements (f g : I → ℝ) := univ.filter fun i => f i ≠ g i

@[simp] lemma mem_disagreements (i : I) (f g : I → ℝ) :
    i ∈ disagreements f g ↔ f i ≠ g i := by
  simp [disagreements]

/-- Select a shortest nonempty mask among oriented columns. -/
structure Closest (B : Finset (I → ℝ)) (s : Finset I) : Prop where
  attained : ∃ f ∈ B, ∃ g ∈ B, f ≠ g ∧ s = disagreements f g
  least : ∀ f ∈ B, ∀ g ∈ B, f ≠ g → #s ≤ #(disagreements f g)

lemma exists_closest {B : Finset (I → ℝ)} (h : 2 < #B) :
    ∃ s, Closest B s := by
  let pairs := (B ×ˢ B).filter fun p => p.1 ≠ p.2
  have ne : pairs.Nonempty := by
    obtain ⟨f, hf, g, hg, hfg⟩ := one_lt_card.mp (show 1 < #B by omega)
    exact ⟨(f, g), mem_filter.mpr ⟨mem_product.mpr ⟨hf, hg⟩, hfg⟩⟩
  obtain ⟨⟨f,g⟩, mem, least⟩ :=
    exists_min_image pairs (fun p => #(disagreements p.1 p.2)) ne
  obtain ⟨mem, diff⟩ := mem_filter.mp mem
  obtain ⟨hf,hg⟩ := mem_product.mp mem
  refine ⟨disagreements f g, ⟨f,hf,g,hg,diff,rfl⟩, ?_⟩
  intro u hu v hv huv
  exact least (u,v) (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,huv⟩)

variable {B : Finset (I → ℝ)} {s : Finset I}

lemma Closest.nonempty (h : Closest B s) : s.Nonempty := by
  obtain ⟨f, _, g, _, hne, rfl⟩ := h.attained
  by_contra h
  apply hne
  funext i
  by_contra diff
  exact h ⟨i, (mem_disagreements i f g).mpr diff⟩

lemma Closest.small (h : Closest B s) (hs : Signs B) (hc : Closed B)
    (hb : 2 < #B) : #s ≤ #sᶜ := by
  obtain ⟨f,hf,_,_,_,_⟩ := h.attained
  have hp : #({f,-f} : Finset (I → ℝ)) < #B := by
    apply lt_of_le_of_lt _ hb
    simpa using (card_insert_le f ({-f} : Finset (I → ℝ)))
  obtain ⟨g,hg,ng⟩ := exists_mem_notMem_of_card_lt_card hp
  simp only [mem_insert,mem_singleton,not_or] at ng
  have eq : disagreements g (-f) = (disagreements g f)ᶜ := by
    ext i
    simp only [mem_disagreements, Pi.neg_apply, mem_compl, not_not]
    rcases hs f hf i with e|e <;> rcases hs g hg i with d|d <;> simp [e,d] <;> linarith
  have h₀ := h.least g hg f hf ng.1
  have h₁ := h.least g hg (-f) (hc f hf) ng.2
  rw [eq] at h₁
  have := card_compl_add_card (disagreements g f)
  have := card_compl_add_card s
  omega

/-- Lifts that agree on the complement disagree everywhere in the mask. -/
lemma Closest.flip (h : Closest B s) (hs : Signs B)
    {f g : I → ℝ} (hf : f ∈ B) (hg : g ∈ B) (hne : f ≠ g)
    (same : restrict sᶜ f = restrict sᶜ g) (i : I) (hi : i ∈ s) :
    f i = -g i := by
  have sub : disagreements f g ⊆ s := by
    intro j hj
    by_contra nj
    exact (mem_disagreements j f g).mp hj (congrFun same ⟨j, mem_compl.mpr nj⟩)
  have he := eq_of_subset_of_card_le sub (h.least f hf g hg hne)
  apply sign_neg_of_ne (hs f hf i) (hs g hg i)
  apply (mem_disagreements i f g).mp
  rwa [he]

private lemma positive_rank {V : Type} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (W : Submodule ℝ V) (v : V) (hv : v ∈ W) (nz : v ≠ 0) :
    0 < finrank ℝ W := by
  have h : Nontrivial W :=
    ⟨⟨⟨v,hv⟩, 0, fun e => nz (congrArg Subtype.val e)⟩⟩
  exact finrank_pos_iff.mpr h

lemma Closest.drop (h : Closest B s) :
    dim (project sᶜ B) < dim B := by
  obtain ⟨f, hf, g, hg, ne, eq⟩ := h.attained
  let v : space B :=
    ⟨f - g, (space B).sub_mem (Submodule.subset_span hf) (Submodule.subset_span hg)⟩
  have zero : v ∈ LinearMap.ker (projection sᶜ B) := by
    rw [LinearMap.mem_ker]
    funext i
    change f i.val - g i.val = 0
    apply sub_eq_zero.mpr
    by_contra hn
    have mem := (mem_disagreements i.val f g).mpr hn
    rw [← eq] at mem
    exact mem_compl.mp i.property mem
  have nz : v ≠ 0 := fun he => ne (sub_eq_zero.mp (congrArg Subtype.val he))
  have pos := positive_rank _ v zero nz
  have := rank_nullity sᶜ B
  omega

/-- Types on the agreement rows that occur with both signs at a
chosen disagreement row. Each has exactly two lifts. -/
def both (B : Finset (I → ℝ)) (s : Finset I) (i : I) :=
  project sᶜ (B.filter fun f => f i = 1) ∩
    project sᶜ (B.filter fun f => ¬ f i = 1)

lemma both_subset (i : I) : both B s i ⊆ project sᶜ B := by
  intro f hf
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_inter.mp hf).1
  exact mem_image_of_mem _ (mem_filter.mp hu).1

lemma Closest.count (h : Closest B s) (hs : Signs B) {i : I} (hi : i ∈ s) :
    #B = #(project sᶜ B) + #(both B s i) := by
  let A := B.filter fun f => f i = 1
  let C := B.filter fun f => ¬ f i = 1
  have inj : ∀ f ∈ B, ∀ g ∈ B, restrict sᶜ f = restrict sᶜ g → f i = g i → f = g := by
    intro f hf g hg same e
    by_contra ne
    have flip := h.flip hs hf hg ne same i hi
    apply sign_ne_zero (hs f hf i)
    linarith
  have pos : #(project sᶜ A) = #A := by
    apply card_image_iff.mpr
    intro f hf g hg e
    obtain ⟨hf,p⟩ := mem_filter.mp hf
    obtain ⟨hg,q⟩ := mem_filter.mp hg
    exact inj f hf g hg e (p.trans q.symm)
  have neg : #(project sᶜ C) = #C := by
    apply card_image_iff.mpr
    intro f hf g hg e
    obtain ⟨hf,p⟩ := mem_filter.mp hf
    obtain ⟨hg,q⟩ := mem_filter.mp hg
    exact inj f hf g hg e (((hs f hf i).resolve_left p).trans ((hs g hg i).resolve_left q).symm)
  have u : project sᶜ B = project sᶜ A ∪ project sᶜ C := by
    have full : B = A ∪ C := by
      ext f
      simp only [A, C, mem_union, mem_filter]
      tauto
    unfold project
    exact (congrArg (image (restrict sᶜ)) full).trans (image_union A C)
  have c : #A + #C = #B := card_filter_add_card_filter_not (fun f : I → ℝ => f i = 1)
  change #B = #(project sᶜ B) + #(project sᶜ A ∩ project sᶜ C)
  rw [u, card_union_add_card_inter, pos, neg, c]

/-- Half-sums of the two lifts vanish on the disagreement rows, even
when the agreement rows fail to span a hyperplane. -/
lemma Closest.both_rank (h : Closest B s) (hs : Signs B) (i : I) :
    dim (both B s i) + dim (project s B) ≤ dim B := by
  let K := LinearMap.ker (projection s B)
  have le : space (both B s i) ≤ K.map (projection sᶜ B) := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨p, q⟩ := mem_inter.mp hy
    obtain ⟨f, hf, fe⟩ := mem_image.mp p
    obtain ⟨g, hg, ge⟩ := mem_image.mp q
    obtain ⟨hf, one⟩ := mem_filter.mp hf
    obtain ⟨hg, none⟩ := mem_filter.mp hg
    have ne : f ≠ g := by rintro rfl; exact none one
    have same : restrict sᶜ f = restrict sᶜ g := fe.trans ge.symm
    let v : space B := ⟨(1/2 : ℝ) • (f + g),
      (space B).smul_mem _ ((space B).add_mem (Submodule.subset_span hf)
        (Submodule.subset_span hg))⟩
    refine ⟨v, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      funext j
      change (1/2 : ℝ) * (f j.val + g j.val) = 0
      rw [h.flip hs hf hg ne same j.val j.property]
      ring
    · funext j
      change (1/2 : ℝ) * (f j.val + g j.val) = y j
      have e₁ : f j.val = y j := congrFun fe j
      have e₂ : g j.val = y j := congrFun ge j
      rw [e₁, e₂]
      ring
  have bound : dim (both B s i) ≤ finrank ℝ K :=
    (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  rw [Nat.add_comm, ← rank_nullity s B]
  exact Nat.add_le_add_left bound _

theorem Closest.paired_bound (h : Closest B s) (hs : Signs B)
    (hd : Separates B) (i : I) :
    #s * #(both B s i) ≤ 2 ^ dim B := by
  have a := row_bound (signs_project s hs) (separates_project s hd)
  rw [Fintype.card_coe] at a
  have b := col_bound (show Signs (both B s i) from
    fun f hf => signs_project sᶜ hs f (both_subset i hf))
  refine (Nat.mul_le_mul a b).trans ?_
  rw [← pow_add, Nat.add_comm]
  exact Nat.pow_le_pow_right (by decide) (h.both_rank hs i)

/-- Formula (2) of the draft with oriented columns. Both natural
subtractions are exact and the singles are kept on the left. -/
theorem Closest.identity (h : Closest B s) (hs : Signs B) (hc : Closed B)
    (hb : 2 < #B) {i : I} (hi : i ∈ s) :
    Fintype.card I * #B + (#sᶜ - #s) * (#(project sᶜ B) - #(both B s i)) =
      2 * (#sᶜ * #(project sᶜ B)) + 2 * (#s * #(both B s i)) := by
  have size : #(both B s i) ≤ #(project sᶜ B) := card_le_card (both_subset i)
  have alg (a b c d : ℕ) (hab : b ≤ a) (hcd : d ≤ c) :
      (a+b)*(c+d) + (a-b)*(c-d) = 2*(a*c)+2*(b*d) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hcd
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring
  rw [← card_compl_add_card s, h.count hs hi]
  exact alg _ _ _ _ (h.small hs hc hb) size

/-- Induction on an upper bound for the dimension. -/
theorem oriented_bound (n : ℕ) {I : Type} [Fintype I] (B : Finset (I → ℝ))
    (hs : Signs B) (hd : Separates B) (hc : Closed B) (hn : dim B ≤ n) :
    Fintype.card I * #B ≤ 2 * (n * 2^n) := by
  induction n generalizing I with
  | zero =>
    by_cases empty : B = ∅
    · simp [empty]
    have he : dim B = 0 := by omega
    by_cases hi : Nonempty I
    · obtain ⟨i⟩ := hi
      obtain ⟨f, hf⟩ := ne_empty_iff_nonempty.mp empty
      have nz : f ≠ 0 := fun e => sign_ne_zero (hs f hf i) (congrFun e i)
      have pos : 0 < dim B := positive_rank (space B) f (Submodule.subset_span hf) nz
      omega
    · have : IsEmpty I := not_nonempty_iff.mp hi
      simp
  | succ n ih =>
    by_cases small : #B ≤ 2
    · have a := (row_bound hs hd).trans (Nat.pow_le_pow_right (by decide) hn)
      calc
        _ ≤ 2^(n+1) * 2 := Nat.mul_le_mul a small
        _ = 2 * (1 * 2^(n+1)) := by ring
        _ ≤ 2 * ((n+1) * 2^(n+1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have hb := Nat.lt_of_not_ge small
    obtain ⟨s, h⟩ := exists_closest hb
    obtain ⟨i, hi⟩ := h.nonempty
    have rank : dim (project sᶜ B) ≤ n := by have := h.drop; omega
    have projected := ih (project sᶜ B) (signs_project sᶜ hs)
      (separates_project sᶜ hd) (closed_project sᶜ hc) rank
    rw [Fintype.card_coe] at projected
    have paired := (h.paired_bound hs hd i).trans (Nat.pow_le_pow_right (by decide) hn)
    have id := h.identity hs hc hb hi
    calc
      _ ≤ 2*(#sᶜ * #(project sᶜ B)) + 2*(#s * #(both B s i)) :=
        id ▸ Nat.le_add_right _ _
      _ ≤ 2 * (2 * (n * 2^n)) + 2 * 2^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ projected) (Nat.mul_le_mul_left _ paired)
      _ = 2 * ((n+1) * 2^(n+1)) := by ring

/-! ## Passing from ordered sign columns to projective types -/

def turn (b : Bool) (x : ℝ) := if b then -x else x

def double (I : Type) : (I → ℝ) →ₗ[ℝ] ((Bool × I) → ℝ) where
  toFun f p := turn p.1 (f p.2)
  map_add' x y := by
    funext ⟨b, i⟩
    cases b <;> simp [turn, add_comm]
  map_smul' a x := by
    funext ⟨b, i⟩
    cases b <;> simp [turn]

variable {J : Type} [Fintype J]

def Reduced (u : I → J → ℝ) : Prop :=
  (∀ i j, (∀ k, u i k = u j k) → i = j) ∧
    (∀ i j, ¬ (∀ k, u i k = -u j k))

omit [Fintype I] [Fintype J] in
lemma Reduced.unique {u : I → J → ℝ} (h : Reduced u) (p q : Bool × I)
    (agree : ∀ k, turn p.1 (u p.2 k) = turn q.1 (u q.2 k)) : p = q := by
  obtain ⟨b,i⟩ := p
  obtain ⟨c,j⟩ := q
  cases b <;> cases c <;> simp [turn] at agree ⊢
  · exact h.1 i j agree
  · exact h.2 i j agree
  · exact h.2 j i (fun k => (agree k).symm)
  · exact h.1 i j agree

/-- Real sign matrices with one row and column per type, up to negation.
The factor two avoids subtraction from the rank in the exponent. -/
theorem sign_product (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (hc : Reduced M.col) (n : ℕ) (hn : M.rank ≤ n) :
    2 * (Fintype.card I * Fintype.card J) ≤ n * 2^n := by
  let test : Bool × J → (Bool × I → ℝ) :=
    fun p => double I (fun i => turn p.1 (M i p.2))
  let F := univ.image test
  have inj : Function.Injective test := by
    intro p q e
    exact hc.unique p q (fun i => congrFun e (false,i))
  have count : #F = 2 * Fintype.card J := by
    rw [show F = univ.image test from rfl, card_image_of_injective _ inj,
      card_univ, Fintype.card_prod, Fintype.card_bool]
  have signed : Signs F := by
    intro f hf
    obtain ⟨⟨b,j⟩, _, rfl⟩ := mem_image.mp hf
    rintro ⟨c,i⟩
    change IsSign (turn c (turn b (M i j)))
    cases b <;> cases c <;> rcases hs i j with e | e <;> simp [IsSign, turn, e]
  have sep : Separates F := by
    intro p q h
    apply hr.unique p q
    intro j
    exact h _ (mem_image_of_mem test (mem_univ (false,j)))
  have closed : Closed F := by
    intro f hf
    obtain ⟨⟨b,j⟩, _, rfl⟩ := mem_image.mp hf
    refine mem_image.mpr ⟨(!b,j), mem_univ _, ?_⟩
    funext ⟨c,i⟩
    change turn c (turn (!b) (M i j)) = -turn c (turn b (M i j))
    cases b <;> cases c <;> simp [turn]
  have low : dim F ≤ n := by
    let V := Submodule.span ℝ (Set.range M.col)
    have le : space F ≤ V.map (double I) := by
      apply Submodule.span_le.mpr
      intro f hf
      obtain ⟨⟨b,j⟩, _, rfl⟩ := mem_image.mp hf
      refine ⟨fun i => turn b (M i j), ?_, rfl⟩
      have base : M.col j ∈ V := Submodule.subset_span (Set.mem_range_self j)
      cases b
      · exact base
      · exact V.neg_mem base
    refine (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
    exact (M.finrank_span_range_col.le).trans hn
  have bound := oriented_bound n F signed sep closed low
  rw [Fintype.card_prod, Fintype.card_bool, count] at bound
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ = 2 * Fintype.card I * (2 * Fintype.card J) := by ring
    _ ≤ _ := bound

/-! ## Binary scalar products -/

variable {d : ℕ}

lemma coordinates_unique (T : Finset (Fin d → ℝ))
    (span : Submodule.span ℝ (T : Set (Fin d → ℝ)) = ⊤)
    (u v : Fin d → ℝ) (eq : ∀ w ∈ T, u ⬝ᵥ w = v ⬝ᵥ w) : u = v := by
  have same (w : Fin d → ℝ) (hw : w ∈ Submodule.span ℝ (T : Set (Fin d → ℝ))) :
      u ⬝ᵥ w = v ⬝ᵥ w := by
    induction hw using Submodule.span_induction with
    | mem y hy => exact eq y hy
    | zero => simp
    | add x y _ _ ex ey => rw [dotProduct_add, dotProduct_add, ex, ey]
    | smul a x _ e => rw [dotProduct_smul, dotProduct_smul, e]
  funext i
  simpa using same (Pi.single i 1) (by rw [span]; exact Submodule.mem_top)

/-- Homogenization of a matrix of pairings increases rank by at most one. -/
lemma homogenize (A B : Finset (Fin d → ℝ)) :
    (Matrix.of fun (u : A) (v : B) => 1 - 2 * (u.val ⬝ᵥ v.val)).rank ≤ d+1 := by
  let L : Matrix A (Option (Fin d)) ℝ := Matrix.of fun u j =>
    match j with
    | none => 1
    | some i => -2 * u.val i
  let R : Matrix (Option (Fin d)) B ℝ := Matrix.of fun j v =>
    match j with
    | none => 1
    | some i => v.val i
  have e : (Matrix.of fun (u : A) (v : B) => 1 - 2 * (u.val ⬝ᵥ v.val)) = L * R := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_option]
    change 1 - 2 * (∑ i, u.val i * v.val i) =
      1*1 + ∑ i, -2 * u.val i * v.val i
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [e]
  have h := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  simpa using h

/-- Adjoin the origin to each side, then pass to a sign matrix.
The border ensures that no two rows or columns are opposite. -/
lemma binary_reduction (A B : Finset (Fin d → ℝ))
    (ha : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hb : Submodule.span ℝ (B : Set (Fin d → ℝ)) = ⊤)
    (pairing : ∀ u ∈ A, ∀ v ∈ B, u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 1) :
    ∃ (U V : Finset (Fin d → ℝ)) (M : Matrix U V ℝ),
      #A ≤ #U ∧ #B ≤ #V ∧ (∀ i j, IsSign (M i j)) ∧
      Reduced M.row ∧ Reduced M.col ∧ M.rank ≤ d+1 := by
  let U := insert (0 : Fin d → ℝ) A
  let V := insert (0 : Fin d → ℝ) B
  let M := Matrix.of fun (u : U) (v : V) => 1 - 2 * (u.val ⬝ᵥ v.val)
  have signed : ∀ u v, IsSign (M u v) := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩
    change IsSign (1 - 2 * (u ⬝ᵥ v))
    rcases mem_insert.mp hu with rfl | hu
    · left; simp
    rcases mem_insert.mp hv with rfl | hv
    · left; simp
    rcases pairing u hu v hv with h|h
    · left; rw [h]; ring
    · right; rw [h]; ring
  have row : Reduced M.row := by
    constructor
    · intro u u' eq
      apply Subtype.ext
      apply coordinates_unique B hb
      intro v hv
      have h : 1 - 2 * (u.val ⬝ᵥ v) = 1 - 2 * (u'.val ⬝ᵥ v) :=
        eq ⟨v, mem_insert_of_mem hv⟩
      linarith
    · intro u u' eq
      have h : 1 - 2 * (u.val ⬝ᵥ 0) = -(1 - 2 * (u'.val ⬝ᵥ 0)) :=
        eq ⟨0, mem_insert_self _ _⟩
      simp at h
      linarith
  have col : Reduced M.col := by
    constructor
    · intro v v' eq
      apply Subtype.ext
      apply coordinates_unique A ha
      intro u hu
      have h : 1 - 2 * (u ⬝ᵥ v.val) = 1 - 2 * (u ⬝ᵥ v'.val) :=
        eq ⟨u, mem_insert_of_mem hu⟩
      rw [dotProduct_comm v.val, dotProduct_comm v'.val]
      linarith
    · intro v v' eq
      have h : 1 - 2 * (0 ⬝ᵥ v.val) = -(1 - 2 * (0 ⬝ᵥ v'.val)) :=
        eq ⟨0, mem_insert_self _ _⟩
      simp at h
      linarith
  exact ⟨U,V,M,card_le_card (subset_insert _ _),card_le_card (subset_insert _ _),
    signed,row,col,homogenize U V⟩

/-- Level zero, i.e. the Kupavskii–Weltge product bound for binary pairings.
Neither input set is required to contain the origin. -/
theorem binary_product (A B : Finset (Fin d → ℝ))
    (ha : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hb : Submodule.span ℝ (B : Set (Fin d → ℝ)) = ⊤)
    (pairing : ∀ u ∈ A, ∀ v ∈ B, u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 1) :
    #A * #B ≤ (d+1) * 2^d := by
  obtain ⟨U,V,M,ua,vb,signed,row,col,rank⟩ := binary_reduction A B ha hb pairing
  have bound := sign_product M signed row col (d+1) rank
  rw [Fintype.card_coe, Fintype.card_coe, pow_succ] at bound
  have le : #A * #B ≤ #U * #V := Nat.mul_le_mul ua vb
  apply le.trans
  rw [← Nat.mul_assoc (d+1), Nat.mul_comm ((d+1)*2^d)] at bound
  exact Nat.le_of_mul_le_mul_left bound (by decide)

end SignProjection
