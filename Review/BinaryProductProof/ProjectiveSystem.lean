module

public import Review.BinaryProductProof.ClosestPair
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite sign systems with both orientations

Each abstract configuration carries a set of sign columns. Evaluations
separate the row indices and negation acts on both sides. The two sizes
`a` and `b` count antipodal pairs. A maximal product at a fixed rank bound
and a fixed lower bound on both sizes saturates the column span.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

variable {I : Type} [Fintype I]

def Reflects (B : Finset (I → ℝ)) : Prop :=
  ∀ i : I, ∃ j : I, ∀ f ∈ B, f j = - f i

def rowEval (B : Finset (I → ℝ)) (i : I) : B → ℝ := fun f => f.val i

def rows (B : Finset (I → ℝ)) := univ.image (rowEval B)

variable {B : Finset (I → ℝ)}

lemma rows_signs (h : Signs B) : Signs (rows B) := by
  intro f hf u
  obtain ⟨i, _, rfl⟩ := mem_image.mp hf
  exact h u.val u.property i

lemma rows_closed (h : Reflects B) : Closed (rows B) := by
  intro f hf
  obtain ⟨i, _, rfl⟩ := mem_image.mp hf
  obtain ⟨j, hj⟩ := h i
  exact mem_image.mpr ⟨j, mem_univ _, funext fun b => hj b.val b.property⟩

lemma rows_separate (B : Finset (I → ℝ)) : Separates (rows B) := by
  intro f g h
  apply Subtype.ext
  funext i
  exact h (rowEval B i) (mem_image_of_mem _ (mem_univ _))

lemma rows_reflect (h : Closed B) : Reflects (rows B) := by
  intro f
  refine ⟨⟨-f.val, h _ f.property⟩, ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  rfl

lemma rows_card (hd : Separates B) : #(rows B) = Fintype.card I := by
  have inj : Function.Injective (rowEval B) := by
    intro i j h
    exact hd _ _ fun f hf => congrFun h ⟨f,hf⟩
  exact (card_image_of_injective _ inj).trans card_univ

lemma dim_rows (B : Finset (I → ℝ)) : dim (rows B) = dim B := by
  let M : Matrix I B ℝ := Matrix.of fun i f => f.val i
  have hr : Set.range M.col = (B : Set (I → ℝ)) := by
    change Set.range (fun f : B => f.val) = _
    exact Subtype.range_val
  change dim (univ.image M.row) = _
  unfold dim space
  rw [coe_image, coe_univ, Set.image_univ, Matrix.finrank_span_range_row,
    ← Matrix.finrank_span_range_col, hr]

omit [Fintype I] in
lemma card_twice [Nonempty I] (hs : Signs B) (hc : Closed B) :
    #B = 2 * (#B / 2) := by
  let i := Classical.arbitrary I
  let P := {f ∈ B | f i = 1}
  let N := {f ∈ B | ¬ f i = 1}
  have eq : P.image Neg.neg = N := by
    ext g
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      obtain ⟨hf, one⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨hc f hf, by rw [Pi.neg_apply, one]; linarith⟩
    · intro h
      obtain ⟨h,ne⟩ := mem_filter.mp h
      refine mem_image.mpr ⟨-g, mem_filter.mpr ⟨hc g h, ?_⟩, neg_neg _⟩
      rw [Pi.neg_apply, (hs g h i).resolve_left ne, neg_neg]
  have count : #P + #N = #B := card_filter_add_card_filter_not (fun f : I → ℝ => f i = 1)
  rw [← eq, card_image_of_injective _ neg_injective] at count
  omega

omit [Fintype I] in
lemma signs_card_pos [Nonempty I] (hs : Signs B) (hc : Closed B) (ne : B.Nonempty) :
    0 < #B / 2 := by
  have := card_twice hs hc
  have := card_pos.mpr ne
  omega

/-- Both sides of the sign matrix contain both orientations. -/
structure System where
  I : Type
  [fin : Fintype I]
  [inh : Nonempty I]
  B : Finset (I → ℝ)
  has : B.Nonempty
  signs : Signs B
  closed : Closed B
  sep : Separates B
  refl : Reflects B

attribute [instance] System.fin System.inh

namespace System

def a (S : System) := Fintype.card S.I / 2
def b (S : System) := #S.B / 2
def rank (S : System) := dim S.B

lemma card_b (S : System) : #S.B = 2 * S.b := card_twice S.signs S.closed

lemma card_a (S : System) : Fintype.card S.I = 2 * S.a := by
  have : Nonempty S.B := S.has.to_subtype
  have h := card_twice (rows_signs S.signs) (rows_closed S.refl)
  rw [rows_card S.sep] at h
  exact h

lemma a_pos (S : System) : 0 < S.a := by
  have := S.card_a
  have := Fintype.card_pos (α := S.I)
  omega

lemma b_pos (S : System) : 0 < S.b := signs_card_pos S.signs S.closed S.has

def swap (S : System) : System where
  I := S.B
  inh := S.has.to_subtype
  B := rows S.B
  has := univ_nonempty.image _
  signs := rows_signs S.signs
  closed := rows_closed S.refl
  sep := rows_separate S.B
  refl := rows_reflect S.closed

@[simp] lemma swap_a (S : System) : S.swap.a = S.b := by
  change Fintype.card S.B / 2 = _
  rw [Fintype.card_coe]
  rfl

@[simp] lemma swap_b (S : System) : S.swap.b = S.a := by
  change #(rows S.B) / 2 = _
  rw [rows_card S.sep]
  rfl

@[simp] lemma swap_rank (S : System) : S.swap.rank = S.rank := dim_rows S.B

lemma zero_bound (S : System) {r : ℕ} (h : S.rank ≤ r) :
    2 * (S.a * S.b) ≤ r * 2^r := by
  have cap := oriented_bound r S.B S.signs S.sep S.closed h
  rw [S.card_a, S.card_b] at cap
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  convert cap using 1
  ring

lemma b_bound (S : System) : 2 * S.b ≤ 2 ^ S.rank := by
  rw [← S.card_b]
  exact col_bound S.signs

lemma a_bound (S : System) : 2 * S.a ≤ 2 ^ S.rank := by
  simpa using S.swap.b_bound

def Saturated (S : System) : Prop :=
  ∀ f ∈ space S.B, (∀ i, IsSign (f i)) → f ∈ S.B

end System

omit [Fintype I] in
lemma reflects_mono {C : Finset (I → ℝ)} (hr : Reflects B)
    (hle : (C : Set (I → ℝ)) ⊆ space B) : Reflects C := by
  intro i
  obtain ⟨j,hj⟩ := hr i
  refine ⟨j, fun f hf => ?_⟩
  have mem := hle hf
  clear hf
  change f ∈ Submodule.span ℝ (B : Set (I → ℝ)) at mem
  induction mem using Submodule.span_induction with
  | mem v hv => exact hj _ hv
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]; ring
  | smul a x _ hx => simp only [Pi.smul_apply, hx, smul_eq_mul]; ring

namespace System

lemma extend (S : System) (h : ¬S.Saturated) :
    ∃ T : System, T.rank ≤ S.rank ∧ T.a = S.a ∧ S.b < T.b := by
  unfold Saturated at h
  push Not at h
  obtain ⟨f, mem, sign, missing⟩ := h
  let C := insert f (insert (-f) S.B)
  have sub : S.B ⊆ C := by
    intro g hg
    exact mem_insert_of_mem (mem_insert_of_mem hg)
  have le : (C : Set (S.I → ℝ)) ⊆ space S.B := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact mem
    rcases mem_insert.mp hg with rfl | hg
    · exact (space S.B).neg_mem mem
    exact Submodule.subset_span hg
  have signed : Signs C := by
    intro g hg i
    rcases mem_insert.mp hg with rfl | hg
    · exact sign i
    rcases mem_insert.mp hg with rfl | hg
    · rcases sign i with e|e <;> simp [IsSign, e]
    exact S.signs g hg i
  have closed : Closed C := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact mem_insert_of_mem (mem_insert_self _ _)
    rcases mem_insert.mp hg with rfl | hg
    · rw [neg_neg]; exact mem_insert_self _ _
    exact sub (S.closed g hg)
  let T : System := {
    I := S.I
    B := C
    has := S.has.mono sub
    signs := signed
    closed := closed
    sep := fun i j he => S.sep _ _ (fun g hg => he g (sub hg))
    refl := reflects_mono S.refl le
  }
  have greater : #S.B < #T.B := by
    change #S.B < #C
    exact card_lt_card ⟨sub,fun hc => missing (hc (mem_insert_self _ _))⟩
  have : S.b < T.b := by rw [S.card_b,T.card_b] at greater; omega
  exact ⟨T, Submodule.finrank_mono (Submodule.span_le.mpr le), rfl, this⟩

/-- Optimize over sizes, so neither side of the chosen optimum can have
a missing admissible column. Only the column assertion is needed. -/
theorem improve (S : System) :
    ∃ T : System, T.rank ≤ S.rank ∧ min S.a S.b ≤ T.b ∧ T.b ≤ T.a ∧
      S.a*S.b ≤ T.a*T.b ∧ T.Saturated := by
  let good (n : ℕ) := ∃ T : System, T.rank ≤ S.rank ∧ min S.a S.b ≤ min T.a T.b ∧
    T.a*T.b = n
  let sizes := (range (S.rank * 2^S.rank + 1)).filter good
  have iff : ∀ m, m ∈ sizes ↔ good m := by
    intro m
    refine ⟨fun e => (mem_filter.mp e).2, fun e => mem_filter.mpr ⟨?_,e⟩⟩
    obtain ⟨T, le, _, rfl⟩ := e
    have := T.zero_bound le
    rw [mem_range]
    omega
  have start : S.a*S.b ∈ sizes := (iff _).mpr ⟨S, le_rfl, le_rfl, rfl⟩
  have key := sizes.max'_mem ⟨_,start⟩
  obtain ⟨U, le, ml, eq⟩ := (iff _).mp key
  have opt : ∃ T : System, T.rank ≤ S.rank ∧ min S.a S.b ≤ T.b ∧ T.b ≤ T.a ∧
      T.a*T.b = sizes.max' ⟨_, start⟩ := by
    by_cases g : U.b ≤ U.a
    · exact ⟨U, le, ml.trans (min_le_right _ _), g, eq⟩
    · refine ⟨U.swap, by simpa, ?_, by simpa using le_of_not_ge g, ?_⟩
      · rw [swap_b]; exact ml.trans (min_le_left _ _)
      · rw [swap_a, swap_b, Nat.mul_comm, eq]
  obtain ⟨T, ht, least, sorted, prod⟩ := opt
  refine ⟨T, ht, least, sorted, prod.symm ▸ le_max' sizes _ start, ?_⟩
  by_contra ns
  obtain ⟨R, hr, ra, rb⟩ := extend T ns
  have rise : T.a*T.b < R.a*R.b := by
    rw [ra]
    exact Nat.mul_lt_mul_of_pos_left rb T.a_pos
  have goodR : R.a*R.b ∈ sizes := (iff _).mpr
    ⟨R,hr.trans ht, by rw [ra]; omega, rfl⟩
  have := le_max' sizes _ goodR
  omega

end System

/-- Negating a row preserves membership in a disagreement set. -/
lemma Closest.stable (h : Closest B s) {i j : I} (e : ∀ f ∈ B, f j = - f i) :
    j ∈ s ↔ i ∈ s := by
  obtain ⟨f, hf, g, hg, _, rfl⟩ := h.attained
  simp only [mem_disagreements, e f hf, e g hg, ne_eq, neg_inj]

omit [Fintype I] in
lemma reflects_project (s : Finset I) (hr : Reflects B)
    (stable : ∀ i j, (∀ f ∈ B, f j = - f i) → (j ∈ s ↔ i ∈ s)) :
    Reflects (project s B) := by
  intro i
  obtain ⟨j, e⟩ := hr i.val
  refine ⟨⟨j,(stable _ _ e).mpr i.property⟩, ?_⟩
  intro f hf
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
  exact e x hx

def System.keep (S : System) (s : Finset S.I) (ne : s.Nonempty)
    (stable : ∀ i j, (∀ f ∈ S.B, f j = - f i) → (j ∈ s ↔ i ∈ s)) : System where
  I := s
  inh := ne.to_subtype
  B := project s S.B
  has := S.has.image _
  signs := signs_project s S.signs
  closed := closed_project s S.closed
  sep := separates_project s S.sep
  refl := reflects_project s S.refl stable

lemma sign_other {x : ℝ} (hx : IsSign x) : (x = 1 ↔ ¬ -x = 1) := by
  rcases hx with rfl|rfl <;> simp <;> linarith

lemma mem_both {s : Finset I} {i : I} (hs : Signs B) (y : ↥(sᶜ : Finset I) → ℝ) :
    y ∈ both B s i ↔
      ∃ f ∈ B, ∃ g ∈ B, restrict sᶜ f = y ∧ restrict sᶜ g = y ∧ f i ≠ g i := by
  constructor
  · intro h
    obtain ⟨hp,hn⟩ := mem_inter.mp h
    obtain ⟨f,hf,fe⟩ := mem_image.mp hp
    obtain ⟨g,hg,ge⟩ := mem_image.mp hn
    obtain ⟨hf,one⟩ := mem_filter.mp hf
    obtain ⟨hg,none⟩ := mem_filter.mp hg
    exact ⟨f,hf,g,hg,fe,ge,fun e => none (e.symm.trans one)⟩
  · rintro ⟨f,hf,g,hg,fe,ge,ne⟩
    by_cases h : f i = 1
    · exact mem_inter.mpr
        ⟨mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,h⟩,fe⟩,
         mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,fun e => ne (h.trans e.symm)⟩,ge⟩⟩
    · have g1 : g i = 1 := by
        rcases hs g hg i with e|e
        · exact e
        · exact (ne (((hs f hf i).resolve_left h).trans e.symm)).elim
      exact mem_inter.mpr
        ⟨mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,g1⟩,ge⟩,
         mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,h⟩,fe⟩⟩

structure Cut where
  S : System
  s : Finset S.I
  minimal : Closest S.B s
  i : S.I
  hi : i ∈ s
  small : #s ≤ #sᶜ

theorem System.has_cut (S : System) (hb : 1 < S.b) : ∃ D : Cut, D.S = S := by
  have h : 2 < #S.B := by rw [S.card_b]; omega
  obtain ⟨s, best⟩ := exists_closest h
  obtain ⟨i, hi⟩ := best.nonempty
  exact ⟨⟨S, s, best, i, hi, best.small S.signs S.closed h⟩, rfl⟩

namespace Cut

variable (D : Cut)

lemma comp_ne : D.sᶜ.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (card_pos.mpr D.minimal.nonempty) D.small)

def agree := D.S.keep D.sᶜ D.comp_ne (by
  intro i j e
  simp only [mem_compl, D.minimal.stable e])

def change := D.S.keep D.s D.minimal.nonempty fun _ _ e => D.minimal.stable e

def X := both D.S.B D.s D.i

lemma X_subset : D.X ⊆ project D.sᶜ D.S.B := both_subset _

lemma X_ne : D.X.Nonempty := by
  obtain ⟨f,hf,g,hg,_,e⟩ := D.minimal.attained
  have eq : restrict D.sᶜ g = restrict D.sᶜ f := by
    funext k
    change g k.val = f k.val
    by_contra ne
    have mem := (mem_disagreements k.val f g).mpr (Ne.symm ne)
    rw [← e] at mem
    exact mem_compl.mp k.property mem
  have diff : f D.i ≠ g D.i := (mem_disagreements D.i f g).mp (e ▸ D.hi)
  refine ⟨restrict D.sᶜ f, (mem_both D.S.signs _).mpr ?_⟩
  exact ⟨f,hf,g,hg,rfl,eq,diff⟩

lemma X_closed : Closed D.X := by
  intro y hy
  obtain ⟨f,hf,g,hg,fe,ge,ne⟩ := (mem_both D.S.signs y).mp hy
  apply (mem_both D.S.signs (-y)).mpr
  refine ⟨-f,D.S.closed _ hf,-g,D.S.closed _ hg,?_,?_,?_⟩
  · rw [map_neg, fe]
  · rw [map_neg, ge]
  · simpa using ne

lemma X_signs : Signs D.X :=
  fun f hf => signs_project D.sᶜ D.S.signs f (D.X_subset hf)

lemma X_refl : Reflects D.X := by
  intro i
  obtain ⟨j,e⟩ := D.agree.refl i
  exact ⟨j,fun f hf => e f (D.X_subset hf)⟩

def pairs : System where
  I := D.X
  inh := D.X_ne.to_subtype
  B := rows D.X
  has := by
    let _ := D.comp_ne.to_subtype
    exact univ_nonempty.image _
  signs := rows_signs D.X_signs
  closed := rows_closed D.X_refl
  sep := rows_separate D.X
  refl := rows_reflect D.X_closed

def a₀ := D.agree.a
def a₁ := D.change.a
def c := D.agree.b
def x := D.pairs.a
def M := D.pairs.b
def p := dim D.X
def y := D.c - D.x

lemma a₀_count : #D.sᶜ = 2*D.a₀ := by
  simpa only [Fintype.card_coe] using
    (show Fintype.card (D.sᶜ : Finset D.S.I) = 2 * D.a₀ from D.agree.card_a)

lemma a₁_count : #D.s = 2*D.a₁ := by
  simpa only [Fintype.card_coe] using
    (show Fintype.card D.s = 2 * D.a₁ from D.change.card_a)

lemma c_count : #(project D.sᶜ D.S.B) = 2 * D.c := D.agree.card_b

lemma x_count : #D.X = 2 * D.x := by
  simpa only [Fintype.card_coe] using
    (show Fintype.card D.X = 2 * D.x from D.pairs.card_a)

lemma M_count : #(rows D.X) = 2 * D.M := D.pairs.card_b

lemma p_eq : D.pairs.rank = D.p := dim_rows D.X

lemma a_eq : D.S.a = D.a₀ + D.a₁ := by
  have h := card_compl_add_card D.s
  rw [D.a₀_count, D.a₁_count, D.S.card_a] at h
  omega

lemma x_le : D.x ≤ D.c := by
  have h := card_le_card D.X_subset
  rw [D.x_count, D.c_count] at h
  omega

lemma c_eq : D.c = D.x + D.y := by have := D.x_le; unfold y; omega

lemma b_eq : D.S.b = 2*D.x + D.y := by
  have h := D.minimal.count D.S.signs D.hi
  rw [D.S.card_b, D.c_count, show both D.S.B D.s D.i = D.X from rfl, D.x_count, D.c_eq] at h
  omega

lemma a_le : D.a₁ ≤ D.a₀ := by
  have h := D.small
  rw [D.a₀_count, D.a₁_count] at h
  omega

lemma paired_cap : (2*D.a₁)*(2*D.x) ≤ 2^D.S.rank := by
  have h := D.minimal.paired_bound D.S.signs D.S.sep D.i
  rw [D.a₁_count, show both D.S.B D.s D.i = D.X from rfl, D.x_count] at h
  exact h

end Cut

/-- Every nonzero element needs at least l coordinates. -/
def Width (l : ℕ) (V : Submodule ℝ (I → ℝ)) : Prop :=
  ∀ f ∈ V, f ≠ 0 → l ≤ #(disagreements f 0)

lemma Width.double {l : ℕ} {V : Submodule ℝ (I → ℝ)} (h : Width l V) :
    Width (2*l) (V.map (SignProjection.double I)) := by
  rintro _ ⟨f,hf,rfl⟩ ne
  have nz : f ≠ 0 := fun e => ne (by rw [e, map_zero])
  have eq : disagreements (SignProjection.double I f) 0 =
      (univ : Finset Bool) ×ˢ disagreements f 0 := by
    ext ⟨b,i⟩
    cases b <;> simp [SignProjection.double,turn]
  rw [eq, card_product, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (h f hf nz)

/-- Introduce both orientations of every row and column. -/
theorem realize_with_width {J : Type} [Fintype J] [Nonempty I] [Nonempty J]
    (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (hc : Reduced M.col)
    {l : ℕ} (hw : Width l (Submodule.span ℝ (Set.range M.col))) :
    ∃ S : System, S.a = Fintype.card I ∧ S.b = Fintype.card J ∧ S.rank ≤ M.rank ∧
      Width (2*l) (space S.B) := by
  let test : Bool × J → (Bool × I → ℝ) :=
    fun p => double I (fun i => turn p.1 (M i p.2))
  let F := univ.image test
  have inj : Function.Injective test := fun _ _ e => hc.unique _ _ (fun i => congrFun e (false,i))
  have signed : Signs F := by
    intro f hf
    obtain ⟨⟨b,j⟩, _, rfl⟩ := mem_image.mp hf
    rintro ⟨c,i⟩
    change IsSign (turn c (turn b (M i j)))
    cases b <;> cases c <;> rcases hs i j with e | e <;> simp [IsSign, turn, e]
  have sep : Separates F := by
    intro p q h
    exact hr.unique p q (fun j => h _ (mem_image_of_mem test (mem_univ (false,j))))
  have closed : Closed F := by
    intro f hf
    obtain ⟨⟨b,j⟩, _, rfl⟩ := mem_image.mp hf
    refine mem_image.mpr ⟨(!b,j), mem_univ _, ?_⟩
    funext ⟨c,i⟩
    change turn c (turn (!b) (M i j)) = -turn c (turn b (M i j))
    cases b <;> cases c <;> simp [turn]
  have reflect : Reflects F := by
    rintro ⟨c,i⟩
    refine ⟨(!c,i), ?_⟩
    intro f hf
    obtain ⟨⟨b,j⟩, _, rfl⟩ := mem_image.mp hf
    change turn (!c) (turn b (M i j)) = -turn c (turn b (M i j))
    cases c <;> simp [turn]
  let S : System := {
    I := Bool × I
    B := F
    has := univ_nonempty.image _
    signs := signed
    closed := closed
    sep := sep
    refl := reflect
  }
  refine ⟨S, ?_, ?_, ?_⟩
  · change Fintype.card (Bool × I) / 2 = _
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  · change #(univ.image test) / 2 = _
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_bool]
    omega
  · let V := Submodule.span ℝ (Set.range M.col)
    have le : space F ≤ V.map (double I) := by
      apply Submodule.span_le.mpr
      intro f hf
      obtain ⟨⟨b,j⟩, _, rfl⟩ := mem_image.mp hf
      refine ⟨fun i => turn b (M i j), ?_, rfl⟩
      have base : M.col j ∈ V := Submodule.subset_span (Set.mem_range_self j)
      cases b
      · exact base
      · exact V.neg_mem base
    exact ⟨(Submodule.finrank_mono le).trans
      ((Submodule.finrank_map_le _ _).trans M.finrank_span_range_col.le),
      fun f hf => hw.double f (le hf)⟩

/-- Introduce both orientations of every row and column. -/
theorem realize {J : Type} [Fintype J] [Nonempty I] [Nonempty J]
    (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (hc : Reduced M.col) :
    ∃ S : System, S.a = Fintype.card I ∧ S.b = Fintype.card J ∧ S.rank ≤ M.rank := by
  obtain ⟨S,a,b,r,_⟩ := realize_with_width M hs hr hc (l:=0) (fun _ _ _ => Nat.zero_le _)
  exact ⟨S,a,b,r⟩

end SignProjection
