module

public import FiniteMath.Corank.SignExact
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Boolean arrays, signs and types -/

noncomputable section
namespace CorankLow

open Finset
open scoped Classical

variable {I J P Q : Type} {m n p : ℕ}

abbrev Rows (m n : ℕ) := Fin m → Fin n → Bool

/-- The sign of a bit. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sg_true : sg true = -1 := rfl
@[simp] theorem sg_false : sg false = 1 := rfl

theorem sg_eq (b : Bool) : SignRank.sign ℝ b = sg b := rfl

@[simp] theorem sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by
  cases a <;> cases b <;> norm_num [sg]

@[simp] theorem sg_not (a : Bool) : sg (!a) = -sg a := by cases a <;> norm_num [sg]

theorem sg_sq (a : Bool) : sg a * sg a = 1 := by cases a <;> norm_num [sg]

theorem sg_ne (a : Bool) : sg a ≠ 0 := by cases a <;> norm_num [sg]

theorem sg_or (a : Bool) : sg a = 1 ∨ sg a = -1 := by cases a <;> simp

theorem sg_inj : Function.Injective sg := by
  intro a b
  cases a <;> cases b <;> norm_num [sg]

/-- The bit of a sign. -/
def bitOf (x : ℝ) : Bool := decide (x = -1)

theorem sg_bitOf {x : ℝ} (h : x = 1 ∨ x = -1) : sg (bitOf x) = x := by
  rcases h with rfl | rfl <;> norm_num [bitOf, sg]

def vec (v : J → Bool) : J → ℝ := fun j => sg (v j)

theorem vec_inj : Function.Injective (vec (J := J)) := fun _ _ h =>
  funext fun j => sg_inj (congrFun h j)

theorem vec_not (v : J → Bool) : vec (fun j => !(v j)) = -vec v := by
  funext j; simp [vec]

def mat (x : I → J → Bool) : Matrix I J ℝ := Matrix.of fun i j => sg (x i j)

theorem mat_eq (x : Rows m n) : SignRectangle.matrix ℝ x = mat x := rfl

theorem mat_row (x : I → J → Bool) (i : I) : (mat x).row i = vec (x i) := rfl

theorem mat_inj : Function.Injective (mat (I := I) (J := J)) := fun _ _ h =>
  funext fun i => funext fun j => sg_inj (congrFun (congrFun h i) j)

theorem mat_signs (x : I → J → Bool) (i : I) (j : J) : mat x i j = 1 ∨ mat x i j = -1 := sg_or _

def tr (x : I → J → Bool) : J → I → Bool := fun j i => x i j

theorem mat_tr (x : I → J → Bool) : mat (tr x) = (mat x).transpose := rfl

/-- Two lines agree up to sign. -/
def Same (v w : J → Bool) : Prop := v = w ∨ v = fun j => !(w j)

theorem same_iff {v w : J → Bool} : Same v w ↔ ∃ e : Bool, ∀ j, v j = xor e (w j) := by
  constructor
  · rintro (h | h)
    · exact ⟨false, fun j => by simp [h]⟩
    · exact ⟨true, fun j => by simp [h]⟩
  · rintro ⟨e, h⟩
    cases e
    · exact Or.inl (funext fun j => by simp [h])
    · exact Or.inr (funext fun j => by simp [h])

theorem Same.refl (v : J → Bool) : Same v v := Or.inl rfl

theorem Same.symm {v w : J → Bool} (h : Same v w) : Same w v := by
  obtain ⟨e, h⟩ := same_iff.1 h
  exact same_iff.2 ⟨e, fun j => by rw [h]; cases e <;> simp⟩

theorem Same.trans {u v w : J → Bool} (h : Same u v) (h' : Same v w) : Same u w := by
  obtain ⟨e, h⟩ := same_iff.1 h
  obtain ⟨e', h'⟩ := same_iff.1 h'
  exact same_iff.2 ⟨xor e e', fun j => by rw [h, h', Bool.xor_assoc]⟩

/-- The lines up to sign. -/
def pair (v : J → ℝ) : Set (J → ℝ) := {v, -v}

theorem pair_eq {v w : J → Bool} : pair (vec v) = pair (vec w) ↔ Same v w := by
  constructor
  · intro h
    have : vec v ∈ pair (vec w) := h ▸ Or.inl rfl
    rcases this with h | h
    · exact Or.inl (vec_inj h)
    · exact Or.inr (vec_inj ((Set.mem_singleton_iff.1 h).trans (vec_not w).symm))
  · rintro (rfl | rfl)
    · rfl
    · rw [vec_not]
      unfold pair
      rw [neg_neg, Set.pair_comm]

/-- The number of different rows up to sign. -/
def types (x : I → J → Bool) : ℕ := (Set.range fun i => pair (vec (x i))).ncard

/-- No two rows agree up to sign. -/
def Distinct (V : P → J → Bool) : Prop := ∀ a b, Same (V a) (V b) → a = b

/-- Copies of the rows of `V`, with signs. -/
def build (f : I → P) (s : I → Bool) (V : P → J → Bool) : I → J → Bool :=
  fun i j => xor (s i) (V (f i) j)

theorem build_same (f : I → P) (s : I → Bool) (V : P → J → Bool) (i : I) :
    Same (build f s V i) (V (f i)) := same_iff.2 ⟨s i, fun _ => rfl⟩

theorem types_build_le [Fintype P] (f : I → P) (s : I → Bool) (V : P → J → Bool) :
    types (build f s V) ≤ Fintype.card P := by
  have h : (Set.range fun i => pair (vec (build f s V i))) ⊆ Set.range fun a => pair (vec (V a)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, (pair_eq.2 (build_same f s V i)).symm⟩
  refine (Set.ncard_le_ncard h (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]

theorem types_build [Fintype P] {f : I → P} (hf : Function.Surjective f) (s : I → Bool)
    {V : P → J → Bool} (hV : Distinct V) : types (build f s V) = Fintype.card P := by
  have h : (Set.range fun i => pair (vec (build f s V i))) = Set.range fun a => pair (vec (V a)) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨f i, (pair_eq.2 (build_same f s V i)).symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨i, rfl⟩ := hf a
      exact ⟨i, pair_eq.2 (build_same f s V i)⟩
  have inj : Function.Injective fun a => pair (vec (V a)) := fun a b e => hV a b (pair_eq.1 e)
  rw [types, h, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- Every array consists of copies of its types. -/
theorem exists_build [Finite I] (x : I → J → Bool) :
    ∃ (f : I → Fin (types x)) (s : I → Bool) (V : Fin (types x) → J → Bool),
      Function.Surjective f ∧ Distinct V ∧ x = build f s V ∧ ∀ a, ∃ i, V a = x i := by
  have fin : (Set.range fun i => pair (vec (x i))).Finite := Set.finite_range _
  let e : ↥(Set.range fun i => pair (vec (x i))) ≃ Fin (types x) := by
    haveI := fin.fintype
    exact Fintype.equivFinOfCardEq (by rw [types, Set.ncard_eq_toFinset_card', Set.toFinset_card])
  let f : I → Fin (types x) := fun i => e ⟨_, i, rfl⟩
  have hf : Function.Surjective f := fun a => by
    obtain ⟨⟨z, i, hi⟩, rfl⟩ := e.surjective a
    exact ⟨i, congrArg e (Subtype.ext hi)⟩
  choose g hg using hf
  have key : ∀ i i', f i = f i' ↔ Same (x i) (x i') := fun i i' => by
    rw [← pair_eq]
    exact ⟨fun h => congrArg Subtype.val (e.injective h), fun h => congrArg e (Subtype.ext h)⟩
  have hs : ∀ i, ∃ c : Bool, ∀ j, x i j = xor c (x (g (f i)) j) := fun i =>
    same_iff.1 ((key _ _).1 (hg (f i)).symm)
  choose s hs using hs
  refine ⟨f, s, fun a => x (g a), fun a => ⟨g a, hg a⟩, fun a b h => ?_, ?_, fun a => ⟨g a, rfl⟩⟩
  · have := (key _ _).2 h
    rwa [hg, hg] at this
  · funext i j
    exact hs i j

end CorankLow
