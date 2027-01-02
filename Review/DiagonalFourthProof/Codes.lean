module

public import Review.DiagonalFourthProof.Shuffle
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! # Balanced sets from pairings and orientations

A set A of half the elements of I is coded by a numbering e of I by pairs (j, b) and an orientation η: it has the elements
e(j, η j). Every A has the same number of codes, for one set I and for a family of sets. -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset

variable {α : Type} [DecidableEq α]

/-- The numberings of I by pairs of positions, with an orientation of each pair. -/
abbrev Code (I : Finset α) (k : ℕ) : Type := (Fin k × Bool ≃ {l // l ∈ I}) × (Fin k → Bool)

/-- The set of a code. -/
def half {I : Finset α} {k : ℕ} (x : Code I k) : Finset α := univ.image fun j => (x.1 (j, x.2 j) : α)

lemma mem_half {I : Finset α} {k : ℕ} (x : Code I k) (j : Fin k) (b : Bool) : (x.1 (j, b) : α) ∈ half x ↔ b = x.2 j := by
  unfold half
  rw [mem_image]
  constructor
  · rintro ⟨i, -, h⟩
    have := x.1.injective (Subtype.ext h)
    rw [Prod.mk.injEq] at this
    rw [← this.2, this.1]
  · rintro rfl; exact ⟨j, mem_univ _, rfl⟩

lemma half_mem {I : Finset α} {k : ℕ} (x : Code I k) : half x ∈ I.powersetCard k := by
  rw [mem_powersetCard]
  constructor
  · intro l hl
    obtain ⟨j, -, rfl⟩ := mem_image.1 hl; exact (x.1 _).2
  · unfold half
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j h
    have := x.1.injective (Subtype.ext h)
    exact (Prod.mk.injEq _ _ _ _ ▸ this).1

/-- Every half has a code. -/
lemma has_code {I : Finset α} {k : ℕ} (hI : #I = 2 * k) {A : Finset α} (hA : A ∈ I.powersetCard k) : ∃ x : Code I k, half x = A := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hA
  have c1 : Fintype.card {l // l ∈ A} = k := by rw [Fintype.card_coe, h2]
  have c2 : Fintype.card {l // l ∈ I \ A} = k := by rw [Fintype.card_coe, card_sdiff_of_subset h1]; omega
  let p : Fin k ≃ {l // l ∈ A} := (Fintype.equivFinOfCardEq c1).symm
  let q : Fin k ≃ {l // l ∈ I \ A} := (Fintype.equivFinOfCardEq c2).symm
  let F : Fin k × Bool → {l // l ∈ I} := fun x => if x.2 = true then ⟨p x.1, h1 (p x.1).2⟩ else ⟨q x.1, (mem_sdiff.1 (q x.1).2).1⟩
  have inj : Function.Injective F := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    have h := congrArg (fun z : {l // l ∈ I} => (z : α)) h
    have P : ∀ i, ((p i : α)) ∈ A := fun i => (p i).2
    have Q : ∀ i, ((q i : α)) ∉ A := fun i => (mem_sdiff.1 (q i).2).2
    cases b <;> cases b' <;> simp only [F, if_true, if_false, Bool.false_eq_true] at h
    · rw [q.injective (Subtype.ext h)]
    · exact absurd (h ▸ P j) (Q i)
    · exact absurd (h ▸ P i) (Q j)
    · rw [p.injective (Subtype.ext h)]
  have bij : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).2 ⟨inj, by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe, hI, mul_comm]⟩
  refine ⟨(Equiv.ofBijective F bij, fun _ => true), ?_⟩
  ext l
  unfold half
  rw [mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩; exact (p j).2
  · intro hl
    refine ⟨p.symm ⟨l, hl⟩, mem_univ _, ?_⟩
    simp [F]

/-- All halves have the same number of codes. -/
lemma same_number {I : Finset α} {k : ℕ} (hI : #I = 2 * k) {A B : Finset α} (hA : A ∈ I.powersetCard k) (hB : B ∈ I.powersetCard k) :
    #{x : Code I k | half x = A} = #{x : Code I k | half x = B} := by
  obtain ⟨x, hx⟩ := has_code hI hA
  obtain ⟨y, hy⟩ := has_code hI hB
  -- flip the orientation of the pairs, then move the numbering
  let t : Fin k × Bool ≃ Fin k × Bool :=
    { toFun := fun p => (p.1, xor p.2 (xor (x.2 p.1) (y.2 p.1)))
      invFun := fun p => (p.1, xor p.2 (xor (x.2 p.1) (y.2 p.1)))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let g : {l // l ∈ I} ≃ {l // l ∈ I} := x.1.symm.trans (t.trans y.1)
  have gm : ∀ l : {l // l ∈ I}, (l : α) ∈ A ↔ (g l : α) ∈ B := by
    intro l
    obtain ⟨⟨j, b⟩, rfl⟩ := x.1.surjective l
    have : g (x.1 (j, b)) = y.1 (j, xor b (xor (x.2 j) (y.2 j))) := by simp [g, t]
    rw [this, ← hx, ← hy, mem_half, mem_half]
    cases b <;> cases x.2 j <;> cases y.2 j <;> simp
  have key : ∀ z : Code I k, half ((z.1.trans g, z.2) : Code I k) = B ↔ half z = A := by
    intro z
    have hz := (mem_powersetCard.1 (half_mem z))
    have hz' := (mem_powersetCard.1 (half_mem ((z.1.trans g, z.2) : Code I k)))
    constructor
    · intro h
      apply eq_of_subset_of_card_le _ (by rw [hz.2, (mem_powersetCard.1 hA).2])
      intro l hl
      obtain ⟨j, -, rfl⟩ := mem_image.1 hl
      rw [gm, ← h]
      exact mem_image.2 ⟨j, mem_univ _, rfl⟩
    · intro h
      apply eq_of_subset_of_card_le _ (by rw [hz'.2, (mem_powersetCard.1 hB).2])
      intro l hl
      obtain ⟨j, -, rfl⟩ := mem_image.1 hl
      change (g (z.1 (j, z.2 j)) : α) ∈ B
      rw [← gm, ← h]
      exact mem_image.2 ⟨j, mem_univ _, rfl⟩
  let G : Code I k ≃ Code I k := (Equiv.equivCongr (Equiv.refl _) g).prodCongr (Equiv.refl _)
  have Gz : ∀ z, G z = (z.1.trans g, z.2) := by intro z; rfl
  apply card_bij (fun z _ => G z)
  · intro z hz
    rw [mem_filter] at hz ⊢
    exact ⟨mem_univ _, by rw [Gz, key]; exact hz.2⟩
  · intro z _ z' _ h; exact G.injective h
  · intro z hz
    refine ⟨G.symm z, ?_, G.apply_symm_apply z⟩
    rw [mem_filter] at hz ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [← key, ← Gz, G.apply_symm_apply]; exact hz.2

/-! ## Families -/

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The proportion of halves with a property is the proportion of codes. -/
theorem codes (I : X → Finset α) (k : X → ℕ) (hI : ∀ a, #(I a) = 2 * k a) (Q : (X → Finset α) → Prop) [DecidablePred Q] :
    #((Fintype.piFinset fun a => (I a).powersetCard (k a)).filter Q) * Fintype.card (∀ a, Code (I a) (k a)) =
      #{x : ∀ a, Code (I a) (k a) | Q fun a => half (x a)} * #(Fintype.piFinset fun a => (I a).powersetCard (k a)) := by
  set P := Fintype.piFinset fun a => (I a).powersetCard (k a) with hP
  have ne : P.Nonempty := by
    rw [hP, Fintype.piFinset_nonempty]
    intro a; rw [powersetCard_nonempty, hI]; omega
  obtain ⟨A0, hA0⟩ := ne
  have fib : ∀ A ∈ P, #{x : ∀ a, Code (I a) (k a) | (fun a => half (x a)) = A} = ∏ a, #{z : Code (I a) (k a) | half z = A0 a} := by
    intro A hA
    rw [← Fintype.card_piFinset fun a => univ.filter fun z : Code (I a) (k a) => half z = A0 a]
    have : #(Fintype.piFinset fun a => univ.filter fun z : Code (I a) (k a) => half z = A0 a) =
        #(Fintype.piFinset fun a => univ.filter fun z : Code (I a) (k a) => half z = A a) := by
      rw [Fintype.card_piFinset, Fintype.card_piFinset]
      exact prod_congr rfl fun a _ => same_number (hI a) (Fintype.mem_piFinset.1 hA0 a) (Fintype.mem_piFinset.1 hA a)
    rw [this]
    congr 1; ext x
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_filter, mem_univ, true_and, funext_iff]
  set c := ∏ a, #{z : Code (I a) (k a) | half z = A0 a}
  have count : ∀ Q : (X → Finset α) → Prop, [DecidablePred Q] → #{x : ∀ a, Code (I a) (k a) | Q fun a => half (x a)} = #(P.filter Q) * c := by
    intro Q _
    have := card_eq_sum_card_fiberwise (f := fun (x : ∀ a, Code (I a) (k a)) a => half (x a))
      (s := univ.filter fun x : ∀ a, Code (I a) (k a) => Q fun a => half (x a)) (t := P.filter Q) (by
        intro x hx
        have hx := (mem_filter.1 (mem_coe.1 hx)).2
        exact mem_coe.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a => half_mem _, hx⟩))
    rw [this, sum_const_nat]
    intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.1 hA
    rw [← fib A h1, filter_filter]
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h ▸ h2, h⟩
  have all := count fun _ => True
  simp only [filter_true, card_univ] at all
  rw [all, count Q]; ring

end DiagonalFourth
