module

public import Review.ExpansionProof.CoreHalf
public import Mathlib.GroupTheory.Perm.Centralizer

@[expose] public section

/-! # Equal signed sums on a perfect matching -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Function Core
open scoped Classical

variable {m l : ℕ}

/-- A perfect matching, given by its involution. -/
def Matching (f : Fin m → Fin m) : Prop := ∀ i, f (f i) = i ∧ f i ≠ i

/-- All signed pair sums are equal. -/
def pairSpace (f : Fin m → Fin m) (b : Fin m → Bool) : Space m where
  carrier := {x | ∀ i j, sign (b i) * x i + sign (b (f i)) * x (f i) =
    sign (b j) * x j + sign (b (f j)) * x (f j)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i j
    simp only [Pi.add_apply]
    linear_combination hx i j + hy i j
  smul_mem' := by
    intro c x hx i j
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * hx i j

theorem mem_pairSpace {f : Fin m → Fin m} {b : Fin m → Bool} {x : Fin m → ℝ} :
    x ∈ pairSpace f b ↔ ∀ i j, sign (b i) * x i + sign (b (f i)) * x (f i) =
      sign (b j) * x j + sign (b (f j)) * x (f j) := Iff.rfl

/-- A matching lists its pairs. -/
theorem matching_list {f : Fin m → Fin m} (hf : Matching f) :
    ∃ l, m = 2 * l ∧ ∃ e : Fin l × Bool ≃ Fin m, ∀ i c, f (e (i, c)) = e (i, !c) := by
  let R := univ.filter fun i : Fin m => i < f i
  let r := R.equivFin.symm
  have hr (i) : (r i).val < f (r i).val := (mem_filter.mp (r i).property).2
  let g : Fin R.card × Bool → Fin m := fun p => if p.2 then (r p.1).val else f (r p.1).val
  have hg : Bijective g := by
    constructor
    · rintro ⟨i, c⟩ ⟨j, d⟩ h
      have hi := hr i
      have hj := hr j
      cases c <;> cases d <;> simp only [g, ite_true, Bool.false_eq_true, ite_false] at h
      · have h' := congrArg f h
        rw [(hf _).1, (hf _).1] at h'
        rw [r.injective (Subtype.ext h')]
      · have h' := congrArg f h
        rw [(hf _).1] at h'
        rw [h] at hi
        rw [← h'] at hj
        exact absurd (hi.trans hj) (lt_irrefl _)
      · have h' := congrArg f h
        rw [(hf _).1] at h'
        rw [h'] at hi
        rw [h] at hi
        exact absurd (hi.trans hj) (lt_irrefl _)
      · rw [r.injective (Subtype.ext h)]
    · intro i
      rcases lt_or_gt_of_ne (hf i).2 with h | h
      · refine ⟨(r.symm ⟨f i, mem_filter.mpr ⟨mem_univ _, by rw [(hf i).1]; exact h⟩⟩, false), ?_⟩
        simp only [g, Equiv.apply_symm_apply, Bool.false_eq_true, ite_false, (hf i).1]
      · refine ⟨(r.symm ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩, true), ?_⟩
        simp only [g, Equiv.apply_symm_apply, ite_true]
  refine ⟨R.card, ?_, Equiv.ofBijective g hg, ?_⟩
  · have h := Fintype.card_congr (Equiv.ofBijective g hg)
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at h
    omega
  · intro i c
    cases c
    · simp only [Equiv.ofBijective_apply, g, Bool.false_eq_true, ite_false, (hf _).1,
        Bool.not_false, ite_true]
    · simp only [Equiv.ofBijective_apply, g, Bool.false_eq_true, ite_false,
        Bool.not_true, ite_true]

section Coordinates

variable {f : Fin m → Fin m} {b : Fin m → Bool} (e : Fin l × Bool ≃ Fin m)
  (he : ∀ i c, f (e (i, c)) = e (i, !c))

include he in
theorem mem_iff_list {x : Fin m → ℝ} : x ∈ pairSpace f b ↔ ∀ i j,
    sign (b (e (i, true))) * x (e (i, true)) + sign (b (e (i, false))) * x (e (i, false)) =
      sign (b (e (j, true))) * x (e (j, true)) +
        sign (b (e (j, false))) * x (e (j, false)) := by
  rw [mem_pairSpace]
  constructor
  · intro h i j
    simpa only [he, Bool.not_true] using h (e (i, true)) (e (j, true))
  · intro h i j
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨j, d⟩, rfl⟩ := e.surjective j
    have := h i j
    cases c <;> cases d <;> simp only [he, Bool.not_true, Bool.not_false] <;> linarith

include he in
theorem finrank_pairSpace (hl : 0 < l) : finrank ℝ (pairSpace f b) = l + 1 := by
  let o : Fin l := ⟨0, hl⟩
  let φ : pairSpace f b →ₗ[ℝ] (Fin l → ℝ) × ℝ :=
    { toFun := fun x => (fun i => x.val (e (i, true)),
        sign (b (e (o, true))) * x.val (e (o, true)) +
          sign (b (e (o, false))) * x.val (e (o, false)))
      map_add' := by
        intro x y
        refine Prod.ext rfl ?_
        simp only [Submodule.coe_add, Pi.add_apply, Prod.snd_add]
        ring
      map_smul' := by
        intro c x
        refine Prod.ext rfl ?_
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Prod.smul_snd,
          RingHom.id_apply]
        ring }
  have hb : Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 (i) : x.val (e (i, true)) = 0 := congrFun (congrArg Prod.fst hx) i
      have h2 : sign (b (e (o, true))) * x.val (e (o, true)) +
          sign (b (e (o, false))) * x.val (e (o, false)) = 0 := congrArg Prod.snd hx
      apply Subtype.ext
      funext q
      obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective q
      cases c
      · have h := (mem_iff_list e he).mp x.property i o
        rw [h2, h1, mul_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left (sign_ne_zero _)
      · exact h1 i
    · rintro ⟨y, t⟩
      let x : Fin m → ℝ := fun q =>
        if (e.symm q).2 then y (e.symm q).1
          else sign (b q) * (t - sign (b (e ((e.symm q).1, true))) * y (e.symm q).1)
      have h1 (i) : x (e (i, true)) = y i := by simp [x]
      have h2 (i) : x (e (i, false)) =
          sign (b (e (i, false))) * (t - sign (b (e (i, true))) * y i) := by simp [x]
      have h3 (i) : sign (b (e (i, true))) * x (e (i, true)) +
          sign (b (e (i, false))) * x (e (i, false)) = t := by
        rw [h1, h2, ← mul_assoc, sign_mul_self]
        ring
      exact ⟨⟨x, (mem_iff_list e he).mpr fun i j => by rw [h3, h3]⟩,
        Prod.ext (funext h1) (h3 o)⟩
  rw [(LinearEquiv.ofBijective φ hb).finrank_eq, finrank_prod, finrank_pi, Fintype.card_fin,
    finrank_self]

/-- Sign patterns on l pairs whose sums agree. -/
def balancedPairs (l : ℕ) : Finset (Fin l → Bool × Bool) :=
  {fun _ => (true, true)} ∪ ({fun _ => (false, false)} ∪
    Fintype.piFinset fun _ => {(true, false), (false, true)})

theorem card_balancedPairs (hl : 0 < l) : (balancedPairs l).card = 2 ^ l + 2 := by
  let o : Fin l := ⟨0, hl⟩
  rw [balancedPairs, card_union_of_disjoint, card_union_of_disjoint, card_singleton,
    card_singleton, Fintype.card_piFinset]
  · simp only [prod_const, card_univ, Fintype.card_fin]
    rw [card_pair (by decide)]
    ring
  · rw [disjoint_singleton_left, Fintype.mem_piFinset]
    intro h
    exact absurd (h o) (by decide)
  · rw [disjoint_singleton_left, mem_union, mem_singleton, Fintype.mem_piFinset]
    rintro (h | h)
    · exact absurd (congrFun h o) (by decide)
    · exact absurd (h o) (by decide)

theorem mem_balancedPairs (z : Fin l → Bool × Bool) : z ∈ balancedPairs l ↔
    ∀ i j, sign (z i).1 + sign (z i).2 = sign (z j).1 + sign (z j).2 := by
  have hs : ∀ p q : Bool × Bool, sign p.1 + sign p.2 = sign q.1 + sign q.2 ↔
      (p = (true, true) ∧ q = (true, true)) ∨ (p = (false, false) ∧ q = (false, false)) ∨
        (p.1 ≠ p.2 ∧ q.1 ≠ q.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
  have ht : ∀ p : Bool × Bool, p ∈ ({(true, false), (false, true)} : Finset (Bool × Bool)) ↔
      p.1 ≠ p.2 := by decide
  rw [balancedPairs, mem_union, mem_union, mem_singleton, mem_singleton, Fintype.mem_piFinset]
  simp only [ht, hs]
  constructor
  · rintro (h | h | h) i j
    · simp [h]
    · simp [h]
    · exact Or.inr (Or.inr ⟨h i, h j⟩)
  · intro h
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact Or.inr (Or.inr fun i => i.elim0)
    let o : Fin l := ⟨0, hl⟩
    rcases h o o with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
    · refine Or.inl (funext fun i => ?_)
      rcases h i o with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
      · exact h1
      · rw [h0] at h1
        exact absurd h1 (by decide)
      · rw [h0] at h1
        exact absurd rfl h1
    · refine Or.inr (Or.inl (funext fun i => ?_))
      rcases h i o with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
      · rw [h0] at h1
        exact absurd h1 (by decide)
      · exact h1
      · rw [h0] at h1
        exact absurd rfl h1
    · refine Or.inr (Or.inr fun i => ?_)
      rcases h i o with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨h1, -⟩
      · rw [h1] at h0
        exact absurd rfl h0
      · rw [h1] at h0
        exact absurd rfl h0
      · exact h1

theorem sign_match (a c : Bool) : sign a * sign c = sign (a == c) := by
  cases a <;> cases c <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

include he in
theorem accepted_pairSpace (hl : 0 < l) : (accepted (pairSpace f b)).card = 2 ^ l + 2 := by
  rw [← card_balancedPairs hl]
  apply card_bij' (fun y _ => fun i => (b (e (i, true)) == y (e (i, true)),
      b (e (i, false)) == y (e (i, false))))
    (fun z _ => fun q => b q == if (e.symm q).2 then (z (e.symm q).1).1 else (z (e.symm q).1).2)
  · intro y hy
    rw [mem_balancedPairs]
    intro i j
    have h := (mem_iff_list e he).mp (mem_accepted.mp hy) i j
    simpa only [signs, comp_apply, sign_match] using h
  · intro z hz
    rw [mem_balancedPairs] at hz
    rw [mem_accepted, mem_iff_list e he]
    intro i j
    have hc : ∀ a c : Bool, (a == (a == c)) = c := by decide
    simpa only [signs, comp_apply, sign_match, Equiv.symm_apply_apply, ite_true,
      Bool.false_eq_true, ite_false, hc] using hz i j
  · intro y _
    funext q
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective q
    have hc : ∀ a c : Bool, (a == (a == c)) = c := by decide
    cases c <;> simp only [Equiv.symm_apply_apply, ite_true, Bool.false_eq_true, ite_false, hc]
  · intro z _
    funext i
    have hc : ∀ a c : Bool, (a == (a == c)) = c := by decide
    simp only [Equiv.symm_apply_apply, ite_true, Bool.false_eq_true, ite_false, hc]

end Coordinates

end FiniteMath.Boundary.Expansion.Supp
end
