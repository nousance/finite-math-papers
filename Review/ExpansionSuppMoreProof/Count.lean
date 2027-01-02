module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # Counting sign words, and rows with private coordinates -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore

open Module Finset
open scoped Classical

variable {m d : ℕ} {ι : Type}

/-- Overwrite the coordinates `p i`. -/
def put (p : ι → Fin m) (x : Fin m → Bool) (z : ι → Bool) (k : Fin m) : Bool :=
  if h : ∃ i, p i = k then z h.choose else x k

theorem put_p {p : ι → Fin m} (hp : Function.Injective p) (x : Fin m → Bool) (z : ι → Bool) (i : ι) :
    put p x z (p i) = z i := by
  have h : ∃ j, p j = p i := ⟨i, rfl⟩
  rw [put, dite_eq_left h, hp h.choose_spec]

theorem put_off (p : ι → Fin m) (x : Fin m → Bool) (z : ι → Bool) {k : Fin m}
    (hk : k ∉ Set.range p) : put p x z k = x k := dite_eq_right hk

variable [Fintype ι]

/-- Words in which the coordinates `p i` are functions of the other coordinates. -/
theorem card_determined (p : ι → Fin m) (hp : Function.Injective p) (f : ι → (Fin m → Bool) → Bool)
    (Q : (Fin m → Bool) → Prop)
    (hf : ∀ i x y, (∀ k, k ∉ Set.range p → x k = y k) → f i x = f i y)
    (hQ : ∀ x y, (∀ k, k ∉ Set.range p → x k = y k) → Q x → Q y) :
    (univ.filter fun x => Q x ∧ ∀ i, x (p i) = f i x).card * 2 ^ Fintype.card ι =
      (univ.filter Q).card := by
  have hc : (univ : Finset (ι → Bool)).card = 2 ^ Fintype.card ι := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
  rw [← hc, ← card_product]
  refine card_nbij' (fun q => put p q.1 q.2) (fun x => (put p x fun i => f i x, fun i => x (p i)))
    ?_ ?_ ?_ ?_
  · rintro ⟨x, z⟩ h
    have h := (mem_filter.mp (mem_product.mp (mem_coe.mp h)).1).2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hQ x _ (fun k hk => (put_off p x z hk).symm) h.1⟩)
  · intro x h
    have h := (mem_filter.mp (mem_coe.mp h)).2
    refine mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, fun i => ?_⟩, mem_univ _⟩)
    · exact hQ x (put p x fun i => f i x) (fun k hk => (put_off p x _ hk).symm) h
    · change put p x (fun i => f i x) (p i) = f i (put p x fun i => f i x)
      rw [put_p hp]
      exact hf i _ _ fun k hk => (put_off p x _ hk).symm
  · rintro ⟨x, z⟩ h
    have h : ∀ i, x (p i) = f i x := (mem_filter.mp (mem_product.mp (mem_coe.mp h)).1).2.2
    refine Prod.ext ?_ (funext fun i => put_p hp x z i)
    funext k
    change put p (put p x z) (fun i => f i (put p x z)) k = x k
    by_cases hk : k ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hk
      rw [put_p hp, h i]
      exact hf i _ _ fun k hk => put_off p x z hk
    · rw [put_off _ _ _ hk, put_off _ _ _ hk]
  · intro x _
    funext k
    change put p (put p x fun i => f i x) (fun i => x (p i)) k = x k
    by_cases hk : k ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hk
      exact put_p hp _ _ i
    · rw [put_off _ _ _ hk, put_off _ _ _ hk]

/-- The same count without a further condition. -/
theorem card_fixed (p : ι → Fin m) (hp : Function.Injective p) (f : ι → (Fin m → Bool) → Bool)
    (hf : ∀ i x y, (∀ k, k ∉ Set.range p → x k = y k) → f i x = f i y) :
    (univ.filter fun x => ∀ i, x (p i) = f i x).card * 2 ^ Fintype.card ι = 2 ^ m := by
  have h := card_determined p hp f (fun _ => True) hf fun _ _ _ _ => trivial
  refine Eq.trans (congrArg (fun s : Finset (Fin m → Bool) => s.card * 2 ^ Fintype.card ι) ?_) (h.trans ?_)
  · ext x
    simp
  · refine (congrArg Finset.card (Finset.ext fun x => by simp)).trans (b := (univ : Finset (Fin m → Bool)).card) ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- An event which depends on the coordinates `e i` only. -/
theorem card_local {a : ℕ} (e : Fin a → Fin m) (he : Function.Injective e)
    (Q : (Fin a → Bool) → Prop) :
    (univ.filter fun x : Fin m → Bool => Q (x ∘ e)).card * 2 ^ a = (univ.filter Q).card * 2 ^ m := by
  have h1 : (univ.filter fun x : Fin m → Bool => Q (x ∘ e)).card =
      ∑ y ∈ univ.filter Q, (univ.filter fun x : Fin m → Bool => ∀ i, x (e i) = y i).card := by
    rw [card_eq_sum_card_fiberwise (f := fun x => x ∘ e) (t := univ.filter Q)]
    · refine sum_congr rfl fun y hy => congrArg _ ?_
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h i => congrFun h.2 i, fun h => by
        have : x ∘ e = y := funext h
        exact ⟨this ▸ (mem_filter.mp hy).2, this⟩⟩
    · intro x hx
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hx)).2⟩)
  have h2 : ∀ y : Fin a → Bool,
      (univ.filter fun x : Fin m → Bool => ∀ i, x (e i) = y i).card * 2 ^ a = 2 ^ m := by
    intro y
    have h := card_fixed e he (fun i _ => y i) (fun _ _ _ _ => rfl)
    rw [Fintype.card_fin] at h
    convert h
  rw [h1, sum_mul, sum_congr rfl fun y _ => h2 y, sum_const, smul_eq_mul]

/-- Rows are independent when each has a coordinate used by no other row. -/
theorem independent_of_private (v : ι → Fin m → ℝ) (p : ι → Fin m)
    (h1 : ∀ i, v i (p i) ≠ 0) (h0 : ∀ i j, i ≠ j → v i (p j) = 0) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrFun hg (p j)
  rw [Finset.sum_apply, sum_eq_single j (fun i _ hi => by simp [h0 i j hi]) (by simp)] at h
  simpa [h1 j] using h

theorem finrank_of_private (v : ι → Fin m → ℝ) (p : ι → Fin m)
    (h1 : ∀ i, v i (p i) ≠ 0) (h0 : ∀ i j, i ≠ j → v i (p j) = 0) :
    finrank ℝ (Submodule.span ℝ (Set.range v)) = Fintype.card ι :=
  finrank_span_eq_card (independent_of_private v p h1 h0)

omit [Fintype ι] in
/-- A vector satisfies the span of some rows when it satisfies the rows. -/
theorem satisfies_span (v : ι → Fin m → ℝ) (x : Fin m → ℝ) :
    (∀ u ∈ Submodule.span ℝ (Set.range v), ∑ i, u i * x i = 0) ↔ ∀ i, ∑ k, v i k * x k = 0 := by
  constructor
  · exact fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨i, rfl⟩ := hu; exact h i
    | zero => simp
    | add u w _ _ hu hw => simp only [Pi.add_apply, add_mul, sum_add_distrib, hu, hw, add_zero]
    | smul c u _ hu => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hu, mul_zero]

/-- A sum with at most two nonzero terms. -/
theorem sum_two {i j : Fin m} (hij : i ≠ j) (f : Fin m → ℝ) (h : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k, f k = f i + f j := by
  rw [← sum_pair hij]
  symm
  refine sum_subset (subset_univ _) fun k _ hk => ?_
  simp only [mem_insert, mem_singleton, not_or] at hk
  exact h k hk.1 hk.2

theorem sum_three {i j l : Fin m} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (f : Fin m → ℝ)
    (h : ∀ k, k ≠ i → k ≠ j → k ≠ l → f k = 0) : ∑ k, f k = f i + f j + f l := by
  have : ∑ k ∈ ({i, j, l} : Finset (Fin m)), f k = f i + f j + f l := by
    rw [sum_insert (by simp [hij, hil]), sum_pair hjl, add_assoc]
  rw [← this]
  symm
  refine sum_subset (subset_univ _) fun k _ hk => ?_
  simp only [mem_insert, mem_singleton, not_or] at hk
  exact h k hk.1 hk.2.1 hk.2.2

end FiniteMath.Boundary.Expansion.SuppMore
end
