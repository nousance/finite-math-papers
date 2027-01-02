module

public import Review.ExpansionSuppMoreProof.SharesDefs
public import Review.ExpansionSuppMoreProof.ExamplePlanes
public import Review.ExpansionSuppProof.JointWindow

@[expose] public section

/-! # The example with three fair sign rows of length four -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.SuppMore.Example

open Module Finset
open scoped Classical

abbrev V.Tied {m n : ℕ} := FiniteMath.Verification.ExpansionSuppShares.Tied (m := m) (n := n)

variable {n : ℕ}

theorem four_le (V : Submodule ℝ (Fin n → ℝ)) (hV : finrank ℝ V ≤ 2) :
    (Core.accepted V).card ≤ 4 :=
  (Core.card_le V).trans (Nat.pow_le_pow_right (by norm_num) hV)

theorem four (V : Submodule ℝ (Fin n → ℝ)) (hV : finrank ℝ V = 2) :
    {y | y ∈ V ∧ ∀ i, y i = 1 ∨ y i = -1}.ncard ≤ 4 := by
  refine le_trans ?_ (four_le V hV.le)
  have h : {y | y ∈ V ∧ ∀ i, y i = 1 ∨ y i = -1} ⊆ Core.signs '' (Core.accepted V) := by
    rintro y ⟨hy, hs⟩
    have he : Core.signs (fun i => decide (y i = 1)) = y := by
      funext i
      change sgn (decide (y i = 1)) = y i
      have h1 : sgn true = 1 := rfl
      have h2 : sgn false = -1 := rfl
      rcases hs i with h | h <;> rw [h]
      · simpa using h1
      · have : decide ((-1:ℝ) = 1) = false := by simp; norm_num
        rw [this, h2]
    exact ⟨_, mem_coe.mpr (Core.mem_accepted.mpr (by rw [he]; exact hy)), he⟩
  refine (Set.ncard_le_ncard h ((finite_toSet _).image _)).trans ?_
  exact (Set.ncard_image_le (finite_toSet _)).trans (Set.ncard_coe_finset _).le

/-- An array without zeros comes from a sign array. -/
theorem exists_cast {m : ℕ} (x : Supp.S.Draw m n) (hx : ∀ i j, x i j ≠ 0) : ∃ y, cast y = x := by
  refine ⟨fun i j => decide (x i j = 1), ?_⟩
  funext i j
  have := hx i j
  change (if decide (x i j = 1) then (1 : Fin 3) else 2) = x i j
  generalize x i j = a at *
  fin_cases a <;> simp_all

theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> simp [FiniteMath.Review.ExpansionGeometry.sign]

theorem sgn_inj {a b : Bool} (h : sgn a = sgn b) : a = b := by
  have h1 : sgn true = 1 := rfl
  have h2 : sgn false = -1 := rfl
  cases a <;> cases b <;> simp only [h1, h2] at h ⊢ <;> norm_num at h

theorem tied_cast {m : ℕ} (y : Fin m → Fin n → Bool) (i k : Fin m) :
    V.Tied (cast y) i k ↔ (∀ j, y i j = y k j) ∨ ∀ j, y i j = !y k j := by
  have h : ∀ i j, FiniteMath.Verification.ExpansionSuppShares.real (cast y) i j = sgn (y i j) :=
    letter_cast y
  unfold V.Tied FiniteMath.Verification.ExpansionSuppShares.Tied
  simp only [h, ← sgn_not]
  exact or_congr (forall_congr' fun j => ⟨sgn_inj, congrArg _⟩)
    (forall_congr' fun j => ⟨sgn_inj, congrArg _⟩)

theorem rank_cast (y : Fin 3 → Fin n → Bool) (h : (Supp.S.real (cast y)).rank ≤ 2) :
    ∃ i k, i ≠ k ∧ ((∀ j, y i j = y k j) ∨ ∀ j, y i j = !y k j) := by
  by_contra! hc
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (Supp.S.real (cast y)))
  have hW : finrank ℝ W ≤ 2 := by
    rw [← Matrix.finrank_span_range_row] at h
    exact h
  have hrow : ∀ i, Core.signs (y i) ∈ W := by
    intro i
    refine Submodule.subset_span ⟨i, ?_⟩
    funext j
    exact letter_cast y i j
  let f : Fin 3 × Bool → Fin n → Bool := fun p j => if p.2 then y p.1 j else !y p.1 j
  have hf : ∀ p, f p ∈ Core.accepted W := by
    rintro ⟨i, s⟩
    rw [Core.mem_accepted]
    cases s with
    | true => exact hrow i
    | false =>
      have : Core.signs (f (i, false)) = - Core.signs (y i) := by
        funext j
        exact sgn_not _
      rw [this]
      exact W.neg_mem (hrow i)
  have hn : Nonempty (Fin n) := by
    obtain ⟨j, -⟩ := (hc 0 1 (by decide)).1
    exact ⟨j⟩
  have inj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨k, t⟩ he
    by_cases hik : i = k
    · subst hik
      obtain ⟨j⟩ := hn
      have := congrFun he j
      have hb : ∀ a : Bool, a ≠ !a := by decide
      cases s <;> cases t
      · rfl
      · exact absurd this.symm (hb _)
      · exact absurd this (hb _)
      · rfl
    · exfalso
      obtain ⟨⟨j, hj⟩, l, hl⟩ := hc i k hik
      have h1 := congrFun he j
      have h2 := congrFun he l
      cases s <;> cases t
      · exact hj (Bool.not_inj h1)
      · exact hl (Bool.not_inj (h2.trans (Bool.not_not _).symm))
      · exact hl h2
      · exact hj h1
  have := card_le_card_of_injOn f (s := univ) (t := Core.accepted W) (fun p _ => hf p) inj.injOn
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  exact absurd (this.trans (four_le W hW)) (by norm_num)

theorem cast_rank (y : Fin 3 → Fin n → Bool) {i k : Fin 3} (hik : i ≠ k)
    (h : (∀ j, y i j = y k j) ∨ ∀ j, y i j = !y k j) : (Supp.S.real (cast y)).rank ≤ 2 := by
  let v : Fin 3 → Fin n → ℝ := Supp.S.real (cast y)
  have hv : ∀ i j, v i j = sgn (y i j) := letter_cast y
  rw [← Matrix.finrank_span_range_row]
  have hs : Set.range v ⊆ Submodule.span ℝ (((univ.erase i).image v : Finset _) : Set (Fin n → ℝ)) := by
    rintro _ ⟨a, rfl⟩
    have hk : v k ∈ Submodule.span ℝ (((univ.erase i).image v : Finset _) : Set (Fin n → ℝ)) :=
      Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ (mem_erase.mpr ⟨hik.symm, mem_univ _⟩)))
    by_cases ha : a = i
    · subst ha
      rcases h with h | h
      · rwa [show v a = v k from funext fun j => by rw [hv, hv, h]]
      · rw [show v a = - v k from funext fun j => by rw [Pi.neg_apply, hv, hv, h, sgn_not]]
        exact Submodule.neg_mem _ hk
    · exact Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ (mem_erase.mpr ⟨ha, mem_univ _⟩)))
  refine (Submodule.finrank_mono (Submodule.span_le.mpr hs)).trans ?_
  refine (finrank_span_finset_le_card _).trans (card_image_le.trans ?_)
  rw [card_erase_of_mem (mem_univ _)]
  simp

theorem pair (x : Supp.S.Draw 3 n) (hx : ∀ i j, x i j ≠ 0) :
    (Supp.S.real x).rank ≤ 2 ↔ ∃ i k, i ≠ k ∧ V.Tied x i k := by
  obtain ⟨y, rfl⟩ := exists_cast x hx
  simp only [tied_cast]
  exact ⟨rank_cast y, fun ⟨i, k, hik, h⟩ => cast_rank y hik h⟩

theorem tie_one {a b : Line} : tie a b = 1 ↔ (∀ j, a j = b j) ∨ ∀ j, a j = !b j := by
  unfold tie
  split <;> simp_all

theorem triple (x : Supp.S.Draw 3 4) (hx : ∀ i j, x i j ≠ 0) (h : ∀ i k, V.Tied x i k) :
    Supp.S.number (Supp.S.full 1 3 4) x = 3 := by
  obtain ⟨y, rfl⟩ := exists_cast x hx
  simp only [tied_cast] at h
  rw [number_cast, ties, tie_one.mpr (h 0 1), tie_one.mpr (h 0 2), tie_one.mpr (h 1 2)]

theorem ties_ne {y : Fin 3 → Line} : ties y ≠ 0 ↔ (Supp.S.real (cast y)).rank ≤ 2 := by
  constructor
  · intro h
    by_contra hr
    refine h ?_
    have : ∀ i k, i ≠ k → tie (y i) (y k) = 0 := by
      intro i k hik
      by_contra hc
      have : tie (y i) (y k) = 1 := by unfold tie at hc ⊢; split at hc <;> simp_all
      exact hr (cast_rank y hik (tie_one.mp this))
    rw [ties, this _ _ (by decide), this _ _ (by decide), this _ _ (by decide)]
  · intro hr h
    obtain ⟨i, k, hik, ht⟩ := rank_cast y hr
    have h0 := tie_one.mpr ht
    have hsymm : ∀ a b : Line, tie a b = tie b a := by decide +kernel
    unfold ties at h
    obtain ⟨h1, h2, h3⟩ : tie (y 0) (y 1) = 0 ∧ tie (y 0) (y 2) = 0 ∧ tie (y 1) (y 2) = 0 := by omega
    have : tie (y i) (y k) = 0 := by
      fin_cases i <;> fin_cases k <;> first
        | exact absurd rfl hik
        | assumption
        | rwa [hsymm]
    omega

/-! ### The probabilities -/

theorem union_iff (y : Fin 3 → Line) :
    cast y ∈ Supp.S.union (Supp.S.full 1 3 4) ↔ ties y ≠ 0 := by
  have hfin : {w | w ∈ Supp.S.full 1 3 4 ∧ Supp.S.Holds w (cast y)}.Finite :=
    (Supp.S.coe_list 1 3 4 ▸ finite_toSet (Supp.S.list 1 3 4)).subset (Set.sep_subset _ _)
  rw [← number_cast, Supp.S.number, Ne, Set.ncard_eq_zero hfin, ← Ne, Set.ne_empty_iff_nonempty]
  rfl

theorem tail_iff (y : Fin 3 → Line) :
    cast y ∈ FiniteMath.Verification.ExpansionSuppShares.tail 1 3 4 ↔ ties y ≠ 0 := by
  rw [ties_ne]
  change (Supp.S.real (cast y)).rank + 1 ≤ 3 ↔ _
  omega

theorem pr_fair (E : Set (Supp.S.Draw 3 4)) (g : ℕ → ℝ)
    (h : ∀ y, (if cast y ∈ E then 1 else 0 : ℝ) = g (ties y)) :
    Supp.S.pr 0 0 E = (2688 * g 0 + 1344 * g 1 + 64 * g 3) / 4096 := by
  have h1 : Supp.S.pr 0 0 E = ∑ x, Supp.S.law 0 0 x * if x ∈ E then 1 else 0 :=
    sum_congr rfl fun x _ => by split <;> simp
  rw [h1, sum_fair, sum_congr rfl fun y _ => h y, sum_values]
  norm_num

theorem pr_union : Supp.S.pr 0 0 (Supp.S.union (Supp.S.full 1 3 4)) = 11/32 := by
  rw [pr_fair _ (fun k => if k ≠ 0 then 1 else 0) fun y => by simp only [union_iff]]
  norm_num

theorem pr_tail : Supp.S.pr 0 0 (FiniteMath.Verification.ExpansionSuppShares.tail 1 3 4) = 11/32 := by
  rw [pr_fair _ (fun k => if k ≠ 0 then 1 else 0) fun y => by simp only [tail_iff]]
  norm_num

theorem pr_missed : Supp.S.pr 0 0 (FiniteMath.Verification.ExpansionSuppShares.tail 1 3 4 ∩
    (Supp.S.union (Supp.S.full 1 3 4))ᶜ) = 0 := by
  rw [pr_fair _ (fun _ => 0) fun y => by
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, union_iff, tail_iff]
    simp]
  norm_num

theorem total : ∑ w ∈ Supp.S.list 1 3 4, Supp.S.weight 0 0 w = 3/8 := by
  rw [← Supp.S.sum_law (fun x => Supp.S.number (Supp.S.full 1 3 4) x) _ fun x => by rw [Supp.S.coe_list],
    sum_fair]
  simp only [number_cast]
  rw [sum_values fun k => (k:ℝ)]
  norm_num

theorem total' : ∑ᶠ w ∈ Supp.S.full 1 3 4, Supp.S.weight 0 0 w = 3/8 := by
  rw [← Supp.S.coe_list, finsum_mem_coe_finset, total]

theorem total_planes : ∑ᶠ H ∈ Supp.S.listed 3 1, Supp.S.mass 0 0 H ^ 4 = 3/8 := by
  rw [← Supp.S.coe_planes, finsum_mem_coe_finset, ← total, Supp.S.sum_list, ite_eq_right (by norm_num), add_zero]
  rfl

theorem mixture_eq (x : Supp.S.Draw 3 4) : Supp.S.mixture 0 0 (Supp.S.full 1 3 4) x =
    Supp.S.law 0 0 x * ((Supp.S.number (Supp.S.full 1 3 4) x : ℝ) * (8/3)) := by
  rw [Supp.S.mixture, total', ← Supp.S.coe_list, finsum_mem_coe_finset, Supp.S.number_eq]
  push_cast
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hp : 0 < Supp.S.weight 0 0 w := Supp.S.weight_pos le_rfl (by norm_num) (by norm_num)
    (Supp.S.coe_list 1 3 4 ▸ mem_coe.mpr hw)
  rw [Supp.S.given, Supp.S.pr_holds]
  by_cases h : Supp.S.Holds w x
  · rw [ite_eq_left (show x ∈ {x | Supp.S.Holds w x} from h), ite_eq_left h]
    field_simp
  · rw [ite_eq_right (show x ∉ {x | Supp.S.Holds w x} from h), ite_eq_right h]
    simp

theorem distance : Supp.S.tv (Supp.S.given 0 0 (FiniteMath.Verification.ExpansionSuppShares.tail 1 3 4))
    (Supp.S.mixture 0 0 (Supp.S.full 1 3 4)) = 7/88 := by
  have h : ∀ x : Supp.S.Draw 3 4,
      |Supp.S.given 0 0 (FiniteMath.Verification.ExpansionSuppShares.tail 1 3 4) x -
        Supp.S.mixture 0 0 (Supp.S.full 1 3 4) x| = Supp.S.law 0 0 x *
      |(if x ∈ FiniteMath.Verification.ExpansionSuppShares.tail 1 3 4 then 32/11 else 0) -
        (Supp.S.number (Supp.S.full 1 3 4) x : ℝ) * (8/3)| := by
    intro x
    rw [mixture_eq, Supp.S.given, pr_tail]
    nth_rw 3 [← abs_of_nonneg (Supp.S.law_nonneg (ρ := 0) (δ := 0) le_rfl (by norm_num) (by norm_num) x)]
    rw [← abs_mul]
    congr 1
    split <;> ring
  rw [Supp.S.tv, sum_congr rfl fun x _ => h x, sum_fair]
  simp only [number_cast, tail_iff]
  rw [sum_values fun k => |(if k ≠ 0 then 32/11 else 0) - (k:ℝ) * (8/3)|]
  norm_num [abs_of_pos, abs_of_neg]

end FiniteMath.Boundary.Expansion.SuppMore.Example
end
