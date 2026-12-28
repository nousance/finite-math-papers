module

public import Review.CubeSectionThresholdProof.ThresholdBase
public import Mathlib.Tactic

@[expose] public section

/-! # Constraints: restriction, the average over assignments, disjoint constraints

The frame of Section 12.2. The restriction `c|β` of a constraint to an assignment `β` of a set `H`
of variables is a constraint on the same variables `Ω`, with the variables `c.vars \ H`. The display
`average` of the paper holds in the form `2^|H| #I = ∑_β #(I|β)`, for every `H`. Constraints with
pairwise disjoint variables hold independently, and a maximal family of them leaves, after
restriction to its variables, only constraints of smaller width. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

variable {Ω : Type}

/-- The assignment that agrees with `β` on `H` and with `x` elsewhere. -/
def merge (H : Finset Ω) (β : H → Bool) (x : Ω → Bool) : Ω → Bool :=
  fun v => if h : v ∈ H then β ⟨v, h⟩ else x v

/-- The restriction `c|β` of a constraint to the assignment `β` of `H`. -/
def restr (c : Constraint Ω) (H : Finset Ω) (β : H → Bool) : Constraint Ω where
  vars := c.vars \ H
  allowed := {y | (fun v : c.vars => if h : (v : Ω) ∈ H then β ⟨v, h⟩
    else y ⟨v, mem_sdiff.2 ⟨v.2, h⟩⟩) ∈ c.allowed}

theorem holds_restr (c : Constraint Ω) (H : Finset Ω) (β : H → Bool) (x : Ω → Bool) :
    (restr c H β).Holds x ↔ c.Holds (merge H β x) := Iff.rfl

theorem vars_restr (c : Constraint Ω) (H : Finset Ω) (β : H → Bool) :
    (restr c H β).vars = c.vars \ H := rfl

/-- `I|β`: the restrictions of the constraints of `I`. -/
def restrSet (I : Finset (Constraint Ω)) (H : Finset Ω) (β : H → Bool) : Finset (Constraint Ω) :=
  I.image fun c => restr c H β

theorem holds_restrSet (I : Finset (Constraint Ω)) (H : Finset Ω) (β : H → Bool) (x : Ω → Bool) :
    (∀ c ∈ restrSet I H β, c.Holds x) ↔ ∀ c ∈ I, c.Holds (merge H β x) := by
  simp [restrSet, holds_restr]

theorem restrSet_mono {I J : Finset (Constraint Ω)} (h : J ⊆ I) (H : Finset Ω) (β : H → Bool) :
    restrSet J H β ⊆ restrSet I H β := image_subset_image h

theorem width_restrSet {I : Finset (Constraint Ω)} {H : Finset Ω} {w : ℕ}
    (h : ∀ c ∈ I, #(c.vars \ H) ≤ w) (β : H → Bool) : ∀ c ∈ restrSet I H β, #c.vars ≤ w := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
  exact h d hd

/-- A preimage in `I` for each constraint of `J' ⊆ I|β`, with at most `#J'` elements. -/
theorem exists_preimage {I J' : Finset (Constraint Ω)} {H : Finset Ω} {β : H → Bool}
    (h : J' ⊆ restrSet I H β) : ∃ J ⊆ I, #J ≤ #J' ∧ J' ⊆ restrSet J H β := by
  have hc : ∀ c ∈ J', ∃ d ∈ I, restr d H β = c := fun c hc => mem_image.mp (h hc)
  choose! g hgI hg using hc
  refine ⟨J'.image g, ?_, card_image_le, ?_⟩
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
    exact hgI c hc
  · intro c hc
    exact mem_image.mpr ⟨g c, mem_image_of_mem g hc, hg c hc⟩

theorem holds_merge_disjoint {c : Constraint Ω} {H : Finset Ω} (h : Disjoint c.vars H)
    (β : H → Bool) (x : Ω → Bool) : c.Holds (merge H β x) ↔ c.Holds x := by
  unfold Constraint.Holds
  have : (fun v : c.vars => merge H β x v) = fun v : c.vars => x v := by
    funext v
    simp [merge, disjoint_left.mp h v.2]
  rw [this]

theorem holds_merge_vars (c : Constraint Ω) (β : c.vars → Bool) (x : Ω → Bool) :
    c.Holds (merge c.vars β x) ↔ β ∈ c.allowed := by
  unfold Constraint.Holds
  have : (fun v : c.vars => merge c.vars β x v) = β := by
    funext v
    simp [merge, v.2]
  rw [this]

theorem holds_of_vars_empty {c : Constraint Ω} (h : c.vars = ∅) (x y : Ω → Bool) :
    c.Holds x ↔ c.Holds y := by
  unfold Constraint.Holds
  have : (fun v : c.vars => x v) = fun v : c.vars => y v := by
    funext v
    exact absurd v.2 (by simp [h])
  rw [this]

variable [Fintype Ω]

/-- The number of assignments at which all constraints of `I` hold. -/
def count (I : Finset (Constraint Ω)) : ℕ :=
  #(univ.filter fun x : Ω → Bool => ∀ c ∈ I, c.Holds x)

theorem prob_eq (I : Finset (Constraint Ω)) :
    prob I = (count I : ℝ) / 2 ^ Fintype.card Ω := rfl

theorem card_assignments : Fintype.card (Ω → Bool) = 2 ^ Fintype.card Ω := by
  simp

theorem count_le (I : Finset (Constraint Ω)) : count I ≤ 2 ^ Fintype.card Ω := by
  rw [← card_assignments]
  exact card_le_univ _

theorem count_anti {I J : Finset (Constraint Ω)} (h : J ⊆ I) : count I ≤ count J := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact fun c hc => hx c (h hc)

theorem count_empty : count (∅ : Finset (Constraint Ω)) = 2 ^ Fintype.card Ω := by
  rw [← card_assignments]
  simp [count]

theorem prob_nonneg (I : Finset (Constraint Ω)) : 0 ≤ prob I := by
  rw [prob_eq]; positivity

theorem prob_le_one (I : Finset (Constraint Ω)) : prob I ≤ 1 := by
  rw [prob_eq, div_le_one (by positivity)]
  exact_mod_cast count_le I

theorem prob_anti {I J : Finset (Constraint Ω)} (h : J ⊆ I) : prob I ≤ prob J := by
  rw [prob_eq, prob_eq]
  gcongr
  exact count_anti h

theorem prob_empty : prob (∅ : Finset (Constraint Ω)) = 1 := by
  rw [prob_eq, count_empty]
  push_cast
  exact div_self (by positivity)

/-- `(β, x) ↦ (merge β x, x|H)`. -/
def mergeEquiv (H : Finset Ω) : (H → Bool) × (Ω → Bool) ≃ (Ω → Bool) × (H → Bool) where
  toFun p := (merge H p.1 p.2, fun v => p.2 v)
  invFun q := (fun v => q.1 v, merge H q.2 q.1)
  left_inv p := by
    obtain ⟨β, x⟩ := p
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp [merge, v.2]
    · by_cases h : v ∈ H <;> simp [merge, h]
  right_inv q := by
    obtain ⟨y, γ⟩ := q
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · by_cases h : v ∈ H <;> simp [merge, h]
    · simp [merge, v.2]

/-- The average over the assignments of `H`, for any property of assignments. -/
theorem average (P : (Ω → Bool) → Prop) [DecidablePred P] (H : Finset Ω) :
    2 ^ #H * #(univ.filter P) = ∑ β : H → Bool, #(univ.filter fun x => P (merge H β x)) := by
  have h1 : ∑ β : H → Bool, #(univ.filter fun x => P (merge H β x)) =
      ∑ p : (H → Bool) × (Ω → Bool), if P (mergeEquiv H p).1 then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [card_filter]
    rfl
  have h2 := Equiv.sum_comp (mergeEquiv H) fun q => if P q.1 then 1 else 0
  rw [h1, h2, Fintype.sum_prod_type, card_filter]
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Display `average` for counts: `2^|H| #I = ∑_β #(I|β)`. -/
theorem count_average (I : Finset (Constraint Ω)) (H : Finset Ω) :
    2 ^ #H * count I = ∑ β : H → Bool, count (restrSet I H β) := by
  unfold count
  rw [average]
  refine sum_congr rfl fun β _ => ?_
  congr 1
  exact filter_congr fun x _ => (holds_restrSet I H β x).symm

/-- Display `average`: `Pr(I) = 2^(-|H|) ∑_β Pr(I|β)`. -/
theorem prob_average (I : Finset (Constraint Ω)) (H : Finset Ω) :
    prob I = (∑ β : H → Bool, prob (restrSet I H β)) / 2 ^ #H := by
  simp only [prob_eq, ← sum_div]
  have h := count_average I H
  have h' : ((2:ℝ) ^ #H) * (count I : ℝ) = ∑ β : H → Bool, (count (restrSet I H β) : ℝ) := by
    exact_mod_cast h
  rw [← h']
  field_simp

theorem count_single (c : Constraint Ω) :
    2 ^ #c.vars * count {c} = #(univ.filter (· ∈ c.allowed)) * 2 ^ Fintype.card Ω := by
  unfold count
  rw [average _ c.vars, ← card_assignments]
  have e : ∀ β : c.vars → Bool, #(univ.filter fun x : Ω → Bool =>
      ∀ d ∈ ({c} : Finset (Constraint Ω)), d.Holds (merge c.vars β x)) =
      if β ∈ c.allowed then Fintype.card (Ω → Bool) else 0 := by
    intro β
    by_cases hβ : β ∈ c.allowed
    · simp only [hβ, ↓reduceIte]
      rw [← card_univ]
      congr 1
      exact filter_true_of_mem fun x _ => by simp [holds_merge_vars, hβ]
    · simp only [hβ, ↓reduceIte]
      rw [card_eq_zero]
      exact filter_false_of_mem fun x _ => by simp [holds_merge_vars, hβ]
  simp only [e]
  rw [← sum_filter, sum_const, smul_eq_mul]

theorem count_insert_disjoint {c : Constraint Ω} {K : Finset (Constraint Ω)}
    (h : ∀ d ∈ K, Disjoint d.vars c.vars) :
    count (insert c K) * 2 ^ Fintype.card Ω = count {c} * count K := by
  have h1 : 2 ^ #c.vars * count (insert c K) = #(univ.filter (· ∈ c.allowed)) * count K := by
    unfold count
    rw [average _ c.vars]
    have e : ∀ β : c.vars → Bool, #(univ.filter fun x : Ω → Bool =>
        ∀ d ∈ insert c K, d.Holds (merge c.vars β x)) =
        if β ∈ c.allowed then #(univ.filter fun x : Ω → Bool => ∀ d ∈ K, d.Holds x) else 0 := by
      intro β
      by_cases hβ : β ∈ c.allowed
      · simp only [hβ, ↓reduceIte]
        congr 1
        refine filter_congr fun x _ => ?_
        simp only [forall_mem_insert, holds_merge_vars, hβ, true_and]
        exact forall₂_congr fun d hd => holds_merge_disjoint (h d hd) β x
      · simp only [hβ, ↓reduceIte]
        rw [card_eq_zero]
        refine filter_false_of_mem fun x _ => ?_
        simp [holds_merge_vars, hβ]
    simp only [e]
    rw [← sum_filter, sum_const, smul_eq_mul]
  have h2 := count_single c
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ #c.vars by positivity)
  calc 2 ^ #c.vars * (count (insert c K) * 2 ^ Fintype.card Ω)
      = (2 ^ #c.vars * count (insert c K)) * 2 ^ Fintype.card Ω := by ring
    _ = #(univ.filter (· ∈ c.allowed)) * 2 ^ Fintype.card Ω * count K := by rw [h1]; ring
    _ = 2 ^ #c.vars * (count {c} * count K) := by rw [← h2]; ring

theorem prob_insert_disjoint {c : Constraint Ω} {K : Finset (Constraint Ω)}
    (h : ∀ d ∈ K, Disjoint d.vars c.vars) : prob (insert c K) = prob {c} * prob K := by
  have e : ((count (insert c K) : ℝ)) * 2 ^ Fintype.card Ω = count {c} * count K := by
    exact_mod_cast count_insert_disjoint h
  simp only [prob_eq]
  have hp : (0:ℝ) < 2 ^ Fintype.card Ω := by positivity
  field_simp
  linear_combination e

/-- A constraint that fails somewhere holds with probability at most `1 - 2^(-w)`. -/
theorem prob_single_le {c : Constraint Ω} {w : ℕ} (hw : #c.vars ≤ w) (hc : ∃ x, ¬ c.Holds x) :
    prob {c} ≤ 1 - 1 / 2 ^ w := by
  obtain ⟨x₀, hx₀⟩ := hc
  have hA : #(univ.filter (· ∈ c.allowed)) + 1 ≤ 2 ^ #c.vars := by
    have hsub : univ.filter (· ∈ c.allowed) ⊆ univ.erase (fun v : c.vars => x₀ v) := by
      intro β hβ
      simp only [mem_filter, mem_univ, true_and] at hβ
      exact mem_erase.mpr ⟨fun e => hx₀ (by rw [Constraint.Holds, ← e]; exact hβ), mem_univ _⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe] at this
    have hp : 0 < 2 ^ #c.vars := by positivity
    omega
  have e : (2:ℝ) ^ #c.vars * count {c} = #(univ.filter (· ∈ c.allowed)) * 2 ^ Fintype.card Ω := by
    exact_mod_cast count_single c
  have hA' : (#(univ.filter (· ∈ c.allowed)) : ℝ) + 1 ≤ 2 ^ #c.vars := by exact_mod_cast hA
  have hpw : (2:ℝ) ^ #c.vars ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw
  have h1 : (0:ℝ) < 2 ^ #c.vars := by positivity
  have h2 : (0:ℝ) < 2 ^ Fintype.card Ω := by positivity
  rw [prob_eq]
  have hq : (count {c} : ℝ) / 2 ^ Fintype.card Ω = #(univ.filter (· ∈ c.allowed)) / 2 ^ #c.vars := by
    rw [div_eq_div_iff h2.ne' h1.ne']
    linarith
  rw [hq, div_le_iff₀ h1]
  have : (1 - 1 / 2 ^ w) * (2:ℝ) ^ #c.vars = 2 ^ #c.vars - 2 ^ #c.vars / 2 ^ w := by ring
  rw [this]
  have : (2:ℝ) ^ #c.vars / 2 ^ w ≤ 1 := by rw [div_le_one (by positivity)]; exact hpw
  linarith

/-- Constraints with pairwise disjoint variables. -/
def Disj (K : Finset (Constraint Ω)) : Prop :=
  ∀ c ∈ K, ∀ d ∈ K, c ≠ d → Disjoint c.vars d.vars

omit [Fintype Ω] in
theorem Disj.mono {K L : Finset (Constraint Ω)} (h : Disj K) (hL : L ⊆ K) : Disj L :=
  fun c hc d hd hcd => h c (hL hc) d (hL hd) hcd

theorem prob_disj_le {K : Finset (Constraint Ω)} (hK : Disj K) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ c ∈ K, prob {c} ≤ ρ) : prob K ≤ ρ ^ #K := by
  induction K using Finset.induction_on with
  | empty => simp [prob_empty]
  | insert c K hcK ih =>
    have hd : ∀ d ∈ K, Disjoint d.vars c.vars := fun d hd =>
      hK d (mem_insert_of_mem hd) c (mem_insert_self _ _) (by rintro rfl; exact hcK hd)
    rw [prob_insert_disjoint hd, card_insert_of_notMem hcK, pow_succ]
    have h1 := ih (hK.mono (subset_insert _ _)) (fun d hd => h d (mem_insert_of_mem hd))
    calc prob {c} * prob K ≤ ρ * ρ ^ #K :=
          mul_le_mul (h c (mem_insert_self _ _)) h1 (prob_nonneg _) hρ
      _ = ρ ^ #K * ρ := mul_comm _ _

omit [Fintype Ω] in
/-- A family of constraints of `I` with pairwise disjoint variables, maximal under inclusion. -/
theorem exists_maximal (I : Finset (Constraint Ω)) :
    ∃ K ⊆ I, Disj K ∧ ∀ c ∈ I, c ∉ K → ∃ d ∈ K, ¬ Disjoint c.vars d.vars := by
  obtain ⟨K, hK, hmax⟩ := exists_max_image (I.powerset.filter Disj) card
    ⟨∅, by simp [Disj]⟩
  rw [mem_filter, mem_powerset] at hK
  refine ⟨K, hK.1, hK.2, fun c hc hcK => ?_⟩
  by_contra hne
  push Not at hne
  have hd : Disj (insert c K) := by
    intro a ha b hb hab
    rw [mem_insert] at ha hb
    rcases ha with h1 | ha' <;> rcases hb with h2 | hb'
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1]; exact hne b hb'
    · rw [h2]; exact (hne a ha').symm
    · exact hK.2 a ha' b hb' hab
  have := hmax (insert c K) (by
    rw [mem_filter, mem_powerset]
    exact ⟨insert_subset hc hK.1, hd⟩)
  rw [card_insert_of_notMem hcK] at this
  omega

theorem one_sub_nonneg (w : ℕ) : (0:ℝ) ≤ 1 - 1 / 2 ^ w := by
  have : (1:ℝ) / 2 ^ w ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  linarith

/-- The step of the proofs of the well-ordering and of Theorem 12.2. For constraints of width at
most `w + 1`, either `q` of them have probability at most `(1 - 2^(-(w+1)))^q`, or after removing
those that hold everywhere there is a set `H` of at most `(w+1) q` variables that every remaining
constraint meets, unless it has no variables: their restrictions have width at most `w`. -/
theorem decompose (w q : ℕ) (I : Finset (Constraint Ω)) (hI : ∀ c ∈ I, #c.vars ≤ w + 1) :
    (∃ J ⊆ I, #J = q ∧ prob J ≤ (1 - 1 / 2 ^ (w + 1)) ^ q) ∨
    ∃ I₀ ⊆ I, ∃ H : Finset Ω, prob I₀ = prob I ∧ #H ≤ (w + 1) * q ∧
      ∀ c ∈ I₀, #(c.vars \ H) ≤ w := by
  set I₀ := I.filter fun c => ∃ x, ¬ c.Holds x with hI₀
  obtain ⟨K, hKI, hK, hmax⟩ := exists_maximal I₀
  by_cases hq : q ≤ #K
  · left
    obtain ⟨J, hJK, hJ⟩ := exists_subset_card_eq hq
    refine ⟨J, hJK.trans (hKI.trans (filter_subset _ _)), hJ, ?_⟩
    rw [← hJ]
    apply prob_disj_le (hK.mono hJK) (one_sub_nonneg _)
    intro c hc
    have hc' := mem_filter.mp (hKI (hJK hc))
    exact prob_single_le (hI c hc'.1) hc'.2
  · right
    refine ⟨I₀, filter_subset _ _, K.biUnion Constraint.vars, ?_, ?_, ?_⟩
    · rw [prob_eq, prob_eq]
      congr 2
      unfold count
      congr 1
      refine filter_congr fun x _ => ⟨fun h c hc => ?_, fun h c hc => h c (filter_subset _ _ hc)⟩
      by_cases hc' : ∃ y, ¬ c.Holds y
      · exact h c (mem_filter.mpr ⟨hc, hc'⟩)
      · push Not at hc'
        exact hc' x
    · calc #(K.biUnion Constraint.vars) ≤ ∑ c ∈ K, #c.vars := card_biUnion_le
        _ ≤ ∑ _c ∈ K, (w + 1) := sum_le_sum fun c hc => hI c (filter_subset _ _ (hKI hc))
        _ = (w + 1) * #K := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ (w + 1) * q := Nat.mul_le_mul_left _ (by omega)
    · intro c hc
      have hw := hI c (filter_subset _ _ hc)
      by_cases hcK : c ∈ K
      · have : c.vars \ K.biUnion Constraint.vars = ∅ :=
          sdiff_eq_empty_iff_subset.mpr (subset_biUnion_of_mem _ hcK)
        simp [this]
      · obtain ⟨d, hd, hnd⟩ := hmax c hc hcK
        obtain ⟨v, hvc, hvd⟩ := not_disjoint_iff.mp hnd
        have hlt : #(c.vars \ K.biUnion Constraint.vars) < #c.vars := by
          apply card_lt_card
          rw [ssubset_iff_of_subset sdiff_subset]
          exact ⟨v, hvc, fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨d, hd, hvd⟩)⟩
        omega

end FiniteMath.Verification.CubeSectionThresholds.Thr
