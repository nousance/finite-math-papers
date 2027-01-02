module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! The probability that none of many rare local events occurs. -/

noncomputable section
namespace BallsAbs
open Finset
open scoped Classical

variable {G I : Type} [Fintype G] [Fintype I] {X : G → Type} [∀ g, Fintype (X g)]

def pr (W : (∀ g, X g) → ℝ) (E : (∀ g, X g) → Prop) : ℝ := ∑ x with E x, W x

/-- The product law. -/
def prod (w : ∀ g, X g → ℝ) (x : ∀ g, X g) : ℝ := ∏ g, w g (x g)

/-- E depends only on the groups in F. -/
def Only (F : Finset G) (E : (∀ g, X g) → Prop) : Prop := ∀ x y : ∀ g, X g, (∀ g ∈ F, x g = y g) → (E x ↔ E y)

/-- The probability of E given all groups outside F. -/
def cprob (W : (∀ g, X g) → ℝ) (F : Finset G) (x₀ : ∀ g, X g) (E : (∀ g, X g) → Prop) : ℝ :=
  pr W (fun x => (∀ g, g ∉ F → x g = x₀ g) ∧ E x) / pr W (fun x => ∀ g, g ∉ F → x g = x₀ g)

structure Admissible (w : ∀ g, X g → ℝ) (W : (∀ g, X g) → ℝ) (k : ℕ) (α β : ℝ) : Prop where
  full : ∀ x, 0 < W x
  one : ∑ x, W x = 1
  close : ∀ F : Finset G, #F ≤ k → ∀ x₀ : ∀ g, X g, ∀ E, Only F E →
    |cprob W F x₀ E - pr (prod w) E| ≤ α * pr (prod w) E + β

variable {w : ∀ g, X g → ℝ} {W : (∀ g, X g) → ℝ} {k : ℕ} {α β : ℝ}

lemma pr_mono (hW : ∀ x, 0 < W x) {E F : (∀ g, X g) → Prop} (h : ∀ x, E x → F x) : pr W E ≤ pr W F :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.2 ⟨mem_univ _, h x (mem_filter.1 hx).2⟩) fun x _ _ => (hW x).le

lemma pr_nonneg (hW : ∀ x, 0 < W x) (E : (∀ g, X g) → Prop) : 0 ≤ pr W E := sum_nonneg fun x _ => (hW x).le

lemma pr_congr {E F : (∀ g, X g) → Prop} (h : ∀ x, E x ↔ F x) : pr W E = pr W F := by
  rw [show E = F from funext fun x => propext (h x)]

lemma pr_false {E : (∀ g, X g) → Prop} (h : ∀ x, ¬ E x) : pr W E = 0 := by
  unfold pr; rw [filter_false_of_mem (fun x _ => h x), sum_empty]

lemma pr_pos (hW : ∀ x, 0 < W x) {E : (∀ g, X g) → Prop} {x : ∀ g, X g} (h : E x) : 0 < pr W E :=
  sum_pos (fun x _ => hW x) ⟨x, mem_filter.2 ⟨mem_univ _, h⟩⟩

lemma pr_add (E N : (∀ g, X g) → Prop) : pr W E = pr W (fun x => E x ∧ N x) + pr W (fun x => E x ∧ ¬ N x) := by
  unfold pr
  rw [← sum_filter_add_sum_filter_not (univ.filter E) N, filter_filter, filter_filter]
  congr! 

/-- An event E on the groups F is nearly independent of an event N outside F. -/
lemma split (h : Admissible w W k α β) {F : Finset G} (hF : #F ≤ k) {E N : (∀ g, X g) → Prop} (hE : Only F E) (hN : Only Fᶜ N) :
    |pr W (fun x => E x ∧ N x) - pr (prod w) E * pr W N| ≤ (α * pr (prod w) E + β) * pr W N := by
  obtain ⟨p, hp⟩ : ∃ p, p = pr (prod w) E := ⟨_, rfl⟩
  let ρ : (∀ g, X g) → (∀ g : {g // g ∉ F}, X g) := fun x g => x g
  have fib : ∀ E' : (∀ g, X g) → Prop, pr W E' = ∑ z, pr W (fun x => ρ x = z ∧ E' x) := by
    intro E'
    unfold pr
    rw [← sum_fiberwise (g := ρ)]
    refine sum_congr rfl fun z _ => sum_congr ?_ fun _ _ => rfl
    ext x; simp [and_comm]
  rw [fib (fun x => E x ∧ N x), fib N, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  by_cases hz : ∃ x₀, ρ x₀ = z ∧ N x₀
  · obtain ⟨x₀, hx, hN0⟩ := hz
    have e : ∀ x, ρ x = z ↔ ∀ g, g ∉ F → x g = x₀ g := by
      intro x; rw [← hx]
      exact ⟨fun h g hg => congrFun h ⟨g, hg⟩, fun h => funext fun g => h g.1 g.2⟩
    have hNx : ∀ x, ρ x = z → N x := fun x hxz =>
      (hN x x₀ fun g hg => (e x).1 hxz g (mem_compl.1 hg)).2 hN0
    have e1 : pr W (fun x => ρ x = z ∧ E x ∧ N x) = pr W (fun x => (∀ g, g ∉ F → x g = x₀ g) ∧ E x) := by
      refine pr_congr fun x => ?_
      rw [← e]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hNx x h.1⟩⟩
    have e2 : pr W (fun x => ρ x = z ∧ N x) = pr W (fun x => ∀ g, g ∉ F → x g = x₀ g) := by
      refine pr_congr fun x => ?_
      rw [← e]; exact ⟨fun h => h.1, fun h => ⟨h, hNx x h⟩⟩
    have c := h.close F hF x₀ E hE
    unfold cprob at c
    rw [← e1, ← e2, ← hp] at c
    have pos : 0 < pr W (fun x => ρ x = z ∧ N x) :=
      pr_pos h.full (x := x₀) ⟨hx, hN0⟩
    rw [← hp]
    obtain ⟨m, hm⟩ : ∃ m, m = pr W (fun x => ρ x = z ∧ N x) := ⟨_, rfl⟩
    rw [← hm] at c pos ⊢
    have e3 : pr W (fun x => ρ x = z ∧ E x ∧ N x) - p * m = (pr W (fun x => ρ x = z ∧ E x ∧ N x) / m - p) * m := by field_simp
    rw [e3, abs_mul, abs_of_pos pos]
    exact mul_le_mul_of_nonneg_right c pos.le
  · push Not at hz
    have z1 : pr W (fun x => ρ x = z ∧ E x ∧ N x) = 0 := pr_false fun x h => hz x h.1 h.2.2
    have z2 : pr W (fun x => ρ x = z ∧ N x) = 0 := pr_false fun x h => hz x h.1 h.2
    rw [z1, z2]; simp

variable (S : I → Finset G) (A : I → (∀ g, X g) → Prop)

/-- The neighbors of i: the indices that use a common group, and i itself. -/
def Nb (i : I) : Finset I := univ.filter fun j => j = i ∨ ¬ Disjoint (S i) (S j)

/-- No event of the family T occurs. -/
def None (T : Finset I) (x : ∀ g, X g) : Prop := ∀ j ∈ T, ¬ A j x

variable {S A}

structure Family (w : ∀ g, X g → ℝ) (W : (∀ g, X g) → ℝ) (h : ℕ) (δ β : ℝ) (S : I → Finset G) (A : I → (∀ g, X g) → Prop) : Prop where
  adm : Admissible w W (2 * h) δ β
  small : ∀ i, #(S i) ≤ h
  only : ∀ i, Only (S i) (A i)
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 32
  β_le : ∀ i, β ≤ δ * pr (prod w) (A i)
  β_nonneg : 0 ≤ β
  p_nonneg : ∀ E, 0 ≤ pr (prod w) E
  near : ∀ i, ∑ j ∈ Nb S i, pr (prod w) (A j) ≤ δ

variable {h : ℕ} {δ : ℝ}

lemma none_only {T : Finset I} {F : Finset G} (ho : ∀ i, Only (S i) (A i)) (hT : ∀ j ∈ T, Disjoint F (S j)) : Only Fᶜ (None A T) := by
  intro x y hxy
  refine forall₂_congr fun j hj => not_congr (ho j x y fun g hg => hxy g ?_)
  exact mem_compl.2 fun h2 => disjoint_left.1 (hT j hj) h2 hg

lemma none_empty (f : Family w W h δ β S A) : pr W (None A (∅ : Finset I)) = 1 := by
  unfold pr
  rw [filter_true_of_mem (fun x _ j hj => absurd hj (notMem_empty j)), f.adm.one]

/-- Requiring the absence of further events costs at most the sum of their probabilities. -/
lemma union_gen (f : Family w W h δ β S A) (E : (∀ g, X g) → Prop) (T N : Finset I) :
    pr W (fun x => E x ∧ None A T x) - ∑ j ∈ N, pr W (fun x => E x ∧ A j x ∧ None A T x) ≤ pr W (fun x => E x ∧ None A (T ∪ N) x) := by
  induction N using Finset.induction_on with
  | empty => simp
  | insert j N hj ih =>
    rw [sum_insert hj]
    have h1 := pr_add (W := W) (fun x => E x ∧ None A (T ∪ N) x) (A j)
    have h2 : pr W (fun x => (E x ∧ None A (T ∪ N) x) ∧ A j x) ≤ pr W (fun x => E x ∧ A j x ∧ None A T x) :=
      pr_mono f.adm.full fun x hx => ⟨hx.1.1, hx.2, fun l hl => hx.1.2 l (mem_union_left _ hl)⟩
    have h3 : pr W (fun x => (E x ∧ None A (T ∪ N) x) ∧ ¬ A j x) = pr W (fun x => E x ∧ None A (T ∪ insert j N) x) := by
      refine pr_congr fun x => ?_
      rw [union_insert]; unfold None
      simp only [mem_insert, forall_eq_or_imp]; tauto
    linarith

lemma none_union (f : Family w W h δ β S A) (T N : Finset I) :
    pr W (None A T) - ∑ j ∈ N, pr W (fun x => A j x ∧ None A T x) ≤ pr W (None A (T ∪ N)) := by
  have := union_gen f (fun _ => True) T N
  simpa only [true_and] using this

lemma none_insert (T : Finset I) (i : I) :
    pr W (None A (insert i T)) = pr W (None A T) - pr W (fun x => A i x ∧ None A T x) := by
  have h1 := pr_add (W := W) (None A T) (A i)
  have h2 : pr W (fun x => None A T x ∧ A i x) = pr W (fun x => A i x ∧ None A T x) := pr_congr fun x => and_comm
  have h3 : pr W (fun x => None A T x ∧ ¬ A i x) = pr W (None A (insert i T)) := by
    refine pr_congr fun x => ?_
    unfold None; simp only [mem_insert, forall_eq_or_imp]; tauto
  linarith

/-- The nonneighbors of i are nearly independent of an event on the groups of i. -/
lemma far (f : Family w W h δ β S A) (i : I) {T : Finset I} (hT : ∀ j ∈ T, j ∉ Nb S i) :
    (1 - 2 * δ) * pr (prod w) (A i) * pr W (None A T) ≤ pr W (fun x => A i x ∧ None A T x) ∧
      pr W (fun x => A i x ∧ None A T x) ≤ (1 + 2 * δ) * pr (prod w) (A i) * pr W (None A T) := by
  have h1 := split f.adm (F := S i) (by have := f.small i; omega) (f.only i) (none_only (T := T) f.only fun j hj => by
    have := hT j hj
    unfold Nb at this
    simp only [mem_filter, mem_univ, true_and, not_or, not_not] at this
    exact this.2)
  have h2 := pr_nonneg f.adm.full (None A T)
  have h3 := mul_le_mul_of_nonneg_right (f.β_le i) h2
  obtain ⟨h4, h5⟩ := abs_le.1 h1
  constructor <;> nlinarith

lemma ratio (f : Family w W h δ β S A) : ∀ (m : ℕ) (T : Finset I), #T ≤ m → 0 < pr W (None A T) ∧
    ∀ i, i ∉ T → pr W (fun x => A i x ∧ None A T x) ≤ (1 + 8 * δ) * pr (prod w) (A i) * pr W (None A T) := by
  intro m
  induction m with
  | zero =>
    intro T hT
    have : T = ∅ := card_eq_zero.1 (by omega)
    subst this
    refine ⟨?_, fun i _ => ?_⟩
    · have : pr W (None A (∅ : Finset I)) = 1 := none_empty f
      rw [this]; exact one_pos
    · refine (far f i (by simp)).2.trans ?_
      have := pr_nonneg f.adm.full (None A (∅ : Finset I))
      have := f.p_nonneg (A i)
      have := f.δ_pos
      gcongr; linarith
  | succ m ih =>
    intro T hT
    have pos : 0 < pr W (None A T) := by
      rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · exact (ih ∅ (by simp)).1
      · obtain ⟨h1, h2⟩ := ih (T.erase j) (by rw [card_erase_of_mem hj]; omega)
        have h3 := h2 j (notMem_erase _ _)
        rw [← insert_erase hj, none_insert]
        have h4 : pr (prod w) (A j) ≤ δ := (single_le_sum (f := fun j => pr (prod w) (A j)) (fun j _ => f.p_nonneg _)
          (mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩)).trans (f.near j)
        have h5 : (1 + 8 * δ) * pr (prod w) (A j) ≤ 1 / 2 := by
          have := f.δ_pos; have := f.δ_le; have := f.p_nonneg (A j)
          nlinarith
        nlinarith
    refine ⟨pos, fun i hi => ?_⟩
    have hd := f.δ_pos
    have hd2 := f.δ_le
    have hp := f.p_nonneg (A i)
    obtain ⟨T0, hT0⟩ : ∃ T0, T0 = T.filter (· ∉ Nb S i) := ⟨_, rfl⟩
    obtain ⟨T1, hT1⟩ : ∃ T1, T1 = T.filter (· ∈ Nb S i) := ⟨_, rfl⟩
    have hU : T0 ∪ T1 = T := by rw [hT0, hT1, union_comm]; exact filter_union_filter_not_eq _ _
    have a1 : pr W (fun x => A i x ∧ None A T x) ≤ (1 + 2 * δ) * pr (prod w) (A i) * pr W (None A T0) := by
      have hf0 : ∀ j ∈ T0, j ∉ Nb S i := by intro j hj; rw [hT0] at hj; exact (mem_filter.1 hj).2
      have hs0 : ∀ j ∈ T0, j ∈ T := by intro j hj; rw [hT0] at hj; exact (mem_filter.1 hj).1
      exact (pr_mono f.adm.full (F := fun x => A i x ∧ None A T0 x) fun x hx => ⟨hx.1, fun l hl => hx.2 l (hs0 l hl)⟩).trans (far f i hf0).2
    have a2 : (1 - 2 * δ) * pr W (None A T0) ≤ pr W (None A T) := by
      rcases T1.eq_empty_or_nonempty with h1 | h1
      · rw [h1, union_empty] at hU
        rw [hU]; have := pr_nonneg f.adm.full (None A T); nlinarith
      · have c : #T0 ≤ m := by
          have : #T0 + #T1 = #T := by
            rw [← hU]; refine (card_union_of_disjoint ?_).symm
            rw [hT0, hT1]; exact (disjoint_filter_filter_not _ _ _).symm
          have := card_pos.2 h1; omega
        have b1 := none_union f T0 T1
        rw [hU] at b1
        have b2 : ∑ j ∈ T1, pr W (fun x => A j x ∧ None A T0 x) ≤ 2 * δ * pr W (None A T0) := by
          have n0 := pr_nonneg f.adm.full (None A T0)
          have : ∀ j ∈ T1, pr W (fun x => A j x ∧ None A T0 x) ≤ pr (prod w) (A j) * (2 * pr W (None A T0)) := by
            intro j hj
            refine ((ih T0 c).2 j ?_).trans ?_
            · rw [hT0]; rw [hT1] at hj; exact fun h2 => (mem_filter.1 h2).2 (mem_filter.1 hj).2
            · have := f.p_nonneg (A j)
              have : (1 + 8 * δ) * pr (prod w) (A j) ≤ 2 * pr (prod w) (A j) := by gcongr; linarith
              nlinarith
          refine (sum_le_sum this).trans ?_
          rw [← sum_mul]
          have : ∑ j ∈ T1, pr (prod w) (A j) ≤ δ := by
            refine (sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => f.p_nonneg _).trans (f.near i)
            rw [hT1]; intro j hj; exact (mem_filter.1 hj).2
          nlinarith
        linarith
    refine a1.trans ?_
    have n0 := pr_nonneg f.adm.full (None A T0)
    have key : (1 + 2 * δ) * pr W (None A T0) ≤ (1 + 8 * δ) * pr W (None A T) := by
      have : (1 + 2 * δ) ≤ (1 + 8 * δ) * (1 - 2 * δ) := by nlinarith
      calc _ ≤ (1 + 8 * δ) * (1 - 2 * δ) * pr W (None A T0) := mul_le_mul_of_nonneg_right this n0
        _ = (1 + 8 * δ) * ((1 - 2 * δ) * pr W (None A T0)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by linarith)
    have := mul_le_mul_of_nonneg_left key hp
    nlinarith

/-- Dropping neighbors of i from a family costs at most a factor. -/
lemma drop (f : Family w W h δ β S A) (i : I) (T : Finset I) :
    (1 - 2 * δ) * pr W (None A (T.filter (· ∉ Nb S i))) ≤ pr W (None A T) := by
  have hU : T.filter (· ∉ Nb S i) ∪ T.filter (· ∈ Nb S i) = T := by rw [union_comm]; exact filter_union_filter_not_eq _ _
  have b1 := none_union f (T.filter (· ∉ Nb S i)) (T.filter (· ∈ Nb S i))
  rw [hU] at b1
  have hd := f.δ_pos
  have hd2 := f.δ_le
  have n0 := pr_nonneg f.adm.full (None A (T.filter (· ∉ Nb S i)))
  have b2 : ∑ j ∈ T.filter (· ∈ Nb S i), pr W (fun x => A j x ∧ None A (T.filter (· ∉ Nb S i)) x) ≤ δ * (2 * pr W (None A (T.filter (· ∉ Nb S i)))) := by
    have : ∀ j ∈ T.filter (· ∈ Nb S i), pr W (fun x => A j x ∧ None A (T.filter (· ∉ Nb S i)) x) ≤
        pr (prod w) (A j) * (2 * pr W (None A (T.filter (· ∉ Nb S i)))) := by
      intro j hj
      refine ((ratio f _ _ le_rfl).2 j fun h2 => by have h3 := (mem_filter.1 h2).2; exact h3 (mem_filter.1 hj).2).trans ?_
      have := f.p_nonneg (A j)
      have : (1 + 8 * δ) * pr (prod w) (A j) ≤ 2 * pr (prod w) (A j) := by gcongr; linarith
      nlinarith
    refine (sum_le_sum this).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact (sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.1 hj).2) fun j _ _ => f.p_nonneg _).trans (f.near i)
  linarith

lemma one_sub_exp {y : ℝ} (h : y < 1) : Real.exp (-(y / (1 - y))) ≤ 1 - y := by
  have p : 0 < 1 - y := by linarith
  have h1 := Real.add_one_le_exp (y / (1 - y))
  have e : y / (1 - y) + 1 = 1 / (1 - y) := by field_simp; ring
  rw [e] at h1
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) p, ← one_div]; exact h1

theorem lower (f : Family w W h δ β S A) (T : Finset I) :
    Real.exp (-((1 + 32 * δ) * ∑ i ∈ T, pr (prod w) (A i))) ≤ pr W (None A T) := by
  have hd := f.δ_pos
  have hd2 := f.δ_le
  induction T using Finset.induction_on with
  | empty =>
    have : pr W (None A (∅ : Finset I)) = 1 := none_empty f
    rw [this]; simp
  | insert i T hi ih =>
    obtain ⟨pos, h1⟩ := ratio f _ T le_rfl
    have h1 := h1 i hi
    rw [sum_insert hi, none_insert]
    obtain ⟨p, hp⟩ : ∃ p, p = pr (prod w) (A i) := ⟨_, rfl⟩
    have p0 : 0 ≤ p := hp ▸ f.p_nonneg _
    have p1 : p ≤ δ := hp ▸ (single_le_sum (f := fun j => pr (prod w) (A j)) (fun j _ => f.p_nonneg _)
          (mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩)).trans (f.near i)
    rw [← hp] at h1 ⊢
    have y1 : (1 + 8 * δ) * p ≤ 2 * δ := by nlinarith
    have h2 := one_sub_exp (y := (1 + 8 * δ) * p) (by linarith)
    have h3 : (1 + 8 * δ) * p / (1 - (1 + 8 * δ) * p) ≤ (1 + 32 * δ) * p := by
      rw [div_le_iff₀ (by linarith)]
      have : (1 + 8 * δ) ≤ (1 + 32 * δ) * (1 - (1 + 8 * δ) * p) := by nlinarith
      nlinarith
    have h4 : Real.exp (-((1 + 32 * δ) * p)) ≤ 1 - (1 + 8 * δ) * p := (Real.exp_le_exp.2 (neg_le_neg h3)).trans h2
    have e : -((1 + 32 * δ) * (p + ∑ i ∈ T, pr (prod w) (A i))) = -((1 + 32 * δ) * p) + -((1 + 32 * δ) * ∑ i ∈ T, pr (prod w) (A i)) := by ring
    rw [e, Real.exp_add]
    refine (mul_le_mul h4 ih (Real.exp_pos _).le (by linarith)).trans ?_
    linarith

lemma pair (f : Family w W h δ β S A) (i j : I) (T : Finset I) :
    pr W (fun x => A i x ∧ A j x ∧ None A (T.filter (· ∉ Nb S i)) x) ≤ 2 * (pr (prod w) (fun x => A i x ∧ A j x) + β) * pr W (None A T) := by
  obtain ⟨T0, hT0⟩ : ∃ T0, T0 = T.filter (· ∉ Nb S i) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = T0.filter (· ∉ Nb S j) := ⟨_, rfl⟩
  have hd := f.δ_pos
  have hd2 := f.δ_le
  rw [← hT0]
  have a1 : pr W (fun x => A i x ∧ A j x ∧ None A T0 x) ≤ pr W (fun x => (A i x ∧ A j x) ∧ None A T1 x) :=
    pr_mono f.adm.full fun x hx => ⟨⟨hx.1, hx.2.1⟩, fun l hl => hx.2.2 l (by rw [hT1] at hl; exact (mem_filter.1 hl).1)⟩
  have a2 := split f.adm (F := S i ∪ S j) ((card_union_le _ _).trans (by have := f.small i; have := f.small j; omega))
    (E := fun x => A i x ∧ A j x)
    (fun x y hxy => and_congr (f.only i x y fun g hg => hxy g (mem_union_left _ hg)) (f.only j x y fun g hg => hxy g (mem_union_right _ hg)))
    (none_only (T := T1) f.only fun l hl => by
      rw [hT1, hT0] at hl
      obtain ⟨hl, h2⟩ := mem_filter.1 hl
      have h1 := (mem_filter.1 hl).2
      unfold Nb at h1 h2
      simp only [mem_filter, mem_univ, true_and, not_or, not_not] at h1 h2
      exact disjoint_union_left.2 ⟨h1.2, h2.2⟩)
  have a3 := drop f i T
  have a4 := drop f j T0
  rw [← hT0] at a3; rw [← hT1] at a4
  have p0 := f.p_nonneg fun x => A i x ∧ A j x
  obtain ⟨p, hp⟩ : ∃ p, p = pr (prod w) fun x => A i x ∧ A j x := ⟨_, rfl⟩
  rw [← hp] at a2 p0 ⊢
  have a5 := (abs_le.1 a2).2
  have b0 := f.β_nonneg
  have n1 := pr_nonneg f.adm.full (None A T1)
  have n0 := pr_nonneg f.adm.full (None A T0)
  refine a1.trans ?_
  have a6 : (1 - 2 * δ) * ((1 - 2 * δ) * pr W (None A T1)) ≤ pr W (None A T) := (mul_le_mul_of_nonneg_left a4 (by linarith)).trans a3
  have a7 : (1 + δ) * pr W (None A T1) ≤ 2 * pr W (None A T) := by
    have : 1 + δ ≤ 2 * ((1 - 2 * δ) * (1 - 2 * δ)) := by nlinarith
    have := mul_le_mul_of_nonneg_right this n1
    linarith
  have a8 := mul_le_mul_of_nonneg_left a7 (by linarith : 0 ≤ p + β)
  have a9 : 0 ≤ β * δ * pr W (None A T1) := by positivity
  nlinarith

/-- The sum over pairs of distinct neighbors in T, each pair once. -/
def pairs (w : ∀ g, X g → ℝ) (S : I → Finset G) (A : I → (∀ g, X g) → Prop) (T : Finset I) : ℝ :=
  (∑ i ∈ T, ∑ j ∈ T with j ∈ Nb S i ∧ j ≠ i, pr (prod w) (fun x => A i x ∧ A j x)) / 2

lemma nb_symm {i j : I} : j ∈ Nb S i ↔ i ∈ Nb S j := by
  unfold Nb; simp only [mem_filter, mem_univ, true_and]; rw [disjoint_comm, eq_comm]

lemma pairs_insert {T : Finset I} {i : I} (hi : i ∉ T) :
    pairs w S A (insert i T) = pairs w S A T + ∑ j ∈ T with j ∈ Nb S i, pr (prod w) (fun x => A i x ∧ A j x) := by
  unfold pairs
  have e1 : ∀ l ∈ T, ∑ j ∈ insert i T with j ∈ Nb S l ∧ j ≠ l, pr (prod w) (fun x => A l x ∧ A j x) =
      (if l ∈ Nb S i then pr (prod w) (fun x => A i x ∧ A l x) else 0) + ∑ j ∈ T with j ∈ Nb S l ∧ j ≠ l, pr (prod w) (fun x => A l x ∧ A j x) := by
    intro l hl
    have hne : i ≠ l := fun h => hi (h ▸ hl)
    rw [filter_insert]
    by_cases h1 : l ∈ Nb S i
    · rw [ite_eq_left h1, ite_eq_left ⟨nb_symm.1 h1, hne⟩, sum_insert (fun h2 => hi (mem_filter.1 h2).1)]
      congr 2; funext x; rw [and_comm]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (nb_symm.1 h2.1)), zero_add]
  have e2 : (insert i T).filter (fun j => j ∈ Nb S i ∧ j ≠ i) = T.filter fun j => j ∈ Nb S i := by
    ext j; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact absurd h1 h3
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2, fun h3 => hi (h3 ▸ h1)⟩
  rw [sum_insert hi, e2, sum_congr rfl e1, sum_add_distrib, ← sum_filter]; ring

theorem upper (f : Family w W h δ β S A) (T : Finset I) :
    pr W (None A T) ≤ Real.exp (-((1 - 2 * δ) * ∑ i ∈ T, pr (prod w) (A i)) + 2 * pairs w S A T + 2 * #T * (Fintype.card I * β)) := by
  have hd := f.δ_pos
  have hd2 := f.δ_le
  induction T using Finset.induction_on with
  | empty =>
    have : pr W (None A (∅ : Finset I)) = 1 := none_empty f
    rw [this]; simp [pairs]
  | insert i T hi ih =>
    rw [none_insert, sum_insert hi, pairs_insert hi, card_insert_of_notMem hi]
    obtain ⟨T0, hT0⟩ : ∃ T0, T0 = T.filter (· ∉ Nb S i) := ⟨_, rfl⟩
    have n := pr_nonneg f.adm.full (None A T)
    -- remove the neighbors one at a time
    have a1 : pr W (fun x => A i x ∧ None A T0 x) - ∑ j ∈ T with j ∈ Nb S i, pr W (fun x => A i x ∧ A j x ∧ None A T0 x) ≤
        pr W (fun x => A i x ∧ None A T x) := by
      have hU : T0 ∪ T.filter (· ∈ Nb S i) = T := by rw [hT0, union_comm]; exact filter_union_filter_not_eq _ _
      have := union_gen f (A i) T0 (T.filter (· ∈ Nb S i))
      rw [hU] at this; exact this
    have a2 := (far f i (T := T0) (by intro j hj; rw [hT0] at hj; exact (mem_filter.1 hj).2)).1
    have a3 : pr W (None A T) ≤ pr W (None A T0) :=
      pr_mono f.adm.full fun x hx l hl => hx l (by rw [hT0] at hl; exact (mem_filter.1 hl).1)
    have p0 := f.p_nonneg (A i)
    have a4 : (1 - 2 * δ) * pr (prod w) (A i) * pr W (None A T) ≤ (1 - 2 * δ) * pr (prod w) (A i) * pr W (None A T0) :=
      mul_le_mul_of_nonneg_left a3 (mul_nonneg (by linarith) p0)
    have a5 : ∑ j ∈ T with j ∈ Nb S i, pr W (fun x => A i x ∧ A j x ∧ None A T0 x) ≤
        (2 * ∑ j ∈ T with j ∈ Nb S i, pr (prod w) (fun x => A i x ∧ A j x) + 2 * (Fintype.card I * β)) * pr W (None A T) := by
      have : ∀ j ∈ T.filter (fun j => j ∈ Nb S i), pr W (fun x => A i x ∧ A j x ∧ None A T0 x) ≤
          2 * (pr (prod w) (fun x => A i x ∧ A j x) + β) * pr W (None A T) := fun j _ => by rw [hT0]; exact pair f i j T
      refine (sum_le_sum this).trans ?_
      rw [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ n
      have : (#(T.filter fun j => j ∈ Nb S i) : ℝ) * β ≤ Fintype.card I * β :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) f.β_nonneg
      linarith
    obtain ⟨u, hu⟩ : ∃ u, u = -((1 - 2 * δ) * pr (prod w) (A i)) + 2 * ∑ j ∈ T with j ∈ Nb S i, pr (prod w) (fun x => A i x ∧ A j x) +
      2 * (Fintype.card I * β) := ⟨_, rfl⟩
    have a6 : pr W (None A T) - pr W (fun x => A i x ∧ None A T x) ≤ (u + 1) * pr W (None A T) := by rw [hu]; linarith
    refine a6.trans ((mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) n).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (le_of_eq ?_)))
    rw [← Real.exp_add]; congr 1; rw [hu]; push_cast; ring

theorem absence (h a : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ D n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G I : Type) [Fintype G] [Fintype I] (X : G → Type) [∀ g, Fintype (X g)] (w : ∀ g, X g → ℝ) (W : (∀ g, X g) → ℝ)
      (S : I → Finset G) (A : I → (∀ g, X g) → Prop), (∀ g x, 0 ≤ w g x) → Admissible w W (2 * h) δ (1 / (n : ℝ) ^ D) →
      (∀ i, #(S i) ≤ h) → (∀ i, Only (S i) (A i)) → Fintype.card I ≤ n ^ h → (∀ i, 1 / (n : ℝ) ^ a ≤ pr (prod w) (A i)) →
      (∀ i, ∑ j ∈ Nb S i, pr (prod w) (A j) ≤ δ) →
        Real.exp (-((1 + ε) * ∑ i, pr (prod w) (A i))) ≤ pr W (None A univ) ∧
          pr W (None A univ) ≤ Real.exp (-((1 - ε) * ∑ i, pr (prod w) (A i)) + 2 * pairs w S A univ + ε) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min ε 1 / 32 := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; have := lt_min hε one_pos; positivity
  have d1 : 32 * δ ≤ ε := by rw [hδ]; have := min_le_left ε 1; linarith
  have d2 : δ ≤ 1 / 32 := by rw [hδ]; have := min_le_right ε 1; linarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (1 / δ)
  refine ⟨δ, d0, a + 2 * h + 1, n₀ + 1, fun n hn G I _ _ X _ w W S A hw hW hS hA hI hp hq => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have n0 : (0 : ℝ) < n := by linarith
  have nd : 1 / δ ≤ n := hn₀.trans (by exact_mod_cast (show n₀ ≤ n by omega))
  have nd2 : 1 ≤ δ * n := by rw [div_le_iff₀ d0] at nd; linarith
  have pn : ∀ E, 0 ≤ pr (prod w) E := fun E => sum_nonneg fun x _ => prod_nonneg fun g _ => hw g _
  have hβ : 1 / (n : ℝ) ^ (a + 2 * h + 1) ≤ δ * (1 / (n : ℝ) ^ a) := by
    rw [div_le_iff₀ (by positivity)]
    have : δ * (1 / (n : ℝ) ^ a) * (n : ℝ) ^ (a + 2 * h + 1) = (δ * n) * n ^ (2 * h) := by field_simp; ring
    rw [this]; exact one_le_mul_of_one_le_of_one_le nd2 (one_le_pow₀ n1)
  have f : Family w W h δ (1 / (n : ℝ) ^ (a + 2 * h + 1)) S A :=
    ⟨hW, hS, hA, d0, d2, fun i => hβ.trans (mul_le_mul_of_nonneg_left (hp i) d0.le), by positivity, pn, hq⟩
  have U0 : 0 ≤ ∑ i, pr (prod w) (A i) := sum_nonneg fun i _ => pn _
  constructor
  · refine le_trans (Real.exp_le_exp.2 ?_) (lower f univ)
    nlinarith
  · refine (upper f univ).trans (Real.exp_le_exp.2 ?_)
    have h1 : 2 * (#(univ : Finset I) : ℝ) * (Fintype.card I * (1 / (n : ℝ) ^ (a + 2 * h + 1))) ≤ ε := by
      rw [card_univ]
      have c : (Fintype.card I : ℝ) ≤ n ^ h := by exact_mod_cast hI
      calc _ ≤ 2 * (n : ℝ) ^ h * (n ^ h * (1 / (n : ℝ) ^ (a + 2 * h + 1))) := by gcongr
        _ = 2 / ((n : ℝ) ^ a * n) := by field_simp; ring
        _ ≤ 2 / (1 * n) := by gcongr; exact one_le_pow₀ n1
        _ ≤ ε := by rw [one_mul, div_le_iff₀ n0]; nlinarith
    nlinarith

end BallsAbs
