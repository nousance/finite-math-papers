module

public import Review.CubeSectionRateProof.Reduce
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/-! # The inverse theorem gives a box for half of the weights -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

/-- The largest number of sign patterns with the same signed sum. -/
def signHits {n : ℕ} {G : Type} [AddCommGroup G] (v : Fin n → G) : ℕ :=
  univ.sup fun η : Fin n → Bool => #(univ.filter fun η' : Fin n → Bool =>
    ∑ i, (if η' i then v i else - v i) = ∑ i, (if η i then v i else - v i))

/-- Nguyen and Vu, Optimal inverse Littlewood-Offord theorems, Theorems 2.1 and 2.4. -/
def InverseLO : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε → ε < 1 → ∃ (R n₀ : ℕ) (C : ℝ), ∀ n ≥ n₀,
    ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (v : Fin n → G),
      (n:ℝ)^(-A) ≤ (signHits v : ℝ) / 2^n →
      ∃ r ≤ R, ∃ (N : Fin r → ℕ) (γ : Fin r → G),
        Set.InjOn (fun c : Fin r → ℤ => ∑ l, c l • γ l) {c | ∀ l, |c l| ≤ N l} ∧
        (#(univ.filter fun i => ¬ ∃ c : Fin r → ℤ, (∀ l, |c l| ≤ N l) ∧ v i = ∑ l, c l • γ l) : ℝ)
          ≤ ε * n ∧
        (∏ l, (2 * (N l : ℝ) + 1)) ≤ C * ((signHits v : ℝ) / 2^n)⁻¹ * (n:ℝ)^(-(r:ℝ)/2)

lemma maxHits_le_sign {n : ℕ} {G : Type} [AddCommGroup G] (v : Fin n → G) :
    maxHits v ≤ signHits v := by
  refine Finset.sup_le fun x _ => ?_
  refine le_trans ?_ (le_sup (f := fun η : Fin n → Bool => #(univ.filter fun η' : Fin n → Bool =>
    ∑ i, (if η' i then v i else - v i) = ∑ i, (if η i then v i else - v i)))
    (mem_univ fun i => decide (i ∈ x)))
  have hs : ∀ y : Finset (Fin n), ∑ i, (if (decide (i ∈ y)) = true then v i else - v i) =
      ∑ i ∈ y, v i + ∑ i ∈ y, v i - ∑ i, v i := by
    intro y
    have h1 : ∀ i, (if (decide (i ∈ y)) = true then v i else - v i) =
        (if i ∈ y then v i else 0) + (if i ∈ y then v i else 0) - v i := by
      intro i
      by_cases hi : i ∈ y <;> simp [hi]
    simp_rw [h1, sum_sub_distrib, sum_add_distrib]
    rw [sum_ite_mem, univ_inter]
  refine card_le_card_of_injOn (fun y i => decide (i ∈ y)) ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    rw [hs, hs, hy]
  · intro y _ z _ hyz
    ext i
    have := congrFun hyz i
    simpa using this

/-- Dropping terms does not make a single sum less likely. -/
lemma maxHits_sub {κ κ' G : Type*} [Fintype κ] [Fintype κ'] [AddCommGroup G] (w : κ → G)
    (g : κ' ↪ κ) : maxHits w ≤ maxHits (fun i => w (g i)) * 2^(Fintype.card κ - Fintype.card κ') := by
  refine Finset.sup_le fun x₀ _ => ?_
  set z := ∑ i ∈ x₀, w i
  let H : Finset κ := univ.map g
  let g' : {i // i ∈ Hᶜ} ↪ κ := Function.Embedding.subtype _
  have hg' : (univ : Finset {i // i ∈ Hᶜ}).map g' = Hᶜ := by
    ext i; simp [g']
  have hdis : ∀ (x : Finset κ') (y : Finset {i // i ∈ Hᶜ}), Disjoint (x.map g) (y.map g') := by
    intro x y
    refine (disjoint_compl_right (a := H)).mono (map_subset_map.mpr (subset_univ x)) ?_
    exact (map_subset_map.mpr (subset_univ y)).trans hg'.le
  rw [card_filter, sum_split_emb g g' rfl hg', sum_comm]
  have h1 : ∀ y : Finset {i // i ∈ Hᶜ}, ∑ x : Finset κ',
      (if ∑ i ∈ x.map g ∪ y.map g', w i = z then 1 else 0) ≤ maxHits (fun i => w (g i)) := by
    intro y
    have h2 := hits_le_max (fun i => w (g i)) (z - ∑ i ∈ y.map g', w i)
    rw [card_filter] at h2
    refine le_trans (le_of_eq ?_) h2
    refine sum_congr rfl fun x _ => ?_
    rw [sum_union (hdis x y), sum_map]
    by_cases h3 : ∑ i ∈ x, w (g i) = z - ∑ i ∈ y.map g', w i
    · rw [ite_eq_left h3, ite_eq_left (by rw [h3, sub_add_cancel])]
    · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (eq_sub_of_add_eq h))]
  refine (sum_le_card_nsmul _ _ _ fun y _ => h1 y).trans (le_of_eq ?_)
  rw [smul_eq_mul, mul_comm, card_univ, Fintype.card_finset]
  congr 2
  rw [Fintype.card_coe, card_compl, card_map, card_univ]

/-- `maxHits` for a finite set. -/
def setHits {G : Type*} [AddCommGroup G] (W : Finset G) : ℕ := maxHits fun w : W => (w : G)

lemma maxHits_equiv {κ κ' G : Type*} [Fintype κ] [Fintype κ'] [AddCommGroup G] (w : κ → G)
    (g : κ' ≃ κ) : maxHits w ≤ maxHits (fun i => w (g i)) := by
  have := maxHits_sub w g.toEmbedding
  rwa [Fintype.card_congr g, Nat.sub_self, pow_zero, mul_one] at this

lemma setHits_sub {G : Type*} [AddCommGroup G] {W W' : Finset G} (h : W' ⊆ W) :
    setHits W ≤ setHits W' * 2^(#W - #W') := by
  have := maxHits_sub (fun w : W => (w : G)) (⟨fun w : W' => ⟨w, h w.2⟩, fun a b hab =>
    Subtype.ext (congrArg (fun z : W => (z:G)) hab)⟩ : W' ↪ W)
  rw [Fintype.card_coe, Fintype.card_coe] at this
  exact this

/-- Linear combinations with integer coefficients. -/
def lin {G : Type*} [AddCommGroup G] {g : ℕ} (γ : Fin g → G) (c : Fin g → ℤ) : G := ∑ l, c l • γ l

/-- Half of a set of distinct weights lies in a small box. -/
def Step (R n₁ : ℕ) (C₁ : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (W : Finset G) (P : ℝ), n₁ ≤ #W → 0 < P →
    P ≤ (#W:ℝ)^9 → 2^#W ≤ P * setHits W →
    ∃ (N : Fin R → ℕ) (γ : Fin R → G) (S : Finset (Fin R → ℤ)), #S = (#W+1)/2 ∧
      (∀ c ∈ S, ∀ l, |c l| ≤ N l) ∧ S.image (lin γ) ⊆ W ∧ Set.InjOn (lin γ) S ∧
      (∏ l, (2 * (N l : ℝ) + 1)) ≤ C₁ * P / √(#W)

theorem step_of_inverse (H : InverseLO) : ∃ (R n₁ : ℕ) (C₁ : ℝ), 3 ≤ n₁ ∧ 1 ≤ C₁ ∧ Step R n₁ C₁ := by
  obtain ⟨R, n₀, C, hC⟩ := H 9 (1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨R, max n₀ 3, max C 1, le_max_right _ _, le_max_right _ _, ?_⟩
  intro G _ _ W P hn hP hP9 hW
  set n := #W with hnW
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let eW : Fin n ≃ W := W.equivFin.symm
  let v : Fin n → G := fun i => eW i
  have hv : Function.Injective v := Subtype.val_injective.comp eW.injective
  have h1 : (2:ℝ)^n ≤ P * signHits v := by
    refine hW.trans (mul_le_mul_of_nonneg_left ?_ hP.le)
    exact_mod_cast (maxHits_equiv (fun w : W => (w:G)) eW).trans (maxHits_le_sign v)
  have h2 : 1/P ≤ (signHits v : ℝ) / 2^n := by
    rw [div_le_div_iff₀ hP (by positivity)]; linarith
  have h2' : ((signHits v : ℝ) / 2^n)⁻¹ ≤ P := by
    rw [← inv_inv P]
    exact inv_anti₀ (by positivity) (by rw [← one_div]; exact h2)
  obtain ⟨r, hr, N, γ, _, h3, h4⟩ := hC n ((le_max_left _ _).trans hn) G v (by
    refine le_trans ?_ h2
    rw [Real.rpow_neg hnpos.le, ← one_div]
    refine one_div_le_one_div_of_le hP (hP9.trans (le_of_eq ?_))
    rw [← Real.rpow_natCast]; norm_num)
  let cov := univ.filter fun i => ∃ c : Fin r → ℤ, (∀ l, |c l| ≤ N l) ∧ v i = ∑ l, c l • γ l
  have hcov : (n+1)/2 ≤ #cov := by
    have h5 : #cov + #(univ.filter fun i => ¬ ∃ c : Fin r → ℤ, (∀ l, |c l| ≤ N l) ∧
        v i = ∑ l, c l • γ l) = n := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => ∃ c : Fin r → ℤ, (∀ l, |c l| ≤ N l) ∧ v i = ∑ l, c l • γ l)
      rw [card_univ, Fintype.card_fin] at this
      exact this
    have h6 : (#cov : ℝ) + #(univ.filter fun i => ¬ ∃ c : Fin r → ℤ, (∀ l, |c l| ≤ N l) ∧
        v i = ∑ l, c l • γ l) = n := by exact_mod_cast h5
    have h7 : (n:ℝ) ≤ 2 * #cov := by linarith
    have h8 : n ≤ 2 * #cov := by exact_mod_cast h7
    omega
  have hc : ∀ i : cov, ∃ c : Fin r → ℤ, (∀ l, |c l| ≤ N l) ∧ v i = ∑ l, c l • γ l :=
    fun i => (mem_filter.mp i.2).2
  choose c hc1 hc2 using hc
  have hrpos : 1 ≤ r := by
    by_contra h0
    have h0' : r = 0 := by omega
    subst h0'
    have : #cov ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      apply hv
      rw [hc2 ⟨a, ha⟩, hc2 ⟨b, hb⟩]
      simp
    omega
  obtain ⟨S₀, hS₀, hS₀c⟩ := exists_subset_card_eq hcov
  let c' : S₀ → Fin r → ℤ := fun i => c ⟨i, hS₀ i.2⟩
  have hc' : ∀ i : S₀, lin γ (c' i) = v i := fun i => (hc2 ⟨i, hS₀ i.2⟩).symm
  have hci : Function.Injective c' := by
    intro a b hab
    apply Subtype.ext
    apply hv
    rw [← hc' a, ← hc' b, hab]
  have hprod : (∏ l, (2 * (N l : ℝ) + 1)) ≤ max C 1 * P / √n := by
    refine h4.trans ?_
    have h9 : (n:ℝ)^(-(r:ℝ)/2) ≤ (√n)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hnpos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      have : (1:ℝ) ≤ r := by exact_mod_cast hrpos
      linarith
    rw [div_eq_mul_inv]
    have h10 : (0:ℝ) ≤ ((signHits v : ℝ) / 2^n)⁻¹ := by positivity
    have h11 : (0:ℝ) ≤ max C 1 := zero_le_one.trans (le_max_right _ _)
    have h12 : (0:ℝ) ≤ (n:ℝ)^(-(r:ℝ)/2) := by positivity
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) h10) h12).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h2' h11) h9 h12 (mul_nonneg h11 hP.le))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hlin : ∀ d : Fin r → ℤ, lin (Fin.append γ (0 : Fin t → G)) (Fin.append d 0) = lin γ d := by
    intro d
    simp [lin, Fin.sum_univ_add]
  refine ⟨Fin.append N 0, Fin.append γ 0, univ.image fun i => Fin.append (c' i) 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective, card_univ, Fintype.card_coe, hS₀c]
    intro a b hab
    apply hci
    funext l
    have := congrFun hab (Fin.castAdd t l)
    simpa using this
  · intro d hd l
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simpa using hc1 _ l
    · simp
  · intro w hw
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    rw [hlin, hc']
    exact (eW i).2
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rw [hlin, hlin, hc', hc'] at hab
    rw [Subtype.ext (hv hab)]
  · rw [Fin.prod_univ_add]
    simpa using hprod

end CubeRate
