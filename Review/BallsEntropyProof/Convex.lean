module

public import Review.BallsEntropyProof.Weight

@[expose] public section

/-! Convexity of the mean log binomial coefficient. -/

noncomputable section
namespace BallsEnt
open Finset
open scoped Classical
open BallsFill (words mem_words card_words mean)

variable {ι : Type} [Fintype ι]

def res (J : Finset ι) (x : ι → Bool) : ↥J → Bool := fun a => x a.1

lemma wgt_split (J : Finset ι) (x : ι → Bool) : wgt x = wgt (res J x) + #{i ∈ Jᶜ | x i = true} := by
  unfold wgt res
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.sum_coe_sort J (fun i => if x i = true then 1 else 0), Finset.sum_add_sum_compl]

lemma wgt_off {J : Finset ι} {x y : ι → Bool} (h : ∀ i, i ∉ J → y i = x i) :
    wgt y = wgt x ↔ wgt (res J y) = wgt (res J x) := by
  rw [wgt_split J x, wgt_split J y]
  have : #{i ∈ Jᶜ | y i = true} = #{i ∈ Jᶜ | x i = true} := by
    congr 1; exact Finset.filter_congr fun i hi => by rw [h i (mem_compl.1 hi)]
  omega

/-- Words of the same weight that agree off J. -/
lemma count_on (J : Finset ι) (x : ι → Bool) :
    #{y : ι → Bool | wgt y = wgt x ∧ ∀ i, i ∉ J → y i = x i} = (#J).choose (wgt (res J x)) := by
  have : (#J).choose (wgt (res J x)) = #(words ↥J (wgt (res J x))) := by rw [card_words, Fintype.card_coe]
  rw [this]
  refine Finset.card_nbij' (res J) (fun z i => if h : i ∈ J then z ⟨i, h⟩ else x i) ?_ ?_ ?_ ?_
  · intro y hy
    have hy := (mem_filter.1 (mem_coe.1 hy)).2
    exact mem_coe.2 (mem_words.2 ((wgt_off hy.2).1 hy.1))
  · intro z hz
    have hz := mem_words.1 (mem_coe.1 hz)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, fun i hi => by simp [hi]⟩)
    rw [wgt_off (J := J) (fun i hi => by simp [hi])]
    refine Eq.trans ?_ hz
    have : res J (fun i => if h : i ∈ J then z ⟨i, h⟩ else x i) = z := by funext a; simp [res]
    rw [this]; rfl
  · intro y hy
    have hy := (mem_filter.1 (mem_coe.1 hy)).2
    funext i
    by_cases hi : i ∈ J
    · simp [hi, res]
    · simp [hi, hy.2 i hi]
  · intro z _; funext a; simp [res]

lemma mean_on (p : ℝ) (J : Finset ι) :
    ∑ x : ι → Bool, wt p x * Real.log ((#J).choose (wgt (res J x))) = mean (#J) p := by
  have h1 := marginal p J (fun z => Real.log ((#J).choose (wgt z)))
  have h2 := sum_weight (H := ↥J) p (fun t => Real.log ((#J).choose t))
  rw [Fintype.card_coe] at h2
  exact h1.trans (by unfold mean; convert h2)

lemma class_ineq {Ω : Type} (C : Finset Ω) (f g : Ω → Bool) :
    ∑ x ∈ C, ((#{y ∈ C | f y = f x} : ℝ) * #{y ∈ C | g y = g x} / #{y ∈ C | f y = f x ∧ g y = g x}) ≤ (#C : ℝ) ^ 2 := by
  have h1 : ∑ x ∈ C, ((#{y ∈ C | f y = f x} : ℝ) * #{y ∈ C | g y = g x} / #{y ∈ C | f y = f x ∧ g y = g x}) =
      ∑ q : Bool × Bool, ∑ x ∈ C with (f x, g x) = q, ((#{y ∈ C | f y = f x} : ℝ) * #{y ∈ C | g y = g x} / #{y ∈ C | f y = f x ∧ g y = g x}) :=
    (Finset.sum_fiberwise _ _ _).symm
  rw [h1]
  have h2 : ∀ q : Bool × Bool, ∑ x ∈ C with (f x, g x) = q, ((#{y ∈ C | f y = f x} : ℝ) * #{y ∈ C | g y = g x} / #{y ∈ C | f y = f x ∧ g y = g x})
      ≤ (#{y ∈ C | f y = q.1} : ℝ) * #{y ∈ C | g y = q.2} := by
    rintro ⟨u, v⟩
    rw [Finset.sum_congr rfl (g := fun _ => (#{y ∈ C | f y = u} : ℝ) * #{y ∈ C | g y = v} / #{y ∈ C | f y = u ∧ g y = v})
      (fun x hx => by
        have := (mem_filter.1 hx).2
        rw [Prod.mk.injEq] at this
        rw [this.1, this.2])]
    rw [sum_const, nsmul_eq_mul]
    have e : #{x ∈ C | (f x, g x) = (u, v)} = #{y ∈ C | f y = u ∧ g y = v} := by
      congr 1
    rw [e]
    by_cases h0 : (#{y ∈ C | f y = u ∧ g y = v} : ℝ) = 0
    · rw [h0]; simp; positivity
    · rw [mul_div_cancel₀ _ h0]
  refine (Finset.sum_le_sum fun q _ => h2 q).trans (le_of_eq ?_)
  have h3 : ∀ f : Ω → Bool, (#{y ∈ C | f y = true} : ℝ) + #{y ∈ C | f y = false} = #C := by
    intro f
    have := Finset.card_filter_add_card_filter_not (s := C) (fun y => f y = true)
    simp only [Bool.not_eq_true] at this
    exact_mod_cast this
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [sq]
  nth_rewrite 1 [← h3 f]
  rw [← h3 g]; ring

lemma convex_aux {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (j : ℕ) (u v : ι) (huv : u ≠ v) (hι : Fintype.card ι = j + 2) :
    2 * mean (j + 1) p ≤ mean (j + 2) p + mean j p := by
  let N : Finset ι → (ι → Bool) → ℝ := fun J x => (#J).choose (wgt (res J x))
  have hN : ∀ J x, N J x = #{y : ι → Bool | wgt y = wgt x ∧ ∀ i, i ∉ J → y i = x i} := fun J x => by rw [count_on]
  have hNpos : ∀ J x, 0 < N J x := by
    intro J x; rw [hN]; exact_mod_cast card_pos.2 ⟨x, by simp⟩
  have hmean : ∀ J : Finset ι, ∑ x : ι → Bool, wt p x * Real.log (N J x) = mean (#J) p := fun J => mean_on p J
  have c0 : #(univ : Finset ι) = j + 2 := by simp [hι]
  have c1 : #({u}ᶜ : Finset ι) = j + 1 := by rw [card_compl]; simp [hι]
  have c2 : #({v}ᶜ : Finset ι) = j + 1 := by rw [card_compl]; simp [hι]
  have c3 : #({u, v}ᶜ : Finset ι) = j := by rw [card_compl, card_pair huv]; simp [hι]
  have hg := gibbs (fun x : ι → Bool => wt p x) (fun x => N {u}ᶜ x * N {v}ᶜ x / (N univ x * N {u, v}ᶜ x))
    (fun x => (wt_pos h0 h1 x).le) (fun x => by have := hNpos {u}ᶜ x; have := hNpos {v}ᶜ x; have := hNpos univ x; have := hNpos {u, v}ᶜ x; positivity) ?_
  · have e : ∀ x : ι → Bool, wt p x * Real.log (N {u}ᶜ x * N {v}ᶜ x / (N univ x * N {u, v}ᶜ x)) =
        wt p x * Real.log (N {u}ᶜ x) + wt p x * Real.log (N {v}ᶜ x) - wt p x * Real.log (N univ x) - wt p x * Real.log (N {u, v}ᶜ x) := by
      intro x
      rw [Real.log_div (mul_pos (hNpos _ _) (hNpos _ _)).ne' (mul_pos (hNpos _ _) (hNpos _ _)).ne',
        Real.log_mul (hNpos _ _).ne' (hNpos _ _).ne', Real.log_mul (hNpos _ _).ne' (hNpos _ _).ne']
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hmean, hmean, hmean, hmean, c0, c1, c2, c3] at hg
    linarith
  · -- group by weight
    have hm : ∀ x ∈ (univ : Finset (ι → Bool)), wgt x ∈ (univ : Finset (ι → Bool)).image wgt := fun x hx => mem_image_of_mem _ hx
    rw [← Finset.sum_fiberwise_of_maps_to hm (fun x => wt p x), ← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_le_sum fun s _ => ?_
    set C := univ.filter (fun x : ι → Bool => wgt x = s) with hC
    by_cases hCe : C = ∅
    · rw [hCe]; simp
    have hCpos : (0 : ℝ) < #C := by exact_mod_cast card_pos.2 (nonempty_iff_ne_empty.2 hCe)
    have key := class_ineq C (fun x => x u) (fun x => x v)
    have ew : ∀ x ∈ C, wt p x = p ^ s * (1 - p) ^ (Fintype.card ι - s) := fun x hx => by
      rw [wt_eq, (mem_filter.1 hx).2]
    have en : ∀ x ∈ C, N {u}ᶜ x * N {v}ᶜ x / (N univ x * N {u, v}ᶜ x) =
        ((#{y ∈ C | y u = x u} : ℝ) * #{y ∈ C | y v = x v} / #{y ∈ C | y u = x u ∧ y v = x v}) / #C := by
      intro x hx
      have hx := (mem_filter.1 hx).2
      rw [hN, hN, hN, hN, hC, hx]
      have a1 : (univ.filter fun y : ι → Bool => wgt y = s ∧ ∀ i, i ∉ ({u}ᶜ : Finset ι) → y i = x i) =
          (univ.filter fun y : ι → Bool => wgt y = s).filter fun y => y u = x u := by ext y; simp
      have a2 : (univ.filter fun y : ι → Bool => wgt y = s ∧ ∀ i, i ∉ ({v}ᶜ : Finset ι) → y i = x i) =
          (univ.filter fun y : ι → Bool => wgt y = s).filter fun y => y v = x v := by ext y; simp
      have a3 : (univ.filter fun y : ι → Bool => wgt y = s ∧ ∀ i, i ∉ ({u, v}ᶜ : Finset ι) → y i = x i) =
          (univ.filter fun y : ι → Bool => wgt y = s).filter fun y => y u = x u ∧ y v = x v := by
        ext y; simp
        intro _
        refine ⟨fun h => ⟨h u (fun h => absurd rfl h), h v (fun _ => rfl)⟩, fun h i hi => ?_⟩
        by_cases hiu : i = u
        · rw [hiu]; exact h.1
        · rw [hi hiu]; exact h.2
      have a4 : (univ.filter fun y : ι → Bool => wgt y = s ∧ ∀ i, i ∉ (univ : Finset ι) → y i = x i) =
          (univ.filter fun y : ι → Bool => wgt y = s) := by ext y; simp
      rw [a1, a2, a3, a4, div_div, mul_comm (#C : ℝ)]
    rw [Finset.sum_congr rfl fun x hx => by rw [ew x hx, en x hx], ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_congr rfl ew, sum_const, nsmul_eq_mul, mul_comm (#C : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by have : 0 < 1 - p := by linarith
                                            positivity)
    rw [div_le_iff₀ hCpos]
    calc _ ≤ (#C : ℝ) ^ 2 := key
      _ = _ := by ring

lemma mean_convex {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (j : ℕ) : 2 * mean (j + 1) p ≤ mean (j + 2) p + mean j p :=
  convex_aux h0 h1 j (0 : Fin (j + 2)) 1 (by simp) (by simp)

lemma mean_one (p : ℝ) : mean 1 p = 0 := by simp [mean, Finset.sum_range_succ]
lemma mean_zero (p : ℝ) : mean 0 p = 0 := by simp [mean]
lemma mean_two (p : ℝ) : mean 2 p = 2 * (p * (1 - p)) * Real.log 2 := by
  unfold mean
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, show Nat.choose 2 0 = 1 from rfl,
    show Nat.choose 2 1 = 2 from rfl, show Nat.choose 2 2 = 1 from rfl]
  push_cast; rw [Real.log_one]; ring
lemma mean_three (p : ℝ) : mean 3 p = 3 * (p * (1 - p)) * Real.log 3 := by
  unfold mean
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, show Nat.choose 3 0 = 1 from rfl,
    show Nat.choose 3 1 = 3 from rfl, show Nat.choose 3 2 = 3 from rfl, show Nat.choose 3 3 = 1 from rfl]
  push_cast; rw [Real.log_one]; ring

lemma incr_mono {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {i j : ℕ} (hij : i ≤ j) :
    mean (i + 1) p - mean i p ≤ mean (j + 1) p - mean j p := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => have := mean_convex h0 h1 j; linarith

lemma mean_mono {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {i j : ℕ} (hij : i ≤ j) : mean i p ≤ mean j p := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := incr_mono h0 h1 (Nat.zero_le j)
    rw [zero_add, mean_one, mean_zero] at this; linarith

/-- Splitting costs entropy. -/
lemma split_cost {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {j b : ℕ} (hj : 2 ≤ j) :
    mean j p + mean (b + 2) p + (mean 3 p - 2 * mean 2 p) ≤ mean (j + b + 1) p := by
  induction b with
  | zero =>
    have := incr_mono h0 h1 hj
    simp only [Nat.reduceAdd, zero_add, add_zero] at this ⊢
    linarith
  | succ b ih =>
    have := incr_mono h0 h1 (show b + 2 ≤ j + b + 1 by omega)
    have e : j + (b + 1) + 1 = j + b + 1 + 1 := by ring
    rw [e]; linarith

lemma cost_eq (p : ℝ) : mean 3 p - 2 * mean 2 p = p * (1 - p) * Real.log (27 / 16) := by
  have : Real.log (27 / 16) = 3 * Real.log 3 - 4 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
      Real.log_pow, Real.log_pow]; push_cast; ring
  rw [this, mean_two, mean_three]; ring

lemma cost_lower {η p : ℝ} (hη : 0 < η) (h0 : η ≤ p) (h1 : p ≤ 1 - η) {a : ℕ} (ha : 2 ≤ a) :
    η ^ (a + 1) * Real.log 2 ≤ mean 3 p - 2 * mean 2 p := by
  rw [cost_eq]
  have hhalf : η ≤ 1 / 2 := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : η ^ (a + 1) ≤ η ^ 3 := pow_le_pow_of_le_one hη.le (by linarith) (by omega)
  have e2 : η * (1 - η) ≤ p * (1 - p) := by nlinarith
  have e3 : Real.log 2 ≤ 2 * Real.log (27 / 16) := by
    rw [show 2 * Real.log (27 / 16) = Real.log ((27 / 16) ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h27 : 0 < Real.log (27 / 16) := Real.log_pos (by norm_num)
  have e4 : η ^ 3 * 2 ≤ η * (1 - η) := by nlinarith [mul_pos hη hη]
  calc η ^ (a + 1) * Real.log 2 ≤ η ^ 3 * Real.log 2 := mul_le_mul_of_nonneg_right e1 h2.le
    _ ≤ η ^ 3 * (2 * Real.log (27 / 16)) := mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = (η ^ 3 * 2) * Real.log (27 / 16) := by ring
    _ ≤ (p * (1 - p)) * Real.log (27 / 16) := mul_le_mul_of_nonneg_right (e4.trans e2) h27.le

end BallsEnt
