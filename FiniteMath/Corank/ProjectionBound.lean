module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite projection inequality for words

Expose one letter at a time in a uniformly chosen word from F. Inverting
the conditional probability of the next letter costs at most one in
expectation when that letter is prescribed. Multiplying these factors
along a projection and summing over projected words gives the logarithmic
bound. The n cyclic windows count each coordinate exactly m times.
-/

noncomputable section
namespace WordProjection
open Finset

variable {A : Type*} {n m : ℕ}

private def prefixKey (r : ℕ) (x : Fin n → A) : Fin n → Option A :=
  fun j => if j.val < r then some (x j) else none

private lemma same_key {r : ℕ} {x y : Fin n → A} :
    prefixKey r x = prefixKey r y ↔ ∀ j : Fin n, j.val < r → x j = y j := by
  constructor
  · intro h j hj
    simpa only [prefixKey, ite_eq_left hj, Option.some.injEq] using congrFun h j
  · intro h
    funext j
    by_cases hj : j.val < r
    · simp only [prefixKey, ite_eq_left hj, h j hj]
    · simp only [prefixKey, ite_eq_right hj]

private lemma shorter {r s : ℕ} {x y : Fin n → A} (hs : s ≤ r)
    (h : prefixKey r x = prefixKey r y) : prefixKey s x = prefixKey s y :=
  same_key.mpr fun j hj => same_key.mp h j (hj.trans_le hs)

variable [DecidableEq A] (F : Finset (Fin n → A))

private def cell (r : ℕ) (x : Fin n → A) := F.filter fun y => prefixKey r y = prefixKey r x

private lemma cell_pos {x : Fin n → A} (hx : x ∈ F) (r : ℕ) :
    (0 : ℝ) < #(cell F r x) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)

private def ratio (i : Fin n) (x : Fin n → A) : ℝ :=
  (#(cell F i.val x) : ℝ) / #(cell F (i.val + 1) x)

private lemma ratio_pos {x : Fin n → A} (hx : x ∈ F) (i : Fin n) : 0 < ratio F i x :=
  div_pos (cell_pos F hx _) (cell_pos F hx _)

private def cost (i : Fin n) (a x : Fin n → A) : ℝ :=
  if x i = a i then ratio F i x else 0

private lemma cost_nonneg (i : Fin n) (a x : Fin n → A) : 0 ≤ cost F i a x := by
  unfold cost ratio
  split <;> positivity

private lemma cost_prefix {i j : Fin n} (hj : j < i) (a : Fin n → A)
    {x y : Fin n → A} (he : prefixKey i.val x = prefixKey i.val y) :
    cost F j a x = cost F j a y := by
  have h := Fin.lt_def.mp hj
  unfold cost ratio cell
  rw [same_key.mp he j h, shorter h.le he, shorter (Nat.succ_le_of_lt h) he]

private lemma next_cell (i : Fin n) (a y : Fin n → A)
    {x : Fin n → A} (hx : x ∈ (cell F i.val y).filter (fun z => z i = a i)) :
    cell F (i.val + 1) x = (cell F i.val y).filter (fun z => z i = a i) := by
  obtain ⟨hx₀, hxi⟩ := mem_filter.mp hx
  have hxkey := (mem_filter.mp hx₀).2
  ext z
  simp only [cell, mem_filter]
  constructor
  · rintro ⟨hz, he⟩
    exact ⟨⟨hz, (shorter (Nat.le_succ _) he).trans hxkey⟩,
      (same_key.mp he i (Nat.lt_succ_self _)).trans hxi⟩
  · rintro ⟨⟨hz, he⟩, hzi⟩
    refine ⟨hz, same_key.mpr fun j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h | h
    · exact Fin.ext h ▸ hzi.trans hxi.symm
    exact same_key.mp (he.trans hxkey.symm) j h

/-- On a prefix class the prescribed next letter has total cost at
most the size of the class, even when that letter never occurs. -/
private lemma cell_cost (i : Fin n) (a y : Fin n → A) :
    (∑ x ∈ cell F i.val y, cost F i a x) ≤ (#(cell F i.val y) : ℝ) := by
  let S := (cell F i.val y).filter (fun z => z i = a i)
  unfold cost
  rw [← sum_filter]
  change (∑ x ∈ S, ratio F i x) ≤ _
  have he (x) (hx : x ∈ S) : ratio F i x = (#(cell F i.val y) : ℝ) / #S := by
    have hp : prefixKey i.val x = prefixKey i.val y :=
      (mem_filter.mp (mem_filter.mp hx).1).2
    rw [ratio, next_cell F i a y hx]
    unfold cell
    rw [hp]
    rfl
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h.card_ne_zero)]

private lemma step (i : Fin n) (a : Fin n → A) (g : (Fin n → A) → ℝ)
    (hg : ∀ x, 0 ≤ g x)
    (hpre : ∀ x y, prefixKey i.val x = prefixKey i.val y → g x = g y) :
    (∑ x ∈ F, cost F i a x * g x) ≤ ∑ x ∈ F, g x := by
  have hm : ∀ x ∈ F, prefixKey i.val x ∈ F.image (prefixKey i.val) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm g]
  refine sum_le_sum fun key hk => ?_
  obtain ⟨y, _, rfl⟩ := mem_image.mp hk
  have he (x) (hx : x ∈ cell F i.val y) : g x = g y :=
    hpre x y (mem_filter.mp hx).2
  change (∑ x ∈ cell F i.val y, cost F i a x * g x) ≤ ∑ x ∈ cell F i.val y, g x
  rw [sum_congr rfl (fun x hx => congrArg (cost F i a x * ·) (he x hx)),
    ← sum_mul, sum_congr rfl he, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cell_cost F i a y) (hg _)

private lemma fixed_word (S : Finset (Fin n)) (a : Fin n → A) :
    (∑ x ∈ F, ∏ i ∈ S, cost F i a x) ≤ (#F : ℝ) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S h ih =>
    have hi : i ∉ S := fun h' => lt_irrefl _ (h i h')
    simp only [prod_insert hi]
    refine (step F i a (fun x => ∏ j ∈ S, cost F j a x)
      (fun x => prod_nonneg (fun j _ => cost_nonneg F j a x)) ?_).trans ih
    intro x y he
    exact prod_congr rfl fun j hj => cost_prefix F (h j hj) a he

private lemma projection_cost (e : Fin m ↪ Fin n) :
    (∑ x ∈ F, ∏ j, ratio F (e j) x) ≤
      (#(F.image (fun x => x ∘ e)) : ℝ) * #F := by
  have hm : ∀ x ∈ F, (fun y : Fin n → A => y ∘ e) x ∈ F.image (fun y => y ∘ e) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro b hb
  obtain ⟨a, _, rfl⟩ := mem_image.mp hb
  refine le_trans ?_ (fixed_word F (univ.map e) a)
  calc
    _ = ∑ x ∈ F with x ∘ e = a ∘ e, ∏ i ∈ univ.map e, cost F i a x := by
      refine sum_congr rfl fun x hx => ?_
      rw [prod_map]
      apply prod_congr rfl
      intro j _
      have eq : x (e j) = a (e j) := congrFun (mem_filter.mp hx).2 j
      rw [cost, ite_eq_left eq]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => prod_nonneg fun i _ => cost_nonneg F i a x)

private lemma full_log {x : Fin n → A} (hx : x ∈ F) :
    (∑ i : Fin n, Real.log (ratio F i x)) = Real.log #F := by
  let h (r : ℕ) := Real.log (#(cell F r x) : ℝ)
  have start : cell F 0 x = F := by
    ext y
    simp [cell, same_key]
  have finish : cell F n x = {x} := by
    ext y
    rw [cell, mem_filter, mem_singleton, same_key]
    exact ⟨fun h => funext fun j => h.2 j j.isLt, by rintro rfl; exact ⟨hx, fun _ _ => rfl⟩⟩
  calc
    _ = ∑ i : Fin n, (h i.val - h (i.val + 1)) := by
      refine sum_congr rfl fun i _ => ?_
      exact Real.log_div (cell_pos F hx _).ne' (cell_pos F hx _).ne'
    _ = h 0 - h n := (Fin.sum_univ_eq_sum_range (fun i => h i - h (i+1)) n).trans
      (sum_range_sub' h n)
    _ = _ := by simp [h, start, finish]

private lemma projection_log (e : Fin m ↪ Fin n) {B : ℕ} (hp : 0 < B)
    (hb : #(F.image (fun x => x ∘ e)) ≤ B) :
    (∑ x ∈ F, ∑ j, Real.log (ratio F (e j) x)) ≤ (#F : ℝ) * Real.log B := by
  let W (x : Fin n → A) := ∏ j, ratio F (e j) x
  have hp' : (0 : ℝ) < B := Nat.cast_pos.mpr hp
  have hsum : (∑ x ∈ F, W x) ≤ (B : ℝ) * #F :=
    (projection_cost F e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity))
  have hbound : (∑ x ∈ F, W x) * (B : ℝ)⁻¹ ≤ #F := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp', mul_comm _ (B : ℝ)]
    exact hsum
  have single (x) (hx : x ∈ F) :
      (∑ j, Real.log (ratio F (e j) x)) - Real.log B ≤ W x * (B : ℝ)⁻¹ - 1 := by
    have hpos (j : Fin m) (_ : j ∈ univ) := ratio_pos F hx (e j)
    have h := Real.log_le_sub_one_of_pos (div_pos (prod_pos hpos) hp')
    rw [Real.log_div (prod_pos hpos).ne' hp'.ne', Real.log_prod (fun j hj => (hpos j hj).ne'),
      div_eq_mul_inv] at h
    exact h
  have h := sum_le_sum single
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one] at h
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr hbound))

/-- Discrete projection bound. If every m-letter projection of F has at
most B possible values, then |F|^m ≤ B^n. Only cyclic windows are needed. -/
theorem card_pow_le {B : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (h : ∀ e : Fin m ↪ Fin n, #(F.image (fun x => x ∘ e)) ≤ B) :
    #F ^ m ≤ B ^ n := by
  rcases F.eq_empty_or_nonempty with hf | hf
  · rw [hf, card_empty, zero_pow hm.ne']
    exact Nat.zero_le _
  have hp : 0 < B :=
    (card_pos.mpr (hf.image (fun x => x ∘ Fin.castLEEmb hmn))).trans_le (h _)
  have hp' : (0 : ℝ) < B := Nat.cast_pos.mpr hp
  have hf' : (0 : ℝ) < #F := Nat.cast_pos.mpr hf.card_pos
  let : NeZero n := ⟨(hm.trans_le hmn).ne'⟩
  let e (i : Fin n) := (Fin.castLEEmb hmn).trans (Equiv.addRight i).toEmbedding
  have sum_one (x) (hx : x ∈ F) (j : Fin m) :
      (∑ i, Real.log (ratio F (e i j) x)) = Real.log #F := by
    refine Eq.trans ?_ (full_log F hx)
    exact Fintype.sum_equiv (Equiv.addLeft (Fin.castLEEmb hmn j)) _ _ fun i => rfl
  have total : (#F : ℝ) * ((m : ℝ) * Real.log #F) ≤
      (#F : ℝ) * ((n : ℝ) * Real.log B) := by
    calc
      _ = ∑ x ∈ F, ∑ i : Fin n, ∑ j, Real.log (ratio F (e i j) x) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun x hx => ?_
        rw [sum_comm]
        simp only [sum_one x hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ _ : Fin n, (#F : ℝ) * Real.log B := by
        rw [sum_comm]
        exact sum_le_sum fun i _ => projection_log F _ hp (h (e i))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm]
  have hlog := le_of_mul_le_mul_left total hf'
  rw [← Real.log_pow, ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity)] at hlog
  exact_mod_cast hlog

end WordProjection
