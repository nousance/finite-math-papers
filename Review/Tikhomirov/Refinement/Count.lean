module

public import Review.Tikhomirov.Prob
public import Review.Tikhomirov.Statements4
public import Review.Tikhomirov.L2Update.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Proposition 4.10: counting in unions of integer intervals

`cnt S E = ∑ y ∈ S, 1_{E y}` is the number of points of the finite set `S` with
the property `E`, as a real number. It is used instead of
`(S.filter E).card` so that no decidability instance appears in statements;
`cnt_eq_card` is the bridge.

Main statements.

* `cnt_intervalUnion_le` (**the mixture step**, register item G7): a proportion
  bound `cnt I E ≤ c |I|` valid on every integer interval `I` of cardinality
  at least `N` holds on every disjoint union of such intervals
  (`Statements.IsIntervalUnion N S`).
* `cnt_Icc_le`: if every window of `N` consecutive integers contains at most
  `ν N` points with `E`, an interval `I` of cardinality at least `N` contains at
  most `2 ν |I|` of them (cover `I` by `k` windows with `k N ≤ 2 |I|`).
* `cnt_window_add`, `cnt_window_sub`: the window hypothesis is invariant under
  `y ↦ s + y` and `y ↦ s - y`.
* `sum_unif_ind`: under the uniform law on `↥S`, the probability of `E` is
  `cnt S E / |S|`.
* `finIco K a b`: the indices `a ≤ j < b` in `Fin K`.
-/

namespace Tikhomirov.Refinement

open Finset

noncomputable section

/-- The number of points of `S` with the property `E`, as a real number. -/
def cnt {α : Type*} (S : Finset α) (E : α → Prop) : ℝ := ∑ y ∈ S, ind (E y)

section Cnt

variable {α : Type*}

theorem cnt_nonneg (S : Finset α) (E : α → Prop) : 0 ≤ cnt S E :=
  sum_nonneg fun _ _ => ind_nonneg _

theorem cnt_mono {S : Finset α} {E F : α → Prop} (h : ∀ y ∈ S, E y → F y) :
    cnt S E ≤ cnt S F :=
  sum_le_sum fun y hy => ind_mono (h y hy)

theorem cnt_congr {S : Finset α} {E F : α → Prop} (h : ∀ y ∈ S, (E y ↔ F y)) :
    cnt S E = cnt S F :=
  sum_congr rfl fun y hy => ind_congr (h y hy)

theorem cnt_subset {S T : Finset α} (h : S ⊆ T) (E : α → Prop) : cnt S E ≤ cnt T E :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => ind_nonneg _

theorem cnt_eq_zero {S : Finset α} {E : α → Prop} (h : ∀ y ∈ S, ¬E y) : cnt S E = 0 :=
  sum_eq_zero fun y hy => ind_of_not (h y hy)

theorem cnt_add_cnt_not (S : Finset α) (E : α → Prop) :
    cnt S E + cnt S (fun y => ¬E y) = S.card := by
  unfold cnt
  rw [← sum_add_distrib]
  calc ∑ y ∈ S, (ind (E y) + ind (¬E y)) = ∑ _y ∈ S, (1 : ℝ) :=
        sum_congr rfl fun y _ => by rw [ind_not]; ring
    _ = S.card := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- `cnt` is the cardinality of the filtered set. -/
theorem cnt_eq_card (S : Finset α) (E : α → Prop) [DecidablePred E] :
    cnt S E = ((S.filter E).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : E y
  · rw [ind_of h, ite_eq_left h, Nat.cast_one]
  · rw [ind_of_not h, ite_eq_right h, Nat.cast_zero]

/-- `cnt` is a natural number. -/
theorem cnt_nat (S : Finset α) (E : α → Prop) : ∃ c : ℕ, cnt S E = c := by
  classical
  exact ⟨_, cnt_eq_card S E⟩

end Cnt

/-! ## Uniform laws -/

/-- Under the uniform law on `↥S`, the probability of `E` is `cnt S E / |S|`. -/
theorem sum_unif_ind (S : Finset ℤ) (E : ℤ → Prop) :
    ∑ a : ↥S, unif ↥S a * ind (E (a : ℤ)) = cnt S E / S.card := by
  have h1 : ∑ a : ↥S, unif ↥S a * ind (E (a : ℤ)) =
      1 / (S.card : ℝ) * ∑ a : ↥S, ind (E (a : ℤ)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [unif, Fintype.card_coe]
  have h2 : ∑ a : ↥S, ind (E (a : ℤ)) = cnt S E :=
    Finset.sum_coe_sort S fun y => ind (E y)
  rw [h1, h2]
  ring

/-! ## Unions of intervals -/

theorem intervalUnion_nonempty {N : ℕ} {S : Finset ℤ} (h : Statements.IsIntervalUnion N S)
    (hN : 1 ≤ N) : S.Nonempty := by
  obtain ⟨k, a, b, hk, rfl, -, hcard⟩ := h
  have hc := hcard ⟨0, hk⟩
  have hne : (Finset.Icc (a ⟨0, hk⟩) (b ⟨0, hk⟩)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := hne
  exact ⟨y, Finset.mem_biUnion.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, hy⟩⟩

/-- **The mixture step** (register item G7): a proportion bound on every
integer interval of cardinality at least `N` gives the same bound on a
disjoint union of such intervals. -/
theorem cnt_intervalUnion_le {N : ℕ} {S : Finset ℤ} (h : Statements.IsIntervalUnion N S)
    (E : ℤ → Prop) {c : ℝ}
    (hI : ∀ a b : ℤ, N ≤ (Finset.Icc a b).card →
      cnt (Finset.Icc a b) E ≤ c * (Finset.Icc a b).card) :
    cnt S E ≤ c * S.card := by
  obtain ⟨k, a, b, -, rfl, hdis, hcard⟩ := h
  have hpd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      fun j => Finset.Icc (a j) (b j) := fun i _ j _ hij => hdis i j hij
  unfold cnt
  rw [Finset.sum_biUnion hpd, Finset.card_biUnion hpd, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hI _ _ (hcard j)

theorem Icc_eq_Ico_card (a b : ℤ) :
    Finset.Icc a b = Finset.Ico a (a + ((Finset.Icc a b).card : ℕ)) := by
  rw [Int.card_Icc]
  ext t
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

theorem card_Ico_nat (a : ℤ) (n : ℕ) : (Finset.Ico a (a + (n : ℤ))).card = n := by
  rw [Int.card_Ico]
  omega

/-- If every window of `N` consecutive integers contains at most `ν N` points
with the property `E`, then an integer interval `I` of cardinality at least `N`
contains at most `2 ν |I|` of them. -/
theorem cnt_Icc_le {N : ℕ} (hN : 1 ≤ N) {E : ℤ → Prop} {ν : ℝ} (hν : 0 ≤ ν)
    (hB : ∀ c : ℤ, cnt (Finset.Ico c (c + N)) E ≤ ν * N) (a b : ℤ)
    (h : N ≤ (Finset.Icc a b).card) :
    cnt (Finset.Icc a b) E ≤ 2 * ν * (Finset.Icc a b).card := by
  classical
  have hIcc := Icc_eq_Ico_card a b
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = (Finset.Icc a b).card := ⟨_, rfl⟩
  rw [← hn'] at h hIcc ⊢
  obtain ⟨k, hk1, hk2⟩ := L2Update.exists_block_count hN h
  have hB' : ∀ c : ℤ, ((Finset.filter E (Finset.Ico c (c + N))).card : ℝ) ≤ ν * N :=
    fun c => by
      rw [← cnt_eq_card]
      exact hB c
  have h1 := L2Update.card_filter_Ico_mul_le hB' a k
  rw [← cnt_eq_card] at h1
  have hk1' : (n' : ℤ) ≤ ((k * N : ℕ) : ℤ) := by exact_mod_cast hk1
  have hsub : Finset.Ico a (a + (n' : ℤ)) ⊆ Finset.Ico a (a + ((k * N : ℕ) : ℤ)) :=
    Finset.Ico_subset_Ico_right (by linarith)
  have hk2' : ((k * N : ℕ) : ℝ) ≤ ((2 * n' : ℕ) : ℝ) := by exact_mod_cast hk2
  calc cnt (Finset.Icc a b) E = cnt (Finset.Ico a (a + (n' : ℤ))) E := by rw [hIcc]
    _ ≤ cnt (Finset.Ico a (a + ((k * N : ℕ) : ℤ))) E := cnt_subset hsub E
    _ ≤ k * (ν * N) := h1
    _ = ν * ((k * N : ℕ) : ℝ) := by
        push_cast
        ring
    _ ≤ ν * ((2 * n' : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hk2' hν
    _ = 2 * ν * n' := by
        push_cast
        ring

/-- The window hypothesis is invariant under the translation `y ↦ s + y`. -/
theorem cnt_window_add {N : ℕ} {Q : ℤ → Prop} {β : ℝ}
    (hB : ∀ c : ℤ, cnt (Finset.Ico c (c + N)) Q ≤ β) (s c : ℤ) :
    cnt (Finset.Ico c (c + N)) (fun y => Q (s + y)) ≤ β := by
  have h1 : cnt (Finset.Ico c (c + N)) (fun y => Q (s + y)) =
      ∑ y ∈ Finset.Ico c (c + N), ind (Q (y + s)) :=
    sum_congr rfl fun y _ => by rw [add_comm]
  have h2 : ∑ y ∈ Finset.Ico c (c + N), ind (Q (y + s)) =
      ∑ u ∈ Finset.Ico (c + s) (c + N + s), ind (Q u) :=
    Finset.sum_Ico_add' (fun u => ind (Q u)) c (c + N) s
  have h3 : c + (N : ℤ) + s = c + s + N := by ring
  rw [h1, h2, h3]
  exact hB (c + s)

/-- The window hypothesis is invariant under the reflection `y ↦ s - y`. -/
theorem cnt_window_sub {N : ℕ} {Q : ℤ → Prop} {β : ℝ}
    (hB : ∀ c : ℤ, cnt (Finset.Ico c (c + N)) Q ≤ β) (s c : ℤ) :
    cnt (Finset.Ico c (c + N)) (fun y => Q (s - y)) ≤ β := by
  classical
  have h := hB (s - c - N + 1)
  rw [cnt_eq_card] at h ⊢
  refine le_trans ?_ h
  have hcard : (Finset.filter (fun y => Q (s - y)) (Finset.Ico c (c + N))).card ≤
      (Finset.filter Q (Finset.Ico (s - c - N + 1) (s - c - N + 1 + N))).card := by
    refine Finset.card_le_card_of_injOn (fun y => s - y) ?_ ?_
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hy ⊢
      exact ⟨⟨by omega, by omega⟩, hy.2⟩
    · intro y _ y' _ hyy
      have hyy' : s - y = s - y' := hyy
      omega
  exact_mod_cast hcard

/-! ## Initial segments and blocks of `Fin K` -/

/-- The indices `a ≤ j < b` of `Fin K`. -/
def finIco (K a b : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun j => a ≤ (j : ℕ) ∧ (j : ℕ) < b

theorem mem_finIco {K a b : ℕ} {j : Fin K} : j ∈ finIco K a b ↔ a ≤ (j : ℕ) ∧ (j : ℕ) < b := by
  simp [finIco]

theorem finIco_map {K a b : ℕ} (hb : b ≤ K) :
    (finIco K a b).map Fin.valEmbedding = Finset.Ico a b := by
  ext k
  simp only [Finset.mem_map, mem_finIco, Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hk
    exact ⟨⟨k, by omega⟩, hk, rfl⟩

theorem card_finIco {K a b : ℕ} (hb : b ≤ K) : (finIco K a b).card = b - a := by
  rw [← Finset.card_map Fin.valEmbedding, finIco_map hb, Nat.card_Ico]

theorem cnt_finIco {K a b : ℕ} (hb : b ≤ K) (P : ℕ → Prop) :
    cnt (finIco K a b) (fun i => P i) = cnt (Finset.Ico a b) P := by
  calc cnt (finIco K a b) (fun i => P i)
      = ∑ k ∈ (finIco K a b).map Fin.valEmbedding, ind (P k) :=
        (Finset.sum_map (finIco K a b) Fin.valEmbedding fun k => ind (P k)).symm
    _ = cnt (Finset.Ico a b) P := by rw [finIco_map hb]; rfl

end

end Tikhomirov.Refinement
