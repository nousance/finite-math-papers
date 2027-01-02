module

public import Review.SymmLawsEdgesProof.Families
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # Complete multipartite graphs with almost any number of edges -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset
open scoped Classical

variable {b h : ℕ}

/-- A slowly varying sequence comes near every value up to its last one. -/
theorem approach (g : ℕ → ℕ) (A B K : ℕ) (h0 : g 0 ≤ A) (hBA : B ≤ A) (hstep : ∀ k < K, g (k+1) ≤ g k + B)
    (Z : ℝ) (hZ : 0 ≤ Z) : ∃ k ≤ K, |(g k : ℝ) - Z| ≤ A + max 0 (Z - g K) := by
  have m0 := le_max_left 0 (Z - (g K : ℝ))
  have m1 := le_max_right 0 (Z - (g K : ℝ))
  have h0' : (g 0 : ℝ) ≤ A := by exact_mod_cast h0
  by_cases h1 : Z ≤ g 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [abs_of_nonneg (by linarith)]; linarith
  by_cases h2 : (g K : ℝ) ≤ Z
  · refine ⟨K, le_rfl, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have : (0:ℝ) ≤ A := Nat.cast_nonneg _
    linarith
  push Not at h1 h2
  have ex : ∃ k, Z ≤ g k := ⟨K, h2.le⟩
  have hk := Nat.find_spec ex
  have hkK : Nat.find ex ≤ K := Nat.find_min' ex h2.le
  have kp : 0 < Nat.find ex := Nat.pos_of_ne_zero fun h => by rw [h] at hk; linarith
  obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j+1 := ⟨Nat.find ex - 1, by omega⟩
  have hl : ¬ Z ≤ g j := Nat.find_min ex (by omega)
  push Not at hl
  refine ⟨Nat.find ex, hkK, ?_⟩
  rw [hj] at hk ⊢
  have h3 : (g (j+1) : ℝ) ≤ g j + B := by exact_mod_cast hstep j (by omega)
  have h4 : (B:ℝ) ≤ A := by exact_mod_cast hBA
  rw [abs_of_nonneg (by linarith)]; linarith

/-- Balanced below `k`, one large part from `k` on. -/
def hyb (hh : 0 < h) (k : ℕ) (i : Fin b) : Fin h :=
  if i.1 < k then ⟨i.1 % h, Nat.mod_lt _ hh⟩ else if hi : i.1 < h then ⟨i.1, hi⟩ else ⟨0, hh⟩

theorem hyb_small (hh : 0 < h) (k : ℕ) (i : Fin b) (hi : i.1 < h) : hyb hh k i = ⟨i.1, hi⟩ := by
  unfold hyb
  split
  · exact Fin.ext (Nat.mod_eq_of_lt hi)
  · simp [hi]

theorem hyb_surjective (hh : 0 < h) (hb : h ≤ b) (k : ℕ) : Function.Surjective (hyb (b := b) hh k) :=
  fun q => ⟨⟨q.1, by omega⟩, hyb_small hh k _ q.2⟩

theorem partite_step (hh : 0 < h) (k : ℕ) :
    partite (hyb (b := b) hh (k+1)) ≤ partite (hyb (b := b) hh k) + b := by
  have same : ∀ i : Fin b, i.1 ≠ k → hyb hh (k+1) i = hyb hh k i := by
    intro i hi
    unfold hyb
    by_cases h1 : i.1 < k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
  set E : Finset (Fin b × Fin b) := univ.filter fun p => p.1 < p.2 ∧ (p.1.1 = k ∨ p.2.1 = k) with hE
  have cE : E.card ≤ b := by
    have := card_le_card_of_injOn (s := E) (t := (univ : Finset (Fin b))) (fun p => if p.1.1 = k then p.2 else p.1)
      (fun _ _ => mem_univ _) ?_
    · simpa using this
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' he
    simp only [hE, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
    simp only at he
    have l1 : i.1 < j.1 := hp.1
    have l2 : i'.1 < j'.1 := hp'.1
    split at he <;> split at he <;> (have he' := congrArg Fin.val he; simp only [Prod.mk.injEq, Fin.ext_iff]; omega)
  unfold partite
  refine le_trans (card_le_card (t := (univ.filter fun p : Fin b × Fin b => p.1 < p.2 ∧ hyb hh k p.1 ≠ hyb hh k p.2) ∪ E) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left cE _))
  intro p hp
  simp only [mem_filter, mem_univ, true_and] at hp
  rw [mem_union]
  by_cases h1 : p.1.1 = k ∨ p.2.1 = k
  · right; simp only [hE, mem_filter, mem_univ, true_and]; exact ⟨hp.1, h1⟩
  · left
    push Not at h1
    simp only [mem_filter, mem_univ, true_and]
    rw [← same _ h1.1, ← same _ h1.2]; exact hp

theorem partite_zero (hh : 0 < h) : partite (hyb (b := b) hh 0) ≤ h*b := by
  have : partite (hyb (b := b) hh 0) ≤ ((univ.filter fun i : Fin b => i.1 < h) ×ˢ (univ : Finset (Fin b))).card := by
    refine card_le_card fun p hp => ?_
    simp only [mem_filter, mem_univ, true_and] at hp
    rw [mem_product]
    refine ⟨?_, mem_univ _⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_contra hc
    push Not at hc
    refine hp.2 ?_
    have h2 : h ≤ p.2.1 := hc.trans (le_of_lt hp.1)
    unfold hyb
    simp [not_lt.2 hc, not_lt.2 h2]
  refine this.trans ?_
  rw [card_product, card_univ, Fintype.card_fin]
  refine Nat.mul_le_mul_right _ ?_
  have := card_le_card_of_injOn (s := univ.filter fun i : Fin b => i.1 < h) (t := range h) Fin.val
    (fun i hi => by simpa using hi) Fin.val_injective.injOn
  simpa using this

/-- Pairs inside the balanced parts. -/
theorem inside_le (hh : 0 < h) :
    ((univ.filter fun p : Fin b × Fin b => p.1 < p.2 ∧ p.1.1 % h = p.2.1 % h).card : ℝ) ≤ (b:ℝ)^2/(2*h) := by
  have hr : (0:ℝ) < h := by exact_mod_cast hh
  have h1 : (univ.filter fun p : Fin b × Fin b => p.1 < p.2 ∧ p.1.1 % h = p.2.1 % h).card ≤
      ∑ j : Fin b, j.1 / h := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
    refine sum_le_sum fun j _ => ?_
    have := card_le_card_of_injOn (s := (univ.filter fun p : Fin b × Fin b => p.1 < p.2 ∧ p.1.1 % h = p.2.1 % h).filter fun p => p.2 = j)
      (t := range (j.1/h)) (fun p => (j.1 - p.1.1)/h - 1) ?_ ?_
    · simpa using this
    · rintro ⟨i, j'⟩ hp
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨hlt, hmod⟩, rfl⟩ := hp
      have hlt' : i.1 < j'.1 := hlt
      simp only [coe_range, Set.mem_Iio]
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hlt'.le).1 hmod
      have q1 : 1 ≤ q := Nat.pos_of_ne_zero fun h => by rw [h] at hq; omega
      rw [hq, Nat.mul_div_cancel_left _ hh]
      have : q ≤ j'.1/h := by rw [Nat.le_div_iff_mul_le hh, mul_comm, ← hq]; omega
      omega
    · rintro ⟨i, j'⟩ hp ⟨i', j''⟩ hp' he
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
      obtain ⟨⟨hlt, hmod⟩, rfl⟩ := hp
      obtain ⟨⟨hlt', hmod'⟩, rfl⟩ := hp'
      have l1 : i.1 < j''.1 := hlt
      have l2 : i'.1 < j''.1 := hlt'
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' l1.le).1 hmod
      obtain ⟨q', hq'⟩ := (Nat.modEq_iff_dvd' l2.le).1 hmod'
      simp only at he
      rw [hq, hq', Nat.mul_div_cancel_left _ hh, Nat.mul_div_cancel_left _ hh] at he
      have q1 : 1 ≤ q := Nat.pos_of_ne_zero fun h => by rw [h] at hq; omega
      have q1' : 1 ≤ q' := Nat.pos_of_ne_zero fun h => by rw [h] at hq'; omega
      have : q = q' := by omega
      subst this
      simp only [Prod.mk.injEq, and_true, Fin.ext_iff]; omega
  have h2 : ∑ j : Fin b, ((j.1/h : ℕ) : ℝ) ≤ ∑ j : Fin b, (j.1:ℝ)/h := sum_le_sum fun j _ => by
    rw [le_div_iff₀ hr]; exact_mod_cast Nat.div_mul_le_self j.1 h
  have h3 : ∑ j : Fin b, (j.1:ℝ) ≤ (b:ℝ)^2/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (j:ℝ)) b]
    clear h1 h2
    induction b with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; push_cast; nlinarith
  calc _ ≤ ((∑ j : Fin b, j.1/h : ℕ):ℝ) := by exact_mod_cast h1
    _ ≤ ∑ j : Fin b, (j.1:ℝ)/h := by push_cast at h2 ⊢; exact h2
    _ = (∑ j : Fin b, (j.1:ℝ))/h := by rw [sum_div]
    _ ≤ ((b:ℝ)^2/2)/h := by gcongr
    _ = _ := by field_simp

theorem partite_full (hh : 0 < h) : ((b.choose 2 : ℕ):ℝ) - (b:ℝ)^2/(2*h) ≤ partite (hyb (b := b) hh b) := by
  have e : ∀ i : Fin b, hyb hh b i = ⟨i.1 % h, Nat.mod_lt _ hh⟩ := fun i => by unfold hyb; rw [ite_eq_left i.2]
  have h1 : b.choose 2 = partite (hyb (b := b) hh b) +
      (univ.filter fun p : Fin b × Fin b => p.1 < p.2 ∧ p.1.1 % h = p.2.1 % h).card := by
    rw [← card_pairs, Fintype.card_subtype, ← card_filter_add_card_filter_not (p := fun p : Fin b × Fin b => p.1.1 % h ≠ p.2.1 % h)]
    unfold partite
    rw [filter_filter, filter_filter]
    congr 2
    · refine filter_congr fun p _ => ?_
      rw [e, e]; simp [Fin.ext_iff]
    · refine filter_congr fun p _ => ?_
      simp
  have h2 := inside_le (b := b) hh
  rw [h1]; push_cast; linarith

/-- The first `j` of the `a` active vertices joined to everything. -/
theorem ones_prefix {a j : ℕ} (hj : j ≤ a) : ones (fun i : Fin a => decide (i.1 < j)) = j := by
  unfold ones
  rw [← card_filter]
  have : (univ.filter fun i : Fin a => decide (i.1 < j) = true) = univ.image (Fin.castLE hj) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_image]
    exact ⟨fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
  rw [this, card_image_of_injective _ (Fin.castLE_injective hj)]; simp

/-- With `a'` optional complete joins, edge numbers near every `Z ≥ 0` up to the natural limit. -/
theorem near_edges (hh : 0 < h) (hb : h ≤ b) (a' : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    ∃ c : Fin b → Fin h, Function.Surjective c ∧ ∃ j ≤ a',
      |((partite c + b*j : ℕ):ℝ) - Z| ≤ h*b + max 0 (Z - ((b.choose 2 : ℕ) + b*a' - (b:ℝ)^2/(2*h))) := by
  obtain ⟨k, hk, hZ'⟩ := approach (fun k => partite (hyb (b := b) hh (min k b)) + b*(k-b)) (h*b) b (b+a')
    (by simpa using partite_zero (b := b) hh) (Nat.le_mul_of_pos_left _ hh) (fun k hk => by
      rcases Nat.lt_or_ge k b with h1 | h1
      · rw [min_eq_left h1.le, min_eq_left (by omega : k+1 ≤ b), show k+1-b = 0 by omega, show k-b = 0 by omega]
        simpa using partite_step hh k
      · rw [min_eq_right h1, min_eq_right (by omega : b ≤ k+1), show k+1-b = k-b+1 by omega]
        rw [mul_add, mul_one, add_assoc]) Z hZ
  refine ⟨_, hyb_surjective hh hb (min k b), k-b, by omega, hZ'.trans ?_⟩
  have := partite_full (b := b) hh
  push_cast
  refine add_le_add_right (max_le_max le_rfl ?_) _
  rw [min_eq_right (by omega : b ≤ b+a'), Nat.add_sub_cancel_left]
  push_cast at this ⊢
  linarith

end FiniteMath.SymmLaws
