module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Recovering zeros of small rank from a random sample -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- At most `r` positions of any list are needed for the closure of the list. -/
def SmallRank (C : Set Y → Set Y) (r : ℕ) : Prop :=
  ∀ (n : ℕ) (t : Fin (n+1) → Y),
    (univ.filter fun i => t i ∉ C (Set.range (i.removeNth t))).card ≤ r

/-- By exchangeability, a fresh draw rarely falls outside the closure of `m` others. -/
theorem exchange (C : Set Y → Set Y) (r : ℕ) (hC : SmallRank C r) (N : Finset Y) (m : ℕ) :
    (m+1) * ((N ×ˢ Fintype.piFinset fun _ : Fin m => N).filter
      fun p => p.1 ∉ C (Set.range p.2)).card ≤ r * N.card^(m+1) := by
  have h : ∀ i : Fin (m+1), ((Fintype.piFinset fun _ : Fin (m+1) => N).filter
      fun t : Fin (m+1) → Y => t i ∉ C (Set.range (i.removeNth t))).card =
      ((N ×ˢ Fintype.piFinset fun _ : Fin m => N).filter fun p => p.1 ∉ C (Set.range p.2)).card := by
    intro i
    refine card_bij (fun t _ => (t i, i.removeNth t)) ?_ ?_ ?_
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      have h1 := Fintype.mem_piFinset.1 h1
      exact mem_filter.2 ⟨mem_product.2 ⟨h1 i, Fintype.mem_piFinset.2 fun j => h1 _⟩, h2⟩
    · intro t _ t' _ h
      have h1 : t i = t' i := congrArg Prod.fst h
      have h2 : i.removeNth t = i.removeNth t' := congrArg Prod.snd h
      rw [← Fin.insertNth_self_removeNth i t, ← Fin.insertNth_self_removeNth i t', h1, h2]
    · rintro ⟨z, y⟩ hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      obtain ⟨h3, h4⟩ := mem_product.1 h1
      have h4 := Fintype.mem_piFinset.1 h4
      refine ⟨i.insertNth z y, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, ?_⟩, ?_⟩
      · refine Fin.succAboveCases i ?_ (fun j => ?_) j
        · rw [Fin.insertNth_apply_same]; exact h3
        · rw [Fin.insertNth_apply_succAbove]; exact h4 j
      · rw [Fin.insertNth_apply_same, Fin.removeNth_insertNth]; exact h2
      · rw [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  calc (m+1) * _ = ∑ i : Fin (m+1), ((Fintype.piFinset fun _ : Fin (m+1) => N).filter
      fun t : Fin (m+1) → Y => t i ∉ C (Set.range (i.removeNth t))).card := by
        rw [sum_congr rfl fun i _ => h i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ = ∑ t ∈ Fintype.piFinset fun _ : Fin (m+1) => N,
        (univ.filter fun i => t i ∉ C (Set.range (i.removeNth t))).card := by
        simp only [card_filter]; rw [sum_comm]
    _ ≤ ∑ _t ∈ Fintype.piFinset fun _ : Fin (m+1) => N, r := sum_le_sum fun t _ => hC m t
    _ = _ := by rw [sum_const, Fintype.card_piFinset]; simp [mul_comm]

/-- At least half of the samples from `N` have closure missing at most `ε |N|` of `N`. -/
theorem half_good (C : Set Y → Set Y) (r : ℕ) (hC : SmallRank C r) (N : Finset Y) (m : ℕ)
    (ε : ℝ) (hε : 0 < ε) (hm : 2*r ≤ ε*(m+1)) :
    (N.card:ℝ)^m / 2 ≤ (((Fintype.piFinset fun _ : Fin m => N).filter fun y =>
      ((N.filter fun z => z ∉ C (Set.range y)).card : ℝ) ≤ ε * N.card).card : ℝ) := by
  set Q := Fintype.piFinset fun _ : Fin m => N with hQ
  have cQ : (Q.card : ℝ) = (N.card:ℝ)^m := by rw [hQ, Fintype.card_piFinset]; simp
  have ex := exchange C r hC N m
  have e1 : ((N ×ˢ Q).filter fun p => p.1 ∉ C (Set.range p.2)).card =
      ∑ y ∈ Q, (N.filter fun z => z ∉ C (Set.range y)).card := by
    rw [card_filter, sum_product_right]
    exact sum_congr rfl fun y _ => by rw [card_filter]
  rw [← hQ, e1] at ex
  have ex' : ((m:ℝ)+1) * ∑ y ∈ Q, ((N.filter fun z => z ∉ C (Set.range y)).card : ℝ) ≤
      r * (N.card:ℝ)^(m+1) := by exact_mod_cast ex
  set B := Q.filter fun y => ¬ ((N.filter fun z => z ∉ C (Set.range y)).card : ℝ) ≤ ε * N.card with hB
  have split : ((Q.filter fun y => ((N.filter fun z => z ∉ C (Set.range y)).card : ℝ) ≤
      ε * N.card).card : ℝ) + B.card = (N.card:ℝ)^m := by
    rw [← cQ]; exact_mod_cast card_filter_add_card_filter_not (s := Q) _
  rcases N.eq_empty_or_nonempty with rfl | hN
  · have : B = ∅ := by
      rw [hB]; refine filter_eq_empty_iff.2 fun y _ => ?_; simp
    have hB0 : (B.card : ℝ) = 0 := by rw [this]; simp
    have : (0:ℝ) ≤ ((∅ : Finset Y).card:ℝ)^m := by positivity
    linarith
  have hd : (0:ℝ) < N.card := by exact_mod_cast hN.card_pos
  have bad : (B.card:ℝ) * (ε * N.card) ≤ ∑ y ∈ Q, ((N.filter fun z => z ∉ C (Set.range y)).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun y hy => (not_le.1 (mem_filter.1 hy).2).le).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
  have key : (B.card:ℝ) * (ε*(m+1)) ≤ r * (N.card:ℝ)^m := by
    have h1 : ((m:ℝ)+1) * (B.card * (ε * N.card)) ≤ r * (N.card:ℝ)^(m+1) :=
      (mul_le_mul_of_nonneg_left bad (by positivity)).trans ex'
    refine le_of_mul_le_mul_right (a := (N.card:ℝ)) ?_ hd
    rw [pow_succ] at h1; linarith
  have h2 : (B.card:ℝ) ≤ (N.card:ℝ)^m / 2 := by
    have hpos : 0 < ε*(m+1) := by positivity
    have h3 : (r:ℝ) * (N.card:ℝ)^m ≤ (N.card:ℝ)^m / 2 * (ε*(m+1)) := by
      have := mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (N.card:ℝ)^m / 2)
      linarith
    exact le_of_mul_le_mul_right (key.trans h3) hpos
  linarith

/-- The sampling fact in abstract form. The marks lie in the zero sets `Z x`, which are closed. -/
theorem marked_sample (C : Set Y → Set Y) (r : ℕ) (hC : SmallRank C r)
    (Z : X → Set Y) (hZ : ∀ x S, S ⊆ Z x → C S ⊆ Z x)
    (E : Finset (X × Y)) (hE : ∀ p ∈ E, p.2 ∈ Z p.1) (a ε : ℝ) (hε : 0 < ε) (ha : 3*ε < a)
    (hX : 0 < Fintype.card X) (hY : 0 < Fintype.card Y)
    (hd : a * (Fintype.card X * Fintype.card Y) ≤ E.card) (m : ℕ) (hm : 2*r ≤ ε*(m+1)) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      ε * (a-ε)^m / 2 * Fintype.card X ≤ X'.card ∧ (a-2*ε) * Fintype.card Y ≤ Y'.card ∧
      (∀ x ∈ X', ∀ y ∈ Y', y ∈ Z x) ∧
      (a-2*ε) * (X'.card * Y'.card) ≤ ((E.filter fun p => p.1 ∈ X' ∧ p.2 ∈ Y').card : ℝ) := by
  set u : ℝ := (Fintype.card X : ℝ) with hu
  set v : ℝ := (Fintype.card Y : ℝ) with hv
  have u0 : 0 < u := by rw [hu]; exact_mod_cast hX
  have v0 : 0 < v := by rw [hv]; exact_mod_cast hY
  let N : X → Finset Y := fun x => univ.filter fun y => (x, y) ∈ E
  have eE : (E.card : ℝ) = ∑ x, ((N x).card : ℝ) := by
    have : E.card = ∑ x, (N x).card := by
      rw [card_eq_sum_card_fiberwise (s := E) (t := univ) (f := Prod.fst) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun x _ => card_bij (fun p _ => p.2) ?_ ?_ ?_
      · rintro ⟨x', y⟩ h
        obtain ⟨h1, h2⟩ := mem_filter.1 h
        obtain rfl : x' = x := h2
        exact mem_filter.2 ⟨mem_univ _, h1⟩
      · rintro p hp q hq h
        exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
      · intro y hy
        exact ⟨(x, y), mem_filter.2 ⟨(mem_filter.1 hy).2, rfl⟩, rfl⟩
    rw [this]; push_cast; rfl
  have Nv : ∀ x, ((N x).card : ℝ) ≤ v := fun x => by rw [hv]; exact_mod_cast card_le_univ _
  let R := (univ : Finset X).filter fun x => (a-ε)*v ≤ (N x).card
  have hR : ε * u ≤ R.card := by
    have h1 : (E.card : ℝ) ≤ R.card * v + u * ((a-ε)*v) := by
      rw [eE, ← sum_filter_add_sum_filter_not univ (fun x => (a-ε)*v ≤ (N x).card)]
      refine add_le_add ?_ ?_
      · rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x _ => Nv x
      · calc _ ≤ ∑ x ∈ univ.filter (fun x => ¬ (a-ε)*v ≤ (N x).card), (a-ε)*v :=
              sum_le_sum fun x hx => (not_le.1 (mem_filter.1 hx).2).le
          _ ≤ _ := by
              rw [sum_const, nsmul_eq_mul]
              have : 0 ≤ (a-ε)*v := mul_nonneg (by linarith) v0.le
              gcongr
              rw [hu]; exact_mod_cast card_le_univ _
    have h2 : (ε*u)*v ≤ R.card * v := by nlinarith
    exact le_of_mul_le_mul_right h2 v0
  let good : (Fin m → Y) → X → Prop := fun y x => (∀ i, y i ∈ N x) ∧
    (((N x).filter fun z => z ∉ C (Set.range y)).card : ℝ) ≤ ε * (N x).card
  have cnt : ∀ x ∈ R, ((a-ε)*v)^m/2 ≤ ((univ.filter fun y => good y x).card : ℝ) := by
    intro x hx
    have h1 := half_good C r hC (N x) m ε hε hm
    have h2 : ((a-ε)*v)^m ≤ ((N x).card:ℝ)^m :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) v0.le) (mem_filter.1 hx).2 m
    have h3 : ((Fintype.piFinset fun _ : Fin m => N x).filter fun y =>
        (((N x).filter fun z => z ∉ C (Set.range y)).card : ℝ) ≤ ε * (N x).card) =
        univ.filter fun y => good y x := by
      ext y; simp only [good, mem_filter, Fintype.mem_piFinset, mem_univ, true_and]
    rw [h3] at h1; linarith
  obtain ⟨y, -, hy⟩ : ∃ y ∈ (univ : Finset (Fin m → Y)),
      ε * (a-ε)^m / 2 * u ≤ ((R.filter fun x => good y x).card : ℝ) := by
    refine exists_le_of_sum_le ⟨fun _ => (Fintype.card_pos_iff.1 hY).some, mem_univ _⟩ ?_
    have h1 : ∑ y : Fin m → Y, ((R.filter fun x => good y x).card : ℝ) =
        ∑ x ∈ R, ((univ.filter fun y => good y x).card : ℝ) := by
      simp only [card_filter]; push_cast; rw [sum_comm]
    rw [h1, sum_const, card_univ, nsmul_eq_mul]
    have h2 : ((Fintype.card (Fin m → Y) : ℕ) : ℝ) = v^m := by rw [hv]; simp
    rw [h2]
    calc v^m * (ε * (a-ε)^m / 2 * u) = (ε*u) * (((a-ε)*v)^m/2) := by rw [mul_pow]; ring
      _ ≤ R.card * (((a-ε)*v)^m/2) := by
          have : 0 ≤ (a-ε)*v := mul_nonneg (by linarith) v0.le
          gcongr
      _ ≤ _ := by rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum cnt
  set X' := R.filter fun x => good y x with hX'
  set Y' := (univ : Finset Y).filter fun z => z ∈ C (Set.range y) with hY'
  have deg : ∀ x ∈ X', (a-2*ε)*v ≤ (((N x).filter fun z => z ∈ Y').card : ℝ) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
    have h4 : (((N x).filter fun z => z ∈ Y').card : ℝ) +
        ((N x).filter fun z => z ∉ C (Set.range y)).card = (N x).card := by
      have := card_filter_add_card_filter_not (s := N x) (fun z => z ∈ Y')
      have e : ((N x).filter fun z => ¬ z ∈ Y') = (N x).filter fun z => z ∉ C (Set.range y) := by
        ext z; simp [hY']
      rw [e] at this; exact_mod_cast this
    have h5 := (mem_filter.1 h1).2
    have h6 := Nv x
    nlinarith
  have total : (a-2*ε) * (X'.card * Y'.card) ≤ ((E.filter fun p => p.1 ∈ X' ∧ p.2 ∈ Y').card : ℝ) := by
    have h1 : ∑ x ∈ X', (((N x).filter fun z => z ∈ Y').card : ℝ) ≤
        ((E.filter fun p => p.1 ∈ X' ∧ p.2 ∈ Y').card : ℝ) := by
      have : (X'.sigma fun x => (N x).filter fun z => z ∈ Y').card ≤
          (E.filter fun p => p.1 ∈ X' ∧ p.2 ∈ Y').card := by
        refine card_le_card_of_injOn (fun q => (q.1, q.2)) ?_ ?_
        · rintro ⟨x, z⟩ h
          obtain ⟨h1, h2⟩ := mem_sigma.1 h
          obtain ⟨h3, h4⟩ := mem_filter.1 h2
          exact mem_filter.2 ⟨(mem_filter.1 h3).2, h1, h4⟩
        · rintro ⟨x, z⟩ _ ⟨x', z'⟩ _ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
      rw [card_sigma] at this; exact_mod_cast this
    refine le_trans ?_ h1
    calc (a-2*ε) * (X'.card * Y'.card) ≤ (a-2*ε) * (X'.card * v) := by
          have : 0 ≤ a - 2*ε := by linarith
          gcongr
          rw [hv]; exact_mod_cast card_le_univ _
      _ = ∑ _x ∈ X', (a-2*ε)*v := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum deg
  refine ⟨X', Y', hy, ?_, ?_, total⟩
  · have ne : X'.Nonempty := by
      refine card_pos.1 ?_
      have : 0 < ε * (a-ε)^m / 2 * u := by
        have : 0 < a - ε := by linarith
        positivity
      exact_mod_cast lt_of_lt_of_le this hy
    obtain ⟨x, hx⟩ := ne
    refine (deg x hx).trans ?_
    exact_mod_cast card_le_card fun z hz => (mem_filter.1 hz).2
  · intro x hx z hz
    have h1 := (mem_filter.1 hx).2.1
    refine hZ x (Set.range y) ?_ (mem_filter.1 hz).2
    rintro _ ⟨i, rfl⟩
    exact hE (x, y i) (mem_filter.1 (h1 i)).2

end FiniteMath.SymmCount
