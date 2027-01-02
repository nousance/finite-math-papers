module

public import Review.BallsRectangleProof.Rect
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! # Rows with two errors each: the probability is largest for a rectangle -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

variable {r a b : ℕ}

/-- The fraction of letters allowed at row i. -/
def gg (S : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) (i : Fin a) (q : Fin b → Fin r → ℕ) : ℝ :=
  (#{x ∈ S | ∀ j, (i, j) ∈ H → x ⬝ᵥ q j = 0} : ℝ) / #S

lemma gg_nonneg (S : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) (i : Fin a)
    (q : Fin b → Fin r → ℕ) : 0 ≤ gg S H i q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma gg_one (S : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) (i : Fin a)
    (q : Fin b → Fin r → ℕ) : gg S H i q ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)

/-- Reveal the column letters. -/
lemma reveal (S T : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) :
    compatible S T H = (∑ q ∈ Fintype.piFinset (fun _ : Fin b => T), ∏ i, gg S H i q) /
      (#T : ℝ) ^ b := by
  have e : #{p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} = ∑ q ∈ Fintype.piFinset (fun _ : Fin b => T),
        ∏ i, #{x ∈ S | ∀ j, (i, j) ∈ H → x ⬝ᵥ q j = 0} := by
    rw [card_filter, sum_product_right]
    refine sum_congr rfl fun q _ => ?_
    rw [← card_filter, ← Fintype.card_piFinset]
    congr 1; ext p
    simp only [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, fun j hj => h2 (i, j) hj⟩
    · intro h; exact ⟨fun i => (h i).1, fun e he => (h e.1).2 e.2 he⟩
  unfold compatible
  rw [e, ← div_div]
  push_cast
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun q _ => ?_
  unfold gg
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

/-- Two of many independent letters. -/
lemma marginal {T : Finset (Fin r → ℕ)} (hT : T.Nonempty) {u v : Fin b} (huv : u ≠ v)
    (φ : (Fin r → ℕ) → (Fin r → ℕ) → ℝ) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin b => T), φ (q u) (q v)) / (#T : ℝ) ^ b =
      (∑ y ∈ T, ∑ y' ∈ T, φ y y') / (#T : ℝ) ^ 2 := by
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  have fib (y y') (hy : y ∈ T) (hy' : y' ∈ T) :
      (#{q ∈ Fintype.piFinset (fun _ : Fin b => T) | (q u, q v) = (y, y')} : ℝ) * (#T : ℝ) ^ 2 =
        (#T : ℝ) ^ b := by
    have : {q ∈ Fintype.piFinset (fun _ : Fin b => T) | (q u, q v) = (y, y')} =
        Fintype.piFinset fun k => if k = u then ({y} : Finset _) else if k = v then {y'} else T := by
      ext q
      simp only [mem_filter, Fintype.mem_piFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨h, h1, h2⟩ k
        split_ifs with c1 c2
        · rw [c1, h1]; simp
        · rw [c2, h2]; simp
        · exact h k
      · intro h
        have hu := h u; have hv := h v
        rw [if_pos rfl, mem_singleton] at hu
        rw [if_neg huv.symm, if_pos rfl, mem_singleton] at hv
        refine ⟨fun k => ?_, hu, hv⟩
        have := h k
        split_ifs at this with c1 c2
        · rw [mem_singleton.mp this]; exact hy
        · rw [mem_singleton.mp this]; exact hy'
        · exact this
    rw [this, Fintype.card_piFinset]
    push_cast
    have e1 : (#T : ℝ) ^ 2 = (∏ k : Fin b, if k = u then (#T : ℝ) else 1) *
        ∏ k : Fin b, if k = v then (#T : ℝ) else 1 := by
      rw [prod_ite_eq' univ u, prod_ite_eq' univ v]; simp [sq]
    rw [e1, ← prod_mul_distrib, ← prod_mul_distrib]
    calc _ = ∏ _k : Fin b, (#T : ℝ) := prod_congr rfl fun k _ => by
          by_cases c1 : k = u
          · subst c1; simp [huv]
          · by_cases c2 : k = v
            · subst c2; simp [c1]
            · simp [c1, c2]
      _ = _ := by simp
  rw [← sum_product (s := T) (t := T) (f := fun p => φ p.1 p.2),
    ← sum_fiberwise_of_maps_to (s := Fintype.piFinset (fun _ : Fin b => T)) (t := T ×ˢ T)
      (g := fun q => (q u, q v)) (fun q hq => by
        rw [Fintype.mem_piFinset] at hq; exact mem_product.mpr ⟨hq u, hq v⟩), sum_div, sum_div]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_product.mp hp
  have e : ∑ q ∈ {q ∈ Fintype.piFinset (fun _ : Fin b => T) | (q u, q v) = p}, φ (q u) (q v) =
      #{q ∈ Fintype.piFinset (fun _ : Fin b => T) | (q u, q v) = p} * φ p.1 p.2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun q hq => ?_
    have := (mem_filter.mp hq).2
    rw [← this]
  rw [e, div_eq_div_iff (by positivity) (by positivity), ← fib p.1 p.2 h1 h2]
  ring

/-- The arithmetic-geometric mean inequality for j-th powers. -/
lemma am_gm {ι : Type} {J : Finset ι} (hJ : J.Nonempty) (x : ι → ℝ) (hx : ∀ i ∈ J, 0 ≤ x i) :
    ∏ i ∈ J, x i ≤ (∑ i ∈ J, x i ^ #J) / #J ∧
      ((∃ i ∈ J, ∃ i' ∈ J, x i ≠ x i') → ∏ i ∈ J, x i < (∑ i ∈ J, x i ^ #J) / #J) := by
  have c0 : #J ≠ 0 := (card_pos.mpr hJ).ne'
  have c0' : (0 : ℝ) < #J := by exact_mod_cast card_pos.mpr hJ
  have w1 : ∑ _i ∈ J, (#J : ℝ)⁻¹ = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ c0'.ne']
  have e1 : ∏ i ∈ J, (x i ^ #J) ^ (#J : ℝ)⁻¹ = ∏ i ∈ J, x i :=
    prod_congr rfl fun i hi => Real.pow_rpow_inv_natCast (hx i hi) c0
  have e2 : ∑ i ∈ J, (#J : ℝ)⁻¹ * x i ^ #J = (∑ i ∈ J, x i ^ #J) / #J := by
    rw [← mul_sum, div_eq_inv_mul]
  have le := Real.geom_mean_le_arith_mean_weighted J (fun _ => (#J : ℝ)⁻¹) (fun i => x i ^ #J)
    (fun _ _ => by positivity) w1 (fun i hi => pow_nonneg (hx i hi) _)
  rw [e1, e2] at le
  refine ⟨le, ?_⟩
  rintro ⟨i, hi, i', hi', hne⟩
  refine lt_of_le_of_ne le fun h => hne ?_
  have := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos J (fun _ => (#J : ℝ)⁻¹)
    (fun i => x i ^ #J) (fun _ _ => by positivity) w1 (fun i hi => pow_nonneg (hx i hi) _)).mp
    (by rw [e1, e2]; exact h) i hi i' hi'
  exact (pow_left_inj₀ (hx i hi) (hx i' hi') c0).mp this

/-- E c(Y₁, Y₂)^j. -/
def mm (S T : Finset (Fin r → ℕ)) (j : ℕ) : ℝ :=
  (∑ y ∈ T, ∑ y' ∈ T, ((both S y y' : ℝ) / #S) ^ j) / (#T : ℝ) ^ 2

/-- What we need of the two alphabets. -/
structure Alph (S T : Finset (Fin r → ℕ)) : Prop where
  s0 : 0 ∈ S
  t0 : 0 ∈ T
  pair : ∃ x ∈ S, ∃ y ∈ T, x ⬝ᵥ y ≠ 0

variable {S T : Finset (Fin r → ℕ)}

lemma gg_pair (H : Finset (Fin a × Fin b)) {i : Fin a} {u v : Fin b} (hu : (i, u) ∈ H)
    (hv : (i, v) ∈ H) (q : Fin b → Fin r → ℕ) : gg S H i q ≤ (both S (q u) (q v) : ℝ) / #S := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun x hx => ?_))
    (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h1, h2 u hu, h2 v hv⟩

/-- At least j rows with two edges each. -/
lemma concentrate (h : Alph S T) (H : Finset (Fin a × Fin b)) {J : Finset (Fin a)} (hJ : J.Nonempty)
    (u v : Fin a → Fin b) (huv : ∀ i ∈ J, u i ≠ v i ∧ (i, u i) ∈ H ∧ (i, v i) ∈ H) :
    compatible S T H ≤ mm S T #J ∧
      ((∃ q ∈ Fintype.piFinset (fun _ : Fin b => T), ∃ i ∈ J, ∃ i' ∈ J,
        both S (q (u i)) (q (v i)) ≠ both S (q (u i')) (q (v i'))) → compatible S T H < mm S T #J) := by
  have hT : T.Nonempty := ⟨0, h.t0⟩
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr hT
  have j0 : (0 : ℝ) < #J := by exact_mod_cast card_pos.mpr hJ
  let c (q : Fin b → Fin r → ℕ) (i : Fin a) : ℝ := (both S (q (u i)) (q (v i)) : ℝ) / #S
  have c0 (q i) : 0 ≤ c q i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have st (q) : ∏ i, gg S H i q ≤ ∏ i ∈ J, c q i := by
    rw [← prod_sdiff (subset_univ J)]
    calc _ ≤ 1 * ∏ i ∈ J, gg S H i q := by
          refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => gg_nonneg S H i q)
          exact prod_le_one₀ (fun i _ => gg_nonneg S H i q) fun i _ => gg_one S H i q
      _ ≤ _ := by
          rw [one_mul]
          exact prod_le_prod₀ (fun i _ => gg_nonneg S H i q)
            fun i hi => gg_pair H (huv i hi).2.1 (huv i hi).2.2 q
  have ag (q) := am_gm hJ (c q) (fun i _ => c0 q i)
  have tot : (∑ q ∈ Fintype.piFinset (fun _ : Fin b => T), (∑ i ∈ J, c q i ^ #J) / #J) /
      (#T : ℝ) ^ b = mm S T #J := by
    rw [← sum_div, sum_comm, div_right_comm, sum_div]
    have : ∀ i ∈ J, (∑ q ∈ Fintype.piFinset (fun _ : Fin b => T), c q i ^ #J) / (#T : ℝ) ^ b =
        mm S T #J := fun i hi => marginal hT (huv i hi).1 fun y y' => ((both S y y' : ℝ) / #S) ^ #J
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; field_simp
  rw [reveal, ← tot]
  constructor
  · exact div_le_div_of_nonneg_right (sum_le_sum fun q _ => (st q).trans (ag q).1) (by positivity)
  · rintro ⟨q, hq, i, hi, i', hi', hne⟩
    refine div_lt_div_of_pos_right (sum_lt_sum (fun q _ => (st q).trans (ag q).1) ⟨q, hq, ?_⟩)
      (by positivity)
    refine (st q).trans_lt ((ag q).2 ⟨i, hi, i', hi', fun h => hne ?_⟩)
    have := (div_left_inj' hS0.ne').mp h
    exact_mod_cast this

/-- More edges cost strictly more. -/
lemma extra (h : Alph S T) {H H' : Finset (Fin a × Fin b)} (hs : H ⊂ H') :
    compatible S T H' < compatible S T H := by
  obtain ⟨hsub, e, he, he'⟩ := (ssubset_iff_exists_subset_erase.mp hs |> fun ⟨e, he, h⟩ =>
    ⟨hs.1, e, he, fun hh => (mem_erase.mp (h hh)).1 rfl⟩ :
      H ⊆ H' ∧ ∃ e ∈ H', e ∉ H)
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
  have t0 : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr ⟨0, h.t0⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := h.pair
  unfold compatible
  refine div_lt_div_of_pos_right (Nat.cast_lt.mpr (card_lt_card ?_)) (by positivity)
  refine ssubset_iff_of_subset (fun p hp => ?_) |>.mpr
    ⟨(Pi.single e.1 x, Pi.single e.2 y), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h1, fun e he => h2 e (hsub he)⟩
  · rw [Fintype.mem_piFinset]; intro i
    by_cases c : i = e.1
    · subst c; simpa using hx
    · simpa [Pi.single_eq_of_ne c] using h.s0
  · rw [Fintype.mem_piFinset]; intro i
    by_cases c : i = e.2
    · subst c; simpa using hy
    · simpa [Pi.single_eq_of_ne c] using h.t0
  · intro f hf
    by_cases c1 : f.1 = e.1
    · by_cases c2 : f.2 = e.2
      · exact absurd (Prod.ext c1 c2 ▸ hf) he'
      · simp [Pi.single_eq_of_ne c2]
    · simp [Pi.single_eq_of_ne c1]
  · intro hh
    have := (mem_filter.mp hh).2 e he
    simp only [Pi.single_eq_same] at this
    exact hxy this

/-- A rectangle with two columns anywhere in the table. -/
lemma rect_mean (h : Alph S T) {J : Finset (Fin a)} {u v : Fin b} (huv : u ≠ v) :
    compatible S T (J ×ˢ {u, v}) = mm S T #J := by
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr ⟨0, h.s0⟩
  rw [reveal, mm, ← marginal (b := b) ⟨0, h.t0⟩ huv]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [← prod_const, ← prod_subset (subset_univ J)]
  · refine prod_congr rfl fun i hi => ?_
    unfold gg both
    congr 2
    refine congrArg card ?_
    ext x
    simp only [mem_filter, mem_product, hi, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 u (Or.inl rfl), h2 v (Or.inr rfl)⟩
    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, ?_⟩; rintro j (rfl | rfl) <;> assumption
  · intro i _ hi
    unfold gg
    rw [filter_true_of_mem fun x _ j hj => absurd (mem_product.mp hj).1 hi, div_self hS0.ne']

/-- Equality only for a rectangle. -/
lemma concentrate_eq (h : Alph S T) (H : Finset (Fin a × Fin b)) {J : Finset (Fin a)}
    (hJ : J.Nonempty) (u v : Fin a → Fin b)
    (huv : ∀ i ∈ J, u i ≠ v i ∧ (i, u i) ∈ H ∧ (i, v i) ∈ H) (heq : compatible S T H = mm S T #J) :
    ∃ w w' : Fin b, w ≠ w' ∧ H = J ×ˢ {w, w'} := by
  obtain ⟨i₀, hi₀⟩ := hJ
  obtain ⟨x, hx, y, hy, hxy⟩ := h.pair
  have full : both S 0 0 = #S := by unfold both; rw [filter_true_of_mem]; simp
  have less : both S y 0 < #S ∧ both S 0 y < #S := by
    constructor <;>
    · refine card_lt_card (filter_ssubset.mpr ⟨x, hx, ?_⟩); simp [hxy]
  have same : ∀ i ∈ J, ({u i, v i} : Finset (Fin b)) = {u i₀, v i₀} := by
    intro i hi
    by_contra hne
    have : ∃ i₁ ∈ J, ∃ i₂ ∈ J, ∃ w, (w = u i₁ ∨ w = v i₁) ∧ w ≠ u i₂ ∧ w ≠ v i₂ := by
      by_contra hn
      push Not at hn
      refine hne (Subset.antisymm ?_ ?_)
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw ⊢
        by_contra hc; push Not at hc
        exact hc.2 (hn i hi i₀ hi₀ w hw hc.1)
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw ⊢
        by_contra hc; push Not at hc
        exact hc.2 (hn i₀ hi₀ i hi w hw hc.1)
    obtain ⟨i₁, h1, i₂, h2, w, hw, hw1, hw2⟩ := this
    refine heq.not_lt ((concentrate h H ⟨i₀, hi₀⟩ u v huv).2
      ⟨Pi.single w y, ?_, i₁, h1, i₂, h2, ?_⟩)
    · rw [Fintype.mem_piFinset]; intro k
      by_cases c : k = w
      · subst c; simpa using hy
      · simpa [Pi.single_eq_of_ne c] using h.t0
    · have ne := (huv i₁ h1).1
      rw [Pi.single_eq_of_ne hw1.symm, Pi.single_eq_of_ne hw2.symm, full]
      rcases hw with rfl | rfl
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne ne.symm]; exact less.1.ne
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne ne]; exact less.2.ne
  have sub : J ×ˢ {u i₀, v i₀} ⊆ H := by
    rintro ⟨i, w⟩ hw
    obtain ⟨hi, hw⟩ := mem_product.mp hw
    simp only at hi hw
    rw [← same i hi, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [(huv i hi).2.1, (huv i hi).2.2]
  refine ⟨u i₀, v i₀, (huv i₀ hi₀).1, ?_⟩
  by_contra hne
  have := extra h (ssubset_of_subset_of_ne sub (Ne.symm hne))
  rw [rect_mean h (huv i₀ hi₀).1, heq] at this
  exact lt_irrefl _ this

end BallsConc
