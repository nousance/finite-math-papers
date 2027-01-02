module

public import Review.SquaresAtomsProof.Greedy

@[expose] public section

/-! # Counting the arrays with a large atom -/

noncomputable section
namespace SquaresAt
open Finset
open scoped Classical

variable {n q : ℕ}

lemma ret_le [NeZero q] (I : Finset (Fin n)) (v : Fin n → ZMod q) : ret I v ≤ 1 := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold ret
  calc _ ≤ 1 / (q : ℝ) * ∑ _z : ZMod q, (1 : ℝ) := by
        gcongr with z _
        exact prod_le_one₀ (fun _ _ => (ph_pos _).le) fun _ _ => ph_le _
    _ = 1 := by simp [ZMod.card, q0.ne']

lemma re_mul [NeZero q] (x y : ZMod q) : (ch x).re * (ch y).re = ((ch (x + y)).re + (ch (x - y)).re) / 2 := by
  have e1 : ch (x + y) = ch x * ch y := AddChar.map_add_eq_mul _ _ _
  have e2 : ch (x - y) = ch x * (starRingEnd ℂ) (ch y) := by
    rw [sub_eq_add_neg]
    show (ZMod.stdAddChar (x + -y) : ℂ) = _
    rw [AddChar.map_add_eq_mul]
    congr 1
    show (ZMod.stdAddChar (-y) : ℂ) = (starRingEnd ℂ) (ZMod.stdAddChar y)
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [e1, e2, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

lemma re_sum_zero [NeZero q] (t : ZMod q) : ∑ z : ZMod q, (ch (z * t)).re = if t = 0 then (q : ℝ) else 0 := by
  have h := AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar q)
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum] at h2
  refine Eq.trans h2 ?_
  split_ifs <;> simp [ZMod.card]

lemma hit_nonneg [NeZero q] (I : Finset (Fin n)) (v : Fin n → ZMod q) : ∀ t, 0 ≤ hit I v t := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  induction I using Finset.induction_on with
  | empty =>
    intro t
    unfold hit
    simp only [prod_empty, mul_one, re_sum_zero]
    split_ifs <;> positivity
  | insert i I hi ih =>
    intro t
    have : hit (insert i I) v t = 5 / 8 * hit I v t + 3 / 16 * (hit I v (t + v i) + hit I v (t - v i)) := by
      unfold hit
      simp only [prod_insert hi]
      have e : ∀ z : ZMod q, (ch (z * t)).re * (ph (z * v i) * ∏ i ∈ I, ph (z * v i)) = 5 / 8 * ((ch (z * t)).re * ∏ i ∈ I, ph (z * v i)) +
          3 / 16 * ((ch (z * (t + v i))).re * ∏ i ∈ I, ph (z * v i) + (ch (z * (t - v i))).re * ∏ i ∈ I, ph (z * v i)) := by
        intro z
        have m := re_mul (z * t) (z * v i)
        rw [← mul_add, ← mul_sub] at m
        have : ph (z * v i) = 5 / 8 + 3 / 8 * (ch (z * v i)).re := rfl
        rw [this]
        linear_combination (3 / 8 * ∏ i ∈ I, ph (z * v i)) * m
      simp only [e, sum_add_distrib, ← mul_sum]; ring
    rw [this]
    have := ih t; have := ih (t + v i); have := ih (t - v i)
    positivity

lemma hit_total [NeZero q] (I : Finset (Fin n)) (v : Fin n → ZMod q) : ∑ t, hit I v t = 1 := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold hit
  rw [← mul_sum, sum_comm]
  have e : ∀ z : ZMod q, ∑ t : ZMod q, (ch (z * t)).re * ∏ i ∈ I, ph (z * v i) = if z = 0 then (q : ℝ) else 0 := by
    intro z
    rw [← sum_mul]
    simp only [mul_comm z]
    rw [re_sum_zero]
    split_ifs with h
    · subst h
      have : ∀ i, ph ((v i) * (0 : ZMod q)) = 1 := by intro i; rw [mul_zero, ph_eq]; simp [dist]
      simp only [this, prod_const_one, mul_one]
    · rw [zero_mul]
  simp only [e]
  simp [q0.ne']

lemma ret_congr [NeZero q] {I : Finset (Fin n)} {v w : Fin n → ZMod q} (h : ∀ i ∈ I, v i = w i) : ret I v = ret I w := by
  unfold ret; congr 1; exact sum_congr rfl fun z _ => prod_congr rfl fun i hi => by rw [h i hi]

lemma hit_congr [NeZero q] {I : Finset (Fin n)} {v w : Fin n → ZMod q} (h : ∀ i ∈ I, v i = w i) (t : ZMod q) : hit I v t = hit I w t := by
  unfold hit; congr 1; exact sum_congr rfl fun z _ => by congr 1; exact prod_congr rfl fun i hi => by rw [h i hi]

/-- The arrays with a short list, weighted by a power of the atom. -/
theorem weighted_count [NeZero q] {κ L τ : ℝ} (hL : 40 ≤ L) (hτ : 0 ≤ τ) {m M : ℕ} (hM : M ≤ n) (𝒜 : Finset (Fin n → ZMod q))
    (h : ∀ v ∈ 𝒜, ∃ I : Finset (Fin n), #(I ∪ badpos I v) ≤ m ∧ L / 40 * T κ v ≤ ret I v ∧ Real.exp (-τ) ≤ T κ v) :
    ∑ v ∈ 𝒜, T κ v ^ M ≤ 4 ^ n * (q ^ m * (2 ^ n * (40 / L) ^ M * Real.exp (τ * (n - M : ℕ)))) := by
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have L0 : 0 < L := by linarith
  choose! I h1 h2 h3 using h
  obtain ⟨C, hC⟩ : ∃ C, C = 2 ^ n * (40 / L) ^ M * Real.exp (τ * (n - M : ℕ)) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  rw [← hC]
  -- one fiber
  have fiber : ∀ (J K : Finset (Fin n)) (z : K → ZMod q),
      ∑ v ∈ 𝒜.filter (fun v => (I v = J ∧ I v ∪ badpos (I v) v = K) ∧ (fun i : K => v i) = z), T κ v ^ M ≤ C := by
    intro J K z
    rcases (𝒜.filter (fun v => (I v = J ∧ I v ∪ badpos (I v) v = K) ∧ (fun i : K => v i) = z)).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · rw [h0, sum_empty]; exact C0
    obtain ⟨wA, ⟨w1, w2⟩, w3⟩ := mem_filter.1 hw
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ret J w := ⟨_, rfl⟩
    have low := h2 w wA
    rw [w1, ← hρ] at low
    have Tw := h3 w wA
    have T0 : 0 < T κ w := lt_of_lt_of_le (Real.exp_pos _) Tw
    have ρT : Real.exp (-τ) ≤ ρ := by
      refine Tw.trans (le_trans ?_ low)
      exact le_mul_of_one_le_left T0.le (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have ρ0 : 0 < ρ := lt_of_lt_of_le (Real.exp_pos _) ρT
    have ρ1 : ρ ≤ 1 := hρ ▸ ret_le J w
    have JK : J ⊆ K := by rw [← w2, ← w1]; exact subset_union_left
    have same : ∀ v ∈ 𝒜.filter (fun v => (I v = J ∧ I v ∪ badpos (I v) v = K) ∧ (fun i : K => v i) = z), ∀ i ∈ K, v i = w i := by
      intro v hv i hi
      have := (mem_filter.1 hv).2.2.trans w3.symm
      exact congrFun this ⟨i, hi⟩
    let H : Finset (ZMod q) := univ.filter fun t => ρ / 2 ≤ hit J w t
    have cH : (#H : ℝ) ≤ 2 / ρ := by
      rw [le_div_iff₀ ρ0]
      have : ∑ _t ∈ H, ρ / 2 ≤ ∑ t, hit J w t := (sum_le_sum fun t ht => (mem_filter.1 ht).2).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => hit_nonneg J w t)
      rw [hit_total, sum_const, nsmul_eq_mul] at this
      linarith
    have sub : 𝒜.filter (fun v => (I v = J ∧ I v ∪ badpos (I v) v = K) ∧ (fun i : K => v i) = z) ⊆ Fintype.piFinset fun i => if i ∈ K then {w i} else H := by
      intro v hv
      rw [Fintype.mem_piFinset]
      intro i
      obtain ⟨-, ⟨v1, v2⟩, -⟩ := mem_filter.1 hv
      split_ifs with hi
      · exact mem_singleton.2 (same v hv i hi)
      · have ni : i ∉ J ∧ i ∉ badpos J v := by rw [← v2, mem_union, v1] at hi; push Not at hi; exact hi
        have g := good_hit ni.1 ni.2
        rw [ret_congr fun i hi => same v hv i (JK hi), hit_congr fun i hi => same v hv i (JK hi), ← hρ] at g
        exact mem_filter.2 ⟨mem_univ _, g⟩
    have two : 1 ≤ 2 / ρ := by rw [le_div_iff₀ ρ0]; linarith
    have cF : (#(𝒜.filter (fun v => (I v = J ∧ I v ∪ badpos (I v) v = K) ∧ (fun i : K => v i) = z)) : ℝ) ≤ (2 / ρ) ^ n := by
      calc _ ≤ ((∏ i : Fin n, #(if i ∈ K then ({w i} : Finset (ZMod q)) else H) : ℕ) : ℝ) := by
            rw [← Fintype.card_piFinset]; exact_mod_cast card_le_card sub
        _ = ∏ i : Fin n, (#(if i ∈ K then ({w i} : Finset (ZMod q)) else H) : ℝ) := by push_cast; rfl
        _ ≤ ∏ _i : Fin n, 2 / ρ := by
            refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
            split_ifs
            · rw [card_singleton, Nat.cast_one]; exact two
            · exact cH
        _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
    have each : ∀ v ∈ 𝒜.filter (fun v => (I v = J ∧ I v ∪ badpos (I v) v = K) ∧ (fun i : K => v i) = z), T κ v ^ M ≤ (40 / L * ρ) ^ M := by
      intro v hv
      obtain ⟨vA, ⟨v1, -⟩, -⟩ := mem_filter.1 hv
      have l := h2 v vA
      rw [v1, ret_congr fun i hi => same v hv i (JK hi), ← hρ] at l
      have : 0 ≤ T κ v := (Real.exp_pos _).le.trans (h3 v vA)
      refine pow_le_pow_left₀ this ?_ M
      rw [div_mul_eq_mul_div, le_div_iff₀ L0]; linarith
    calc _ ≤ ∑ _v ∈ 𝒜.filter (fun v => (I v = J ∧ I v ∪ badpos (I v) v = K) ∧ (fun i : K => v i) = z), (40 / L * ρ) ^ M := sum_le_sum each
      _ = #(𝒜.filter (fun v => (I v = J ∧ I v ∪ badpos (I v) v = K) ∧ (fun i : K => v i) = z)) * (40 / L * ρ) ^ M := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 / ρ) ^ n * (40 / L * ρ) ^ M := by gcongr
      _ = 2 ^ n * (40 / L) ^ M * (1 / ρ) ^ (n - M) := by
          have : (2 / ρ) ^ n = 2 ^ n * ((1 / ρ) ^ (n - M) * (1 / ρ) ^ M) := by rw [← pow_add, Nat.sub_add_cancel hM, ← mul_pow]; congr 1; ring
          rw [this, mul_pow]
          have : (1 / ρ) ^ M * ρ ^ M = 1 := by rw [← mul_pow, one_div, inv_mul_cancel₀ ρ0.ne', one_pow]
          linear_combination (2 ^ n * (1 / ρ) ^ (n - M) * (40 / L) ^ M) * this
      _ ≤ 2 ^ n * (40 / L) ^ M * Real.exp τ ^ (n - M) := by
          gcongr
          rw [one_div, inv_le_comm₀ ρ0 (Real.exp_pos _), ← Real.exp_neg]; exact ρT
      _ = C := by rw [hC, ← Real.exp_nat_mul]; congr 2; ring
  have pair : ∀ JK : Finset (Fin n) × Finset (Fin n), ∑ v ∈ 𝒜.filter (fun v => (I v, I v ∪ badpos (I v) v) = JK), T κ v ^ M ≤ q ^ m * C := by
    rintro ⟨J, K⟩
    rcases (𝒜.filter (fun v => (I v, I v ∪ badpos (I v) v) = (J, K))).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · rw [h0, sum_empty]; positivity
    obtain ⟨wA, hw⟩ := mem_filter.1 hw
    have hK : I w ∪ badpos (I w) w = K := congrArg Prod.snd hw
    have cK : #K ≤ m := by
      rw [← hK]; exact h1 w wA
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (K → ZMod q))) (g := fun v i => v i) fun _ _ => mem_univ _]
    calc _ ≤ ∑ _z : K → ZMod q, C := by
          refine sum_le_sum fun z _ => le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) (fiber J K z)
          ext v; simp only [mem_filter, Prod.mk.injEq]; tauto
      _ = (q : ℝ) ^ #K * C := by simp [ZMod.card]
      _ ≤ _ := by gcongr
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Finset (Fin n) × Finset (Fin n)))) (g := fun v => (I v, I v ∪ badpos (I v) v)) fun _ _ => mem_univ _]
  calc _ ≤ ∑ _JK : Finset (Fin n) × Finset (Fin n), (q : ℝ) ^ m * C := sum_le_sum fun JK _ => pair JK
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      push_cast
      rw [← mul_pow]; norm_num

end SquaresAt
