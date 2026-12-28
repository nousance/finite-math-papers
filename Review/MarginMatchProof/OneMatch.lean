module

public import Review.MarginMatchProof.Moment

@[expose] public section

/-! # The probability of one matching of links -/

noncomputable section
namespace MarginMatch
open Finset MarginLowRank.Answer MarginPairs
open scoped Classical

/-- The sign patterns allowed at density p. -/
def kinds (p : ℝ) : Finset Bool := if p = 1 / 2 then univ else {false}

lemma kinds_true {p : ℝ} (h : true ∈ kinds p) : p = 1 / 2 := by
  by_contra h'
  unfold kinds at h
  rw [ite_eq_right h'] at h
  simp at h

lemma kinds_false (p : ℝ) : false ∈ kinds p := by unfold kinds; split_ifs <;> simp

/-- The factor exp(-n/m) + 1[p = 1/2] exp(n/m). -/
def lam (p : ℝ) (m n : ℕ) : ℝ := Real.exp (-((n : ℝ) / m)) + if p = 1 / 2 then Real.exp ((n : ℝ) / m) else 0

/-- The list of 2k rows with prescribed first halves and signs. -/
def fill {k n : ℕ} (z : Fin k → Fin n → Bool) (σ : Fin k → Bool) (x : Fin k × Bool) : Fin n → Bool :=
  MarginPairs.flip (σ x.1 && x.2) (z x.1)

lemma flip_false {n : ℕ} (x : Fin n → Bool) : MarginPairs.flip false x = x := by funext j; simp [MarginPairs.flip]

lemma mat_split {m n a c k : ℕ} {p : ℝ} (hn : 0 < n) (ρ : Fin k × Bool ↪ Fin m) :
    pr m n a c (fun X => Mat (link p X) k ρ) = ∑ σ ∈ Fintype.piFinset fun _ : Fin k => kinds p,
      ∑ z ∈ lists k n a, pr m n a c (fun X => ∀ x, X (ρ x) = fill z σ x) := by
  unfold pr
  simp only [← sum_div, ← Nat.cast_sum]
  congr 2
  rw [← sum_product']
  let f : (Fin m → Fin n → Bool) → (Fin k → Bool) × (Fin k → Fin n → Bool) := fun X =>
    (fun i => decide (X (ρ (i, true)) ≠ X (ρ (i, false))), fun i => X (ρ (i, false)))
  have lk : ∀ (X : Fin m → Fin n → Bool), Mat (link p X) k ρ → ∀ i, (f X).1 i ∈ kinds p ∧
      X (ρ (i, true)) = MarginPairs.flip ((f X).1 i) (X (ρ (i, false))) := by
    intro X h i
    show decide _ ∈ _ ∧ _ = MarginPairs.flip (decide _) _
    rcases h i with h | ⟨h, h'⟩
    · simp only [h, ne_eq, not_true_eq_false, decide_false]
      exact ⟨kinds_false p, (flip_false _).symm⟩
    · have ne : X (ρ (i, true)) ≠ X (ρ (i, false)) := by
        intro e
        have := h' ⟨0, hn⟩
        rw [e] at this
        revert this; cases X (ρ (i, false)) ⟨0, hn⟩ <;> simp
      rw [decide_eq_true ne]
      refine ⟨by unfold kinds; rw [ite_eq_left h]; exact mem_univ _, ?_⟩
      funext j; rw [MarginPairs.flip, h' j]; cases X (ρ (i, true)) j <;> rfl
  rw [card_eq_sum_card_fiberwise (f := f) (t := (Fintype.piFinset fun _ : Fin k => kinds p) ×ˢ lists k n a)]
  · refine sum_congr rfl fun q hq => ?_
    congr 1
    ext X
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      refine ⟨h1, ?_⟩
      rintro ⟨i, b⟩
      cases b
      · simp [fill, flip_false, f]
      · have := (lk X h2 i).2
        simpa [fill, f] using this
    · rintro ⟨h1, h2⟩
      obtain ⟨q1, q2⟩ := mem_product.1 hq
      have q1 := Fintype.mem_piFinset.1 q1
      have e1 : ∀ i, X (ρ (i, false)) = q.2 i := fun i => by rw [h2]; simp [fill, flip_false]
      have e2 : ∀ i, X (ρ (i, true)) = MarginPairs.flip (q.1 i) (q.2 i) := fun i => by rw [h2]; simp [fill]
      have e3 : ∀ i, decide (X (ρ (i, true)) ≠ X (ρ (i, false))) = q.1 i := by
        intro i
        rw [e1, e2]
        cases h : q.1 i
        · simp [flip_false]
        · apply decide_eq_true
          intro e
          have := congrFun e ⟨0, hn⟩
          revert this; unfold MarginPairs.flip; cases q.2 i ⟨0, hn⟩ <;> simp
      refine ⟨⟨h1, fun i => ?_⟩, Prod.ext (funext e3) (funext e1)⟩
      show Linked p X _ _
      cases h : q.1 i
      · left; rw [e1, e2, h, flip_false]
      · right
        refine ⟨kinds_true (h ▸ q1 i), fun j => ?_⟩
        rw [e1, e2, h]; unfold MarginPairs.flip; cases q.2 i j <;> rfl
  · intro X hX
    obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hX)
    exact mem_coe.2 (mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => (lk X h2 i).1,
      Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, h1.1 _⟩⟩)

/-- The equal pairs. -/
def eqs {k : ℕ} (σ : Fin k → Bool) : Finset (Fin k) := {i | σ i = false}

/-- The part of the exponent that comes from the overlaps of the representatives. -/
def cross {k n : ℕ} (p : ℝ) (m : ℕ) (σ : Fin k → Bool) (z : Fin k → Fin n → Bool) : ℝ :=
  2 / (m * (p * (1 - p))) * ∑ q ∈ (eqs σ ×ˢ eqs σ) with q.1 ≠ q.2, lap p (z q.1) (z q.2)

lemma lap_self {n a : ℕ} {p : ℝ} (ha : (a : ℝ) = p * n) {x : Fin n → Bool} (hx : x ∈ words n a) :
    lap p x x = n * (p * (1 - p)) := by
  unfold lap bit
  simp only [← sq]
  rw [sq_bits p (mem_filter.1 hx).2, ha]; ring

/-- The exponent of the estimate for 2k rows. -/
lemma tilt_fill {k m n a s : ℕ} {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (hm : 0 < m) (ha : (a : ℝ) = p * n)
    (e : Fin s ≃ Fin k × Bool) (hs : s = 2 * k)
    {σ : Fin k → Bool} (hσ : ∀ i, σ i ∈ kinds p) {z : Fin k → Fin n → Bool} (hz : ∀ i, z i ∈ words n a) :
    tilt p m (fun i => fill z σ (e i)) = ((k : ℝ) - 2 * #(eqs σ)) * (n / m) - cross p m σ z := by
  have q0 : 0 < 1 - p := by linarith
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have dv : ∀ j, dev p (fun i => fill z σ (e i) j) = 2 * ∑ i ∈ eqs σ, bit p (z i j) := by
    intro j
    unfold dev
    rw [show ∑ i, (((fill z σ (e i) j).toNat : ℝ) - p) = ∑ x, (((fill z σ x j).toNat : ℝ) - p) from
      e.sum_comp fun x => (((fill z σ x j).toNat : ℝ) - p), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [mul_sum, eqs, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    have h := hσ i
    cases h' : σ i
    · simp [fill, h', flip_false, bit]; ring
    · rw [h'] at h
      have := kinds_true h
      simp only [fill, h', MarginPairs.flip]
      cases z i j <;> simp [this] <;> norm_num
  have sq' : ∑ j, dev p (fun i => fill z σ (e i) j) ^ 2 =
      4 * (#(eqs σ) * (n * (p * (1 - p))) + ∑ q ∈ (eqs σ ×ˢ eqs σ) with q.1 ≠ q.2, lap p (z q.1) (z q.2)) := by
    have h1 : ∑ j, dev p (fun i => fill z σ (e i) j) ^ 2 = 4 * ∑ q ∈ eqs σ ×ˢ eqs σ, lap p (z q.1) (z q.2) := by
      simp only [dv, mul_pow, sq (∑ i ∈ eqs σ, _), sum_mul_sum, ← sum_product']
      rw [← mul_sum, sum_comm]
      norm_num [lap]
    rw [h1, ← sum_filter_add_sum_filter_not (eqs σ ×ˢ eqs σ) (fun q => q.1 = q.2)]
    congr 2
    have : ∑ q ∈ (eqs σ ×ˢ eqs σ) with q.1 = q.2, lap p (z q.1) (z q.2) = ∑ i ∈ eqs σ, lap p (z i) (z i) := by
      refine sum_bij' (fun q _ => q.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
      · intro q hq; exact (mem_product.1 (mem_filter.1 hq).1).1
      · intro i hi; exact mem_filter.2 ⟨mem_product.2 ⟨hi, hi⟩, rfl⟩
      · intro q hq; exact Prod.ext rfl (mem_filter.1 hq).2
      · intro i _; rfl
      · intro q hq; rw [(mem_filter.1 hq).2]
    rw [this, sum_congr rfl fun i _ => lap_self ha (hz i), sum_const, nsmul_eq_mul]
  unfold tilt cross
  rw [sq', hs]
  push_cast
  field_simp
  ring

lemma exp_two {t B : ℝ} (h : t ≤ B) (hB : 0 ≤ B) : Real.exp t ≤ 1 + t + t ^ 2 * Real.exp B := by
  have h1 : Real.exp t - 1 ≤ t * Real.exp t := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add] at this
    simp at this
    nlinarith
  have h2 : Real.exp t - 1 - t ≤ t * (Real.exp t - 1) := by linarith
  rcases le_total 0 t with h0 | h0
  · have h3 : t * (Real.exp t - 1) ≤ t * (t * Real.exp t) := mul_le_mul_of_nonneg_left h1 h0
    have h4 : t ^ 2 * Real.exp t ≤ t ^ 2 * Real.exp B := by gcongr
    nlinarith
  · have h3 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have h4 : t * (Real.exp t - 1) ≤ t * t := mul_le_mul_of_nonpos_left h3 h0
    have h5 : t ^ 2 * 1 ≤ t ^ 2 * Real.exp B := by gcongr; exact Real.one_le_exp hB
    nlinarith

/-- The average of the overlap factor. -/
lemma cross_mean {k m n a : ℕ} {p L η : ℝ} (hη : 0 < η) (hη2 : η ≤ p) (hη3 : p ≤ 1 - η) (hL : 0 < L)
    (lm : L * n ≤ m) (hb : 0 < n.choose a) (ha : (a : ℝ) = p * n) (hn : 2 ≤ n) (σ : Fin k → Bool) :
    (n.choose a : ℝ) ^ k ≤ ∑ z ∈ lists k n a, Real.exp (-cross p m σ z) ∧
    ∑ z ∈ lists k n a, Real.exp (-cross p m σ z) ≤
      (n.choose a : ℝ) ^ k * (1 + 8 * k ^ 4 / (L ^ 2 * η ^ 4) * Real.exp (2 * k / L) / n) := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) lm
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast hb
  have v : η ^ 2 ≤ p * (1 - p) := by nlinarith
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin k × Fin k), I = (eqs σ ×ˢ eqs σ).filter (fun q => q.1 ≠ q.2) := ⟨_, rfl⟩
  have cI : (#I : ℝ) ≤ k ^ 2 := by
    have := card_le_univ I
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at this
    exact_mod_cast this
  obtain ⟨g, hg⟩ : ∃ g, g = 2 / (m * (p * (1 - p))) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have g1 : g ≤ 2 / (L * η ^ 2) / n := by
    rw [hg, div_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc L * η ^ 2 * n = (L * n) * η ^ 2 := by ring
      _ ≤ _ := by gcongr
  have cr : ∀ z : Fin k → Fin n → Bool, cross p m σ z = g * ∑ q ∈ I, lap p (z q.1) (z q.2) := fun z => by rw [hg, hI]; rfl
  have zero : ∑ z ∈ lists k n a, cross p m σ z = 0 := by
    simp only [cr]
    rw [← mul_sum, sum_comm, sum_eq_zero, mul_zero]
    intro q hq
    rw [hI] at hq
    exact lap_mean hb ha hn (mem_filter.1 hq).2
  have two : ∑ z ∈ lists k n a, cross p m σ z ^ 2 ≤ (n.choose a : ℝ) ^ k * (8 * k ^ 4 / (L ^ 2 * η ^ 4) / n) := by
    have h1 : ∀ z : Fin k → Fin n → Bool, cross p m σ z ^ 2 ≤ g ^ 2 * (k ^ 2 * ∑ q ∈ I, lap p (z q.1) (z q.2) ^ 2) := by
      intro z
      rw [cr, mul_pow]
      gcongr
      exact sq_sum_le_card_mul_sum_sq.trans (by gcongr)
    calc _ ≤ ∑ z ∈ lists k n a, g ^ 2 * (k ^ 2 * ∑ q ∈ I, lap p (z q.1) (z q.2) ^ 2) := sum_le_sum fun z _ => h1 z
      _ = g ^ 2 * (k ^ 2 * ∑ q ∈ I, ∑ z ∈ lists k n a, lap p (z q.1) (z q.2) ^ 2) := by
          rw [← mul_sum, ← mul_sum, sum_comm]
      _ ≤ g ^ 2 * (k ^ 2 * ∑ _q ∈ I, 2 * n * (n.choose a : ℝ) ^ k) := by
          gcongr with q hq
          rw [hI] at hq
          exact lap_second hb p0.le (by linarith) ha hn (mem_filter.1 hq).2
      _ ≤ (2 / (L * η ^ 2) / n) ^ 2 * (k ^ 2 * (k ^ 2 * (2 * n * (n.choose a : ℝ) ^ k))) := by
          rw [sum_const, nsmul_eq_mul]; gcongr
      _ = _ := by field_simp; ring
  have cnt : ∑ _z ∈ lists k n a, (1 : ℝ) = (n.choose a : ℝ) ^ k := by
    rw [sum_const, card_lists, nsmul_eq_mul, mul_one]; push_cast; rfl
  constructor
  · calc _ = ∑ z ∈ lists k n a, (1 - cross p m σ z) := by rw [sum_sub_distrib, zero, cnt, sub_zero]
      _ ≤ _ := sum_le_sum fun z _ => by linarith [Real.add_one_le_exp (-cross p m σ z)]
  · have bd : ∀ z ∈ lists k n a, -cross p m σ z ≤ 2 * k / L := by
      intro z hz
      have hz := Fintype.mem_piFinset.1 hz
      have h1 : 0 ≤ ∑ q ∈ eqs σ ×ˢ eqs σ, lap p (z q.1) (z q.2) := by
        have : ∑ q ∈ eqs σ ×ˢ eqs σ, lap p (z q.1) (z q.2) = ∑ j, (∑ i ∈ eqs σ, bit p (z i j)) ^ 2 := by
          have h2 : ∀ j, (∑ i ∈ eqs σ, bit p (z i j)) ^ 2 = ∑ q ∈ eqs σ ×ˢ eqs σ, bit p (z q.1 j) * bit p (z q.2 j) := by
            intro j; rw [sq, sum_mul_sum, ← sum_product']
          simp only [h2, lap]
          exact sum_comm
        rw [this]; positivity
      have h2 : ∑ q ∈ (eqs σ ×ˢ eqs σ) with q.1 = q.2, lap p (z q.1) (z q.2) = #(eqs σ) * (n * (p * (1 - p))) := by
        have : ∑ q ∈ (eqs σ ×ˢ eqs σ) with q.1 = q.2, lap p (z q.1) (z q.2) = ∑ i ∈ eqs σ, lap p (z i) (z i) := by
          refine sum_bij' (fun q _ => q.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
          · intro q hq; exact (mem_product.1 (mem_filter.1 hq).1).1
          · intro i hi; exact mem_filter.2 ⟨mem_product.2 ⟨hi, hi⟩, rfl⟩
          · intro q hq; exact Prod.ext rfl (mem_filter.1 hq).2
          · intro i _; rfl
          · intro q hq; rw [(mem_filter.1 hq).2]
        rw [this, sum_congr rfl fun i _ => lap_self ha (hz i), sum_const, nsmul_eq_mul]
      rw [← sum_filter_add_sum_filter_not (eqs σ ×ˢ eqs σ) (fun q => q.1 = q.2), h2] at h1
      have cE : (#(eqs σ) : ℝ) ≤ k := by
        have := card_le_univ (eqs σ); rw [Fintype.card_fin] at this; exact_mod_cast this
      have h3 : -(∑ q ∈ (eqs σ ×ˢ eqs σ) with q.1 ≠ q.2, lap p (z q.1) (z q.2)) ≤ k * (n * (p * (1 - p))) := by
        have : #(eqs σ) * (n * (p * (1 - p))) ≤ k * (n * (p * (1 - p))) := by gcongr
        have h1' : 0 ≤ #(eqs σ) * (n * (p * (1 - p))) + ∑ q ∈ (eqs σ ×ˢ eqs σ) with q.1 ≠ q.2, lap p (z q.1) (z q.2) := h1
        linarith
      unfold cross
      rw [← mul_neg]
      calc _ ≤ 2 / (m * (p * (1 - p))) * (k * (n * (p * (1 - p)))) := by gcongr
        _ = 2 * k * (n / m) := by field_simp
        _ ≤ 2 * k * (1 / L) := by
            have : (n : ℝ) / m ≤ 1 / L := by rw [div_le_div_iff₀ m0 hL]; linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    calc _ ≤ ∑ z ∈ lists k n a, (1 + -cross p m σ z + (-cross p m σ z) ^ 2 * Real.exp (2 * k / L)) :=
          sum_le_sum fun z hz => exp_two (bd z hz) (by positivity)
      _ = (n.choose a : ℝ) ^ k + (∑ z ∈ lists k n a, cross p m σ z ^ 2) * Real.exp (2 * k / L) := by
          simp only [neg_sq]
          rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, zero, cnt, sum_mul]; ring
      _ ≤ (n.choose a : ℝ) ^ k + (n.choose a : ℝ) ^ k * (8 * k ^ 4 / (L ^ 2 * η ^ 4) / n) * Real.exp (2 * k / L) := by gcongr
      _ = _ := by ring

/-- The sum of the main exponents over the signs. -/
lemma sign_sum (k m n : ℕ) (p : ℝ) : ∑ σ ∈ Fintype.piFinset fun _ : Fin k => kinds p,
    Real.exp (((k : ℝ) - 2 * #(eqs σ)) * (n / m)) = lam p m n ^ k := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => kinds p) fun _ b => Real.exp (if b then (n : ℝ) / m else -(n / m))
  have one : ∑ b ∈ kinds p, Real.exp (if b then (n : ℝ) / m else -(n / m)) = lam p m n := by
    unfold kinds lam
    split_ifs with h
    · rw [Fintype.sum_bool]; simp [add_comm]
    · simp
  rw [prod_congr rfl fun _ _ => one, prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Real.exp_sum]
  congr 1
  have h1 : ∑ i, (if σ i then (n : ℝ) / m else -(n / m)) = ∑ i, (n / m - if σ i = false then 2 * ((n : ℝ) / m) else 0) := by
    refine sum_congr rfl fun i _ => ?_
    cases σ i <;> simp; ring
  rw [h1, sum_sub_distrib, ← sum_filter]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold eqs; ring

set_option maxHeartbeats 1000000 in
/-- The probability of one matching of k links. -/
theorem mat_prob (cgm : DenseEnumeration) (k : ℕ) {L η δ : ℝ} (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → L * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ ρ : Fin k × Bool ↪ Fin m,
        (1 - δ) * (lam p m n ^ k / (n.choose a : ℝ) ^ k) ≤ pr m n a c (fun X => Mat (link p X) k ρ) ∧
        pr m n a c (fun X => Mat (link p X) k ρ) ≤ (1 + δ) * (lam p m n ^ k / (n.choose a : ℝ) ^ k) := by
  obtain ⟨e, he⟩ : ∃ e, e = min (δ / 4) (1 / 4) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ δ / 4 := by rw [he]; exact min_le_left _ _
  have e2 : e ≤ 1 / 4 := by rw [he]; exact min_le_right _ _
  obtain ⟨n₁, h1⟩ := few_log cgm (2 * k) hL hη e0
  obtain ⟨n₂, h2⟩ := exists_nat_ge (8 * k ^ 4 / (L ^ 2 * η ^ 4) * Real.exp (2 * k / L) / e)
  refine ⟨max n₁ (max n₂ 2), ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc ρ
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith
    exact_mod_cast this
  have hb : 0 < n.choose a := Nat.choose_pos an
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast hb
  let E : Fin (2 * k) ≃ Fin k × Bool := (Fintype.equivFinOfCardEq (by simp [mul_comm])).symm
  -- one list
  have one : ∀ σ ∈ Fintype.piFinset (fun _ : Fin k => kinds p), ∀ z ∈ lists k n a,
      Real.exp (-e) * (Real.exp (((k : ℝ) - 2 * #(eqs σ)) * (n / m)) * Real.exp (-cross p m σ z)) / (n.choose a : ℝ) ^ (2 * k) ≤
        pr m n a c (fun X => ∀ x, X (ρ x) = fill z σ x) ∧
      pr m n a c (fun X => ∀ x, X (ρ x) = fill z σ x) ≤
        Real.exp e * (Real.exp (((k : ℝ) - 2 * #(eqs σ)) * (n / m)) * Real.exp (-cross p m σ z)) / (n.choose a : ℝ) ^ (2 * k) := by
    intro σ hσ z hz
    have hσ := Fintype.mem_piFinset.1 hσ
    have hz := Fintype.mem_piFinset.1 hz
    have wt : ∀ i, #{j | fill z σ (E i) j = true} = a := by
      intro i
      unfold fill
      cases h : σ (E i).1
      · simpa [flip_false] using (mem_filter.1 (hz (E i).1)).2
      · cases (E i).2
        · simpa [flip_false] using (mem_filter.1 (hz (E i).1)).2
        · have := kinds_true (h ▸ hσ (E i).1)
          have := ones_opposite (by rw [ha, this]) (mem_filter.1 (hz (E i).1)).2
          simpa [MarginPairs.flip] using this
    obtain ⟨-, h3, h4⟩ := h1 m n (by omega) hm hmn p p1 p2 a c ha hc (E.toEmbedding.trans ρ) (fun i => fill z σ (E i)) wt
    have same : pr m n a c (fun X => ∀ i, X ((E.toEmbedding.trans ρ) i) = fill z σ (E i)) =
        pr m n a c (fun X => ∀ x, X (ρ x) = fill z σ x) := by
      congr 1; funext X; exact propext (E.forall_congr_left.trans (by simp))
    rw [same] at h3 h4
    rw [tilt_fill p0 (by linarith) (by exact_mod_cast m0) ha E rfl hσ hz] at h4
    obtain ⟨h5, h6⟩ := abs_le.1 h4
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    constructor
    · rw [div_le_iff₀ (by positivity), mul_comm _ ((n.choose a : ℝ) ^ (2 * k)), ← Real.le_log_iff_exp_le (by positivity)]; linarith
    · rw [le_div_iff₀ (by positivity), mul_comm, ← Real.log_le_iff_le_exp (by positivity)]; linarith
  have K : 8 * k ^ 4 / (L ^ 2 * η ^ 4) * Real.exp (2 * k / L) / n ≤ e := by
    have : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
    have := h2.trans this
    rw [div_le_iff₀ e0] at this
    rw [div_le_iff₀ n0]; linarith
  have cm := fun σ : Fin k → Bool => cross_mean (k := k) (m := m) hη p1 p2 hL hm hb ha (by omega) σ
  have x1 : 1 - δ ≤ Real.exp (-e) := by linarith [Real.add_one_le_exp (-e)]
  have x2 : Real.exp e ≤ 1 + 2 * e := by
    have := Real.exp_bound_div_one_sub_of_interval e0.le (by linarith)
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have x3 : Real.exp e * (1 + e) ≤ 1 + δ := by nlinarith
  have l0 : 0 ≤ lam p m n := by unfold lam; positivity
  rw [mat_split (by omega) ρ, ← sign_sum]
  have bb : (n.choose a : ℝ) ^ (2 * k) = (n.choose a : ℝ) ^ k * (n.choose a : ℝ) ^ k := by rw [two_mul, pow_add]
  constructor
  · rw [sum_div, mul_sum]
    refine sum_le_sum fun σ hσ => ?_
    refine le_trans ?_ (sum_le_sum fun z hz => (one σ hσ z hz).1)
    rw [← sum_div, ← mul_sum, ← mul_sum, bb]
    have := (cm σ).1
    calc _ ≤ Real.exp (-e) * (Real.exp (((k : ℝ) - 2 * #(eqs σ)) * (n / m)) / (n.choose a : ℝ) ^ k) := by gcongr
      _ = Real.exp (-e) * (Real.exp (((k : ℝ) - 2 * #(eqs σ)) * (n / m)) * (n.choose a : ℝ) ^ k) /
          ((n.choose a : ℝ) ^ k * (n.choose a : ℝ) ^ k) := by field_simp
      _ ≤ _ := by gcongr
  · rw [sum_div, mul_sum]
    refine sum_le_sum fun σ hσ => ?_
    refine le_trans (sum_le_sum fun z hz => (one σ hσ z hz).2) ?_
    rw [← sum_div, ← mul_sum, ← mul_sum, bb]
    have := (cm σ).2
    calc _ ≤ Real.exp e * (Real.exp (((k : ℝ) - 2 * #(eqs σ)) * (n / m)) * ((n.choose a : ℝ) ^ k * (1 + e))) /
          ((n.choose a : ℝ) ^ k * (n.choose a : ℝ) ^ k) := by
            gcongr; exact this.trans (by gcongr)
      _ = (Real.exp e * (1 + e)) * (Real.exp (((k : ℝ) - 2 * #(eqs σ)) * (n / m)) / (n.choose a : ℝ) ^ k) := by field_simp
      _ ≤ _ := by gcongr

end MarginMatch
