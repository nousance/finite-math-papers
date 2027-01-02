module

public import Review.DiagonalFixedProof.Abs

@[expose] public section

/-! # The mean of the deviation on one matching, from the estimate for prescribed rows -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalFixed
open Finset
open FiniteMath.Verification.DiagonalIdentities
open DiagonalLog
open MarginMatch (av kinds fill lists words Mat link lap bit flip_false kinds_true kinds_false Linked)
open MarginPairs (ind DenseEnumeration)
open scoped Classical

/-- The centered row U = u - δ. -/
def centered {n : ℕ} (d : ℕ) (u : Fin n → Bool) (j : Fin n) : ℝ := (if u j then 1 else 0) - density n d

/-- The conclusion of Lemma 6.1, display (prescribed). -/
def GivenRows : Prop := ∀ (h : ℕ) (lam η ε : ℝ), 0 < lam → 0 < η → 0 < ε →
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ d e : ℕ, m * d = n * e →
      η ≤ density n d → density n d ≤ 1 - η →
        ∀ (ρ : Fin h ↪ Fin m) (u : Fin h → Fin n → Bool), (∀ i, #{j | u i j = true} = d) →
          |mean m n d e (fun H => ∀ i, H (ρ i) = u i) (R d) / mean m n d e (fun _ => True) (R d) -
            (1 + 1 / (4 * density n d ^ 4 * n ^ 4) *
              ∑ i, ∑ j with j ≠ i, (∑ l, centered d (u i) l * centered d (u j) l) ^ 2)| ≤ ε / n ^ 2

section split
variable {m n a c k : ℕ} {p : ℝ}

theorem ind_split (hn : 0 < n) (ρ : Fin k × Bool ↪ Fin m) {X : Fin m → Fin n → Bool} (hX : Regular a c X) :
    ind (Mat (link p X) k ρ) = ∑ q ∈ (Fintype.piFinset fun _ : Fin k => kinds p) ×ˢ lists k n a,
      ind (∀ x, X (ρ x) = fill q.2 q.1 x) := by
  let f : (Fin k → Bool) × (Fin k → Fin n → Bool) :=
    (fun i => decide (X (ρ (i, true)) ≠ X (ρ (i, false))), fun i => X (ρ (i, false)))
  have lk : Mat (link p X) k ρ → ∀ i, f.1 i ∈ kinds p ∧
      X (ρ (i, true)) = MarginPairs.flip (f.1 i) (X (ρ (i, false))) := by
    intro h i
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
  have back : ∀ q ∈ (Fintype.piFinset fun _ : Fin k => kinds p) ×ˢ lists k n a, (∀ x, X (ρ x) = fill q.2 q.1 x) →
      Mat (link p X) k ρ ∧ q = f := by
    intro q hq h2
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
    refine ⟨fun i => ?_, (Prod.ext (funext e3) (funext e1)).symm⟩
    show Linked p X _ _
    cases h : q.1 i
    · left; rw [e1, e2, h, flip_false]
    · right
      refine ⟨kinds_true (h ▸ q1 i), fun j => ?_⟩
      rw [e1, e2, h]; unfold MarginPairs.flip; cases q.2 i j <;> rfl
  by_cases h : Mat (link p X) k ρ
  · rw [MarginPairs.ind_pos h, sum_eq_single f]
    · refine (MarginPairs.ind_pos ?_).symm
      rintro ⟨i, b⟩
      cases b
      · simp [fill, flip_false, f]
      · have := (lk h i).2
        simpa [fill, f] using this
    · intro q hq ne
      exact MarginPairs.ind_neg fun h' => ne (back q hq h').2
    · intro h'
      exact absurd (mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => (lk h i).1,
        Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, hX.1 _⟩⟩) h'
  · rw [MarginPairs.ind_neg h]
    exact (sum_eq_zero fun q hq => MarginPairs.ind_neg fun h' => h (back q hq h').1).symm

theorem av_congr {d e : ℕ} {f g : (Fin m → Fin n → Bool) → ℝ} (h : ∀ X, Regular d e X → f X = g X) : av m n d e f = av m n d e g :=
  le_antisymm (MarginMatch.av_mono fun X hX => (h X hX).le) (MarginMatch.av_mono fun X hX => (h X hX).ge)

theorem fill_ones (ha : (a : ℝ) = p * n) {σ : Fin k → Bool} (hσ : ∀ i, σ i ∈ kinds p) {z : Fin k → Fin n → Bool}
    (hz : ∀ i, z i ∈ words n a) (x : Fin k × Bool) : #{j | fill z σ x j = true} = a := by
  unfold fill
  cases h : σ x.1
  · simpa [flip_false] using (mem_filter.1 (hz x.1)).2
  · cases x.2
    · simpa [flip_false] using (mem_filter.1 (hz x.1)).2
    · have := kinds_true (h ▸ hσ x.1)
      have := MarginPairs.ones_opposite (by rw [ha, this]) (mem_filter.1 (hz x.1)).2
      simpa [MarginPairs.flip] using this

theorem fill_bit {σ : Fin k → Bool} (hσ : ∀ i, σ i ∈ kinds p) (z : Fin k → Fin n → Bool) (x : Fin k × Bool) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ j, bit p (fill z σ x j) = s * bit p (z x.1 j) := by
  unfold fill
  cases h : σ x.1
  · exact ⟨1, by norm_num, fun j => by simp [flip_false]⟩
  · cases x.2
    · exact ⟨1, by norm_num, fun j => by simp [flip_false]⟩
    · have := kinds_true (h ▸ hσ x.1)
      refine ⟨-1, by norm_num, fun j => ?_⟩
      unfold bit MarginPairs.flip
      rw [this]; cases z x.1 j <;> norm_num

theorem fill_lap {σ : Fin k → Bool} (hσ : ∀ i, σ i ∈ kinds p) (z : Fin k → Fin n → Bool) (x y : Fin k × Bool) :
    lap p (fill z σ x) (fill z σ y) ^ 2 = lap p (z x.1) (z y.1) ^ 2 := by
  obtain ⟨s, s1, hs⟩ := fill_bit hσ z x
  obtain ⟨t, t1, ht⟩ := fill_bit hσ z y
  have : lap p (fill z σ x) (fill z σ y) = s * t * lap p (z x.1) (z y.1) := by
    unfold lap; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; rw [hs, ht]; ring
  rw [this, mul_pow, mul_pow, s1, t1]; ring

/-- The overlaps of different pairs. -/
def between (p : ℝ) (z : Fin k → Fin n → Bool) : ℝ := ∑ i, ∑ i' with i' ≠ i, lap p (z i) (z i') ^ 2

/-- The sum of the squared inner products of 2k rows that form k links. -/
theorem fill_sum (ha : (a : ℝ) = p * n) {σ : Fin k → Bool} (hσ : ∀ i, σ i ∈ kinds p) {z : Fin k → Fin n → Bool}
    (hz : ∀ i, z i ∈ words n a) :
    ∑ x, ∑ y with y ≠ x, lap p (fill z σ x) (fill z σ y) ^ 2 = 2 * k * (n * (p * (1 - p))) ^ 2 + 4 * between p z := by
  have h1 : ∀ x : Fin k × Bool, ∑ y with y ≠ x, lap p (fill z σ x) (fill z σ y) ^ 2 =
      (n * (p * (1 - p))) ^ 2 + 2 * ∑ i' with i' ≠ x.1, lap p (z x.1) (z i') ^ 2 := by
    intro x
    simp only [fill_lap hσ]
    have t1 := sum_filter_add_sum_filter_not (univ : Finset (Fin k × Bool)) (fun y => y ≠ x) fun y => lap p (z x.1) (z y.1) ^ 2
    have t2 := sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun i' => i' ≠ x.1) fun i' => lap p (z x.1) (z i') ^ 2
    have t3 : ∑ y : Fin k × Bool, lap p (z x.1) (z y.1) ^ 2 = 2 * ∑ i', lap p (z x.1) (z i') ^ 2 := by
      rw [Fintype.sum_prod_type, mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]; ring
    have t4 : ∑ y : Fin k × Bool with ¬ y ≠ x, lap p (z x.1) (z y.1) ^ 2 = (n * (p * (1 - p))) ^ 2 := by
      have : (univ.filter fun y : Fin k × Bool => ¬ y ≠ x) = {x} := by ext y; simp
      rw [this, sum_singleton, MarginMatch.lap_self ha (hz _)]
    have t5 : ∑ i' : Fin k with ¬ i' ≠ x.1, lap p (z x.1) (z i') ^ 2 = (n * (p * (1 - p))) ^ 2 := by
      have : (univ.filter fun y : Fin k => ¬ y ≠ x.1) = {x.1} := by ext y; simp
      rw [this, sum_singleton, MarginMatch.lap_self ha (hz _)]
    linarith
  rw [sum_congr rfl fun x _ => h1 x, sum_add_distrib, sum_const, ← mul_sum, card_univ, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  unfold between
  rw [show ∀ g : Fin k → ℝ, ∑ i, (g i + g i) = 2 * ∑ i, g i from fun g => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  push_cast; ring

end split

theorem density_eq {n a : ℕ} {p : ℝ} (hn : 0 < n) (ha : (a : ℝ) = p * n) : density n a = p := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [density, ha]; field_simp

set_option maxHeartbeats 1000000 in
/-- The mean of the deviation on one matching. -/
theorem one_matching (cgm : DenseEnumeration) (gr : GivenRows) (k : ℕ) {L η ε : ℝ} (hL : 0 < L) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → L * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ ρ : Fin k × Bool ↪ Fin m,
        |av m n a c (fun X => dev c X a * ind (Mat (link p X) k ρ)) -
          k * ((1 - p) / p) ^ 2 / (2 * n ^ 2) * pr m n a c (fun X => Mat (link p X) k ρ)| ≤
          ε / n ^ 2 * pr m n a c (fun X => Mat (link p X) k ρ) := by
  obtain ⟨n₁, h1⟩ := gr (2 * k) L η (ε / 2) hL hη (by positivity)
  obtain ⟨n₂, h2⟩ := MarginPairs.few_log cgm (2 * k) hL hη one_pos
  obtain ⟨C, C0, n₃, h3⟩ := MarginPairs.few_upper cgm (2 * k) hL hη
  obtain ⟨n₄, h4⟩ := MarginMatch.mat_prob cgm k hL hη (show (0 : ℝ) < 1 / 2 by norm_num)
  set c1 := 1 / 2 * Real.exp (-(1 / L)) ^ k with hc1
  have c10 : 0 < c1 := by positivity
  set K := (2 : ℝ) ^ k * C * (2 * k ^ 2) / (η ^ 4 * c1) with hK
  have K0 : 0 ≤ K := by positivity
  obtain ⟨n₅, h5⟩ := exists_nat_ge (K / (ε / 2))
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ 2)))), ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc ρ
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have hn2 : 2 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith
    exact_mod_cast this
  have hb : 0 < n.choose a := Nat.choose_pos an
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast hb
  set b : ℝ := (n.choose a : ℝ) with hbd
  have dp : density n a = p := density_eq (by omega) ha
  have mc : m * a = n * c := by
    have : (m : ℝ) * a = n * c := by rw [ha, hc]; ring
    exact_mod_cast this
  let E : Fin (2 * k) ≃ Fin k × Bool := (Fintype.equivFinOfCardEq (by simp [mul_comm])).symm
  set S := (Fintype.piFinset fun _ : Fin k => kinds p) ×ˢ lists k n a with hS
  let ev : (Fin k → Bool) × (Fin k → Fin n → Bool) → (Fin m → Fin n → Bool) → Prop := fun q X => ∀ x, X (ρ x) = fill q.2 q.1 x
  let ev' : (Fin k → Bool) × (Fin k → Fin n → Bool) → (Fin m → Fin n → Bool) → Prop := fun q X =>
    ∀ i, X ((E.toEmbedding.trans ρ) i) = fill q.2 q.1 (E i)
  have same : ∀ q, ev' q = ev q := by
    intro q; funext X; exact propext (E.forall_congr_left.trans (by simp [ev]))
  have one : ∀ q ∈ S, |av m n a c (fun X => dev c X a * ind (ev q X)) - k * ((1 - p) / p) ^ 2 / (2 * n ^ 2) * pr m n a c (ev q)| ≤
      ε / 2 / n ^ 2 * pr m n a c (ev q) + C / b ^ (2 * k) / (η ^ 4 * n ^ 4) * between p q.2 := by
    intro q hq
    obtain ⟨hσ, hz⟩ := mem_product.1 hq
    have hσ := Fintype.mem_piFinset.1 hσ
    have hz := Fintype.mem_piFinset.1 hz
    have wt : ∀ i, #{j | fill q.2 q.1 (E i) j = true} = a := fun i => fill_ones ha hσ hz _
    have g1 := h1 m n (by omega) hm hmn a c mc (by rw [dp]; exact p1) (by rw [dp]; exact p2) (E.toEmbedding.trans ρ)
      (fun i => fill q.2 q.1 (E i)) wt
    obtain ⟨-, g2, -⟩ := h2 m n (by omega) hm hmn p p1 p2 a c ha hc (E.toEmbedding.trans ρ) (fun i => fill q.2 q.1 (E i)) wt
    have g3 := h3 m n (by omega) hm hmn p p1 p2 a c ha hc (E.toEmbedding.trans ρ) (fun x => ∀ i, x i = fill q.2 q.1 (E i))
    have g2 : 0 < pr m n a c (ev' q) := g2
    have g3 : pr m n a c (ev' q) ≤ C / b ^ (2 * k) := by
      refine le_trans g3 ?_
      have : #{x : Fin (2 * k) → Fin n → Bool | (∀ i, #{j | x i j = true} = a) ∧ ∀ i, x i = fill q.2 q.1 (E i)} ≤ 1 := by
        refine card_le_one.2 fun x hx y hy => ?_
        funext i; rw [(mem_filter.1 hx).2.2 i, (mem_filter.1 hy).2.2 i]
      have : (#{x : Fin (2 * k) → Fin n → Bool | (∀ i, #{j | x i j = true} = a) ∧ ∀ i, x i = fill q.2 q.1 (E i)} : ℝ) ≤ 1 := by
        exact_mod_cast this
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_of_le_one_right C0.le ?_
      convert this
    have g1 : |mean m n a c (ev' q) (R a) / mu m n a c - (1 + 1 / (4 * density n a ^ 4 * n ^ 4) *
        ∑ i, ∑ j with j ≠ i, (∑ l, centered a (fill q.2 q.1 (E i)) l * centered a (fill q.2 q.1 (E j)) l) ^ 2)| ≤ ε / 2 / n ^ 2 := g1
    rw [same] at g1 g2 g3
    have tot : ∑ i, ∑ j with j ≠ i, (∑ l, centered a (fill q.2 q.1 (E i)) l * centered a (fill q.2 q.1 (E j)) l) ^ 2 =
        2 * k * (n * (p * (1 - p))) ^ 2 + 4 * between p q.2 := by
      rw [← fill_sum ha hσ hz, ← E.sum_comp]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_filter, sum_filter, ← E.sum_comp]
      refine sum_congr rfl fun j _ => ?_
      have : (E j ≠ E i) ↔ j ≠ i := E.injective.ne_iff
      simp only [this]
      split_ifs
      · congr 1
        unfold lap; refine sum_congr rfl fun l _ => ?_
        unfold centered bit; rw [dp]
        cases fill q.2 q.1 (E i) l <;> cases fill q.2 q.1 (E j) l <;> simp
      · rfl
    rw [tot, dp] at g1
    have f0 : (0 : ℝ) < #(fam m n a c (ev q)) :=
      (fam_pos (L := -Real.log (pr m n a c (ev q))) (by rw [neg_neg, Real.exp_log g2])).1
    have md : mean m n a c (ev q) (fun X => dev c X a) = mean m n a c (ev q) (R a) / mu m n a c - 1 := by
      have := mean_lin f0 (R a) (fun _ => 0) (1 / mu m n a c) 0 (-1)
      simp only [mul_zero, add_zero] at this
      rw [zero_mul, add_zero] at this
      calc _ = mean m n a c (ev q) (fun H => 1 / mu m n a c * R a H + -1) := by
            congr 1; funext H; rw [dev]; ring
        _ = _ := by rw [this]; ring
    rw [av_mean f0 (fun X => dev c X a), md]
    set P := pr m n a c (ev q)
    set Mn := mean m n a c (ev q) (R a) / mu m n a c
    have B0 : 0 ≤ between p q.2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have e1 : P * (Mn - 1) - k * ((1 - p) / p) ^ 2 / (2 * n ^ 2) * P =
        P * (Mn - (1 + 1 / (4 * p ^ 4 * n ^ 4) * (2 * k * (n * (p * (1 - p))) ^ 2 + 4 * between p q.2))) +
          P * (between p q.2 / (p ^ 4 * n ^ 4)) := by
      field_simp; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos g2, mul_comm]; gcongr
    · rw [abs_of_nonneg (by positivity)]
      calc _ ≤ C / b ^ (2 * k) * (between p q.2 / (η ^ 4 * n ^ 4)) := by gcongr
        _ = _ := by ring
  have split1 : av m n a c (fun X => dev c X a * ind (Mat (link p X) k ρ)) = ∑ q ∈ S, av m n a c (fun X => dev c X a * ind (ev q X)) := by
    rw [← MarginMatch.av_sum]
    exact av_congr fun X hX => by rw [ind_split (by omega) ρ hX, mul_sum]
  have split2 : pr m n a c (fun X => Mat (link p X) k ρ) = ∑ q ∈ S, pr m n a c (ev q) := by
    have : ∀ F : (Fin m → Fin n → Bool) → Prop, pr m n a c F = av m n a c fun X => ind (F X) := fun F => MarginMatch.pr_av F
    simp only [this]
    rw [← MarginMatch.av_sum]
    exact av_congr fun X hX => by rw [ind_split (by omega) ρ hX]
  have low := (h4 m n (by omega) hm hmn p p1 p2 a c ha hc ρ).1
  have low : c1 / b ^ k ≤ pr m n a c (fun X => Mat (link p X) k ρ) := by
    refine le_trans ?_ low
    have := MarginMatch.lam_low (p := p) hL (by omega) hm
    calc c1 / b ^ k = (1 - 1 / 2) * (Real.exp (-(1 / L)) ^ k / b ^ k) := by rw [hc1]; ring
      _ ≤ _ := by gcongr
  have bet : ∑ q ∈ S, between p q.2 ≤ 2 ^ k * (2 * k ^ 2 * n * b ^ k) := by
    rw [hS, sum_product]
    have inner : ∑ z ∈ lists k n a, between p z ≤ 2 * k ^ 2 * n * b ^ k := by
      unfold between
      rw [sum_comm]
      have : ∀ i : Fin k, ∑ z ∈ lists k n a, ∑ i' with i' ≠ i, lap p (z i) (z i') ^ 2 ≤ k * (2 * n * b ^ k) := by
        intro i
        rw [sum_comm]
        refine (sum_le_sum fun i' hi => MarginMatch.lap_second hb p0.le (by linarith) ha hn2 (mem_filter.1 hi).2.symm).trans ?_
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact (card_le_univ _).trans (by simp)
      refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    show ∑ x ∈ Fintype.piFinset fun _ : Fin k => kinds p, ∑ z ∈ lists k n a, between p z ≤ _
    rw [sum_const, nsmul_eq_mul]
    have cS : (#(Fintype.piFinset fun _ : Fin k => kinds p) : ℝ) ≤ 2 ^ k := by
      have : #(Fintype.piFinset fun _ : Fin k => kinds p) ≤ 2 ^ k := (card_le_univ _).trans (by simp)
      exact_mod_cast this
    have : 0 ≤ ∑ z ∈ lists k n a, between p z := sum_nonneg fun z _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  rw [split1, split2, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← split2]
  have Kn : K / n ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)] at h5
    rw [div_le_iff₀ n0]
    have : (n₅ : ℝ) ≤ n := by exact_mod_cast (by omega : n₅ ≤ n)
    nlinarith
  have last : C / b ^ (2 * k) / (η ^ 4 * n ^ 4) * ∑ q ∈ S, between p q.2 ≤ ε / 2 / n ^ 2 * pr m n a c (fun X => Mat (link p X) k ρ) := by
    calc _ ≤ C / b ^ (2 * k) / (η ^ 4 * n ^ 4) * (2 ^ k * (2 * k ^ 2 * n * b ^ k)) := by gcongr
      _ = K / n * (1 / n ^ 2) * (c1 / b ^ k) := by
          rw [hK, two_mul k, pow_add]; field_simp
      _ ≤ (ε / 2) * (1 / n ^ 2) * (c1 / b ^ k) := by
          gcongr
      _ ≤ (ε / 2) * (1 / n ^ 2) * pr m n a c (fun X => Mat (link p X) k ρ) := by gcongr
      _ = _ := by ring
  calc _ ≤ ε / 2 / n ^ 2 * pr m n a c (fun X => Mat (link p X) k ρ) + ε / 2 / n ^ 2 * pr m n a c (fun X => Mat (link p X) k ρ) :=
        add_le_add le_rfl last
    _ = _ := by ring

end DiagonalFixed
