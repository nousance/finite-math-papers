module

public import Review.SquaresAtomsProof.Split
public import Review.SquaresAtomsProof.Count

@[expose] public section

/-! # Tables with a relation modulo q whose atom is large -/

noncomputable section
namespace SquaresAt
open Finset
open scoped Classical

variable {n q : ℕ}

/-- For v 0 at some position the energy maximum at that anchor is the mean of the weights. -/
lemma term_zero [NeZero q] (κ : ℝ) {v : Fin n → ZMod q} {b : Fin n} (hb : v b = 0) : term κ v b = WW κ v / q := by
  unfold term WW om en energy
  simp only [hb, sub_zero]; ring

/-- The arrays that the greedy choice describes: normalized to be 0 at a maximizing anchor. -/
theorem greedy_T [NeZero q] {κ L D A B : ℝ} (hκ : 0 < κ) (h1 : 15 / L ^ 4 ≤ κ / 2) (h2 : 10 * L ≤ Real.exp (κ * L / 2)) (h3 : 100 ≤ L)
    (h4 : 20 * L ^ 3 < D) (n0 : 0 < n) {v : Fin n → ZMod q} (spread : ∀ P : ℕ, P.Prime → P ∣ q → ∀ c : ZMod q, D ≤ #{i | ¬ P ∣ (v i - c).val})
    (hT2 : 2 / q < T κ v) (hA : 0 < A) (hT : Real.exp (-(2 * A)) < T κ v) (hB : 0 < B) (hAB : ((⌈20 * A⌉₊ : ℕ) : ℝ) * L ^ 5 ≤ B) :
    ∃ b, ∃ I : Finset (Fin n), (#(I ∪ badpos I fun i => v i - v b) : ℝ) ≤ ⌈20 * A⌉₊ + B ∧ L / 40 * T κ v ≤ ret I fun i => v i - v b := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨b, hb⟩ : ∃ b, term κ v b = T κ v := exists_eq_ciSup_of_finite
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ZMod q, w = fun i => v i - v b := ⟨_, rfl⟩
  have e : WW κ w / q = T κ v := by
    rw [← term_zero κ (v := w) (b := b) (by rw [hw]; simp), ← hb, hw]
    simp only [sub_eq_add_neg]
    exact term_translate κ v (-v b) b
  obtain ⟨I, i1, i2, i3⟩ := greedy hκ h1 h2 h3 h4 (v := w) (fun P hP hq => by rw [hw]; exact spread P hP hq (v b)) (by
      rw [← e, div_lt_div_iff_of_pos_right q0] at hT2; exact hT2) hA (by rw [e]; exact hT) hB hAB
  rw [e] at i2
  refine ⟨b, I, ?_, by rw [← hw]; exact i2⟩
  rw [← hw]
  have c : (#(I ∪ badpos I w) : ℝ) ≤ #I + #(badpos I w) := by exact_mod_cast card_union_le _ _
  have : (#I : ℝ) ≤ ⌈20 * A⌉₊ := by exact_mod_cast i1
  linarith

/-- The weight of the tables with prescribed margins that have a relation in 𝒜 modulo q with a constant image. The first
M columns pay for the relation and the last M' for the row sums. -/
theorem anti_finite [NeZero q] {M M' m d : ℕ} (hn : n = M + M') (n0 : 0 < n) {η p L τ U : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hL : 40 ≤ L) (hτ : 0 ≤ τ) (e : Fin n → ℕ) (U0 : 0 ≤ U)
    (hU : ∀ e' : Fin n → ℕ, ∑ y : Fin M' → Fin n → Bool, (if (∀ k, #{i | y k i = true} = d) ∧ ∀ i, #{k | y k i = true} = e' i then ∏ k, wt p (y k) else 0) ≤ U)
    (𝒜 : Finset (Fin n → ZMod q))
    (h : ∀ v ∈ 𝒜, ∃ I : Finset (Fin n), #(I ∪ badpos I v) ≤ m ∧ L / 40 * T (η / 8) v ≤ ret I v ∧ Real.exp (-τ) ≤ T (η / 8) v) :
    ∑ c : Fin (M + M') → Fin n → Bool, (if (∀ k, #{i | c k i = true} = d) ∧ (∀ i, #{k | c k i = true} = e i) ∧
        ∃ v ∈ 𝒜, ∃ t, ∀ k, ∑ i, (if c k i then v i else 0) = t then ∏ k, wt p (c k) else 0) ≤
      q * ((40 / η / Real.sqrt n) ^ M * U * (4 ^ n * (q ^ m * (2 ^ n * (40 / L) ^ M * Real.exp (τ * M'))))) := by
  have p0 : 0 ≤ p := by linarith
  have p3 : p ≤ 1 := by linarith
  have w0 : ∀ c : Fin (M + M') → Fin n → Bool, 0 ≤ ∏ k, wt p (c k) := fun c => prod_nonneg fun k _ => wt_nonneg p0 p3 _
  let G : (Fin n → ZMod q) → ZMod q → (Fin (M + M') → Fin n → Bool) → ℝ := fun v t c =>
    if (∀ k, #{i | c k i = true} = d) ∧ (∀ i, #{k | c k i = true} = e i) ∧ ∀ k, ∑ i, (if c k i then v i else 0) = t then ∏ k, wt p (c k) else 0
  have G0 : ∀ v t c, 0 ≤ G v t c := fun v t c => by simp only [G]; split_ifs; exacts [w0 c, le_rfl]
  have pt : ∀ c : Fin (M + M') → Fin n → Bool, (if (∀ k, #{i | c k i = true} = d) ∧ (∀ i, #{k | c k i = true} = e i) ∧
        ∃ v ∈ 𝒜, ∃ t, ∀ k, ∑ i, (if c k i then v i else 0) = t then ∏ k, wt p (c k) else 0) ≤ ∑ v ∈ 𝒜, ∑ t, G v t c := by
    intro c
    split_ifs with hc
    · obtain ⟨c1, c2, v, hv, t, ht⟩ := hc
      calc _ = G v t c := (ite_eq_left ⟨c1, c2, ht⟩).symm
        _ ≤ ∑ t, G v t c := single_le_sum (f := fun t => G v t c) (fun t _ => G0 v t c) (mem_univ t)
        _ ≤ _ := single_le_sum (f := fun v => ∑ t, G v t c) (fun v _ => sum_nonneg fun t _ => G0 v t c) hv
    · exact sum_nonneg fun v _ => sum_nonneg fun t _ => G0 v t c
  have T0 : ∀ v : Fin n → ZMod q, 0 ≤ T (η / 8) v := fun v => le_trans (by unfold term; positivity) (term_le (η / 8) v ⟨0, n0⟩)
  have wc := weighted_count (κ := η / 8) hL hτ (M := M) (by omega) 𝒜 h
  rw [show n - M = M' by omega] at wc
  calc _ ≤ ∑ c : Fin (M + M') → Fin n → Bool, ∑ v ∈ 𝒜, ∑ t, G v t c := sum_le_sum fun c _ => pt c
    _ = ∑ v ∈ 𝒜, ∑ t, ∑ c, G v t c := by
        rw [sum_comm]; exact sum_congr rfl fun v _ => sum_comm
    _ ≤ ∑ v ∈ 𝒜, ∑ _t : ZMod q, (40 / η / Real.sqrt n * T (η / 8) v) ^ M * U :=
        sum_le_sum fun v _ => sum_le_sum fun t _ => split_bound p0 p3 v t e (atomw_le n0 hη hη1 p1 p2 v t d) U0 hU
    _ = q * ((40 / η / Real.sqrt n) ^ M * U * ∑ v ∈ 𝒜, T (η / 8) v ^ M) := by
        simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_pow, mul_sum]
        exact sum_congr rfl fun v _ => by ring
    _ ≤ _ := by gcongr

end SquaresAt
