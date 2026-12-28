module

public import Review.MarginSystemProof.Shift
public import Review.MarginGoodProof.Count

@[expose] public section

/-! # Lemma 5.1 as a comparison with all regular tables -/

noncomputable section
namespace MarginSystem
open MarginGood Finset MarginCost MarginLowRank
open scoped Real Classical

lemma row_total {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (n a : ℕ) :
    (n.choose a : ℝ) * MarginLower.rowWeight p n a ≤ 1 := by
  rw [← card_row n a, ← nsmul_eq_mul, ← sum_const]
  have h := bt_sum (J := Fin n) p
  calc _ = ∑ x ∈ univ.filter (fun x : Fin n → Bool => ∑ j, (x j).toNat = a), bt p x := by
        apply sum_congr rfl
        intro x hx
        unfold bt
        rw [row_bits, (mem_filter.1 hx).2]
    _ ≤ ∑ x : Fin n → Bool, bt p x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => bt_nonneg p0 p1 x
    _ ≤ 1 := by
        refine le_of_eq (Eq.trans ?_ h)
        exact sum_inst fun x => rfl

/-- All regular tables, from Lemma 3.1. -/
lemma regular_lower {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ m n : ℕ, M₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        norma p m n * Real.exp (-(ε * n)) ≤ (#{X : Table m n | Reg a c X} : ℝ) * MarginLower.rowWeight p n a ^ m := by
  obtain ⟨M₀, h⟩ := MarginCost.Answer.regular_cost hη hε
  refine ⟨M₀, fun m n hm hn p p1 p2 a c ha hc => ?_⟩
  have h1 := (h m n hm hn p p1 p2 a c ha hc).1
  have pn : 0 ≤ p := by linarith
  have pm1 : p ≤ 1 := by linarith
  have hcm : c ≤ m := by
    have : (c : ℝ) ≤ m := by rw [hc]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) pm1
    exact_mod_cast this
  have hs : ∑ _j : Fin n, c = a * m := by
    have : (n * c : ℝ) = a * m := by rw [ha, hc]; ring
    simp; exact_mod_cast this
  rw [MarginCost.Answer.prob_count, MarginLower.weight_collapse p _ (fun _ => hcm) hs, MarginLower.count_reg,
    MarginCost.Answer.B_eq p _ _ pn (by linarith)] at h1
  linarith

/-- One system costs g^(1-n) and one prescribed row for every pivot, up to smaller factors. -/
theorem system_count {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M s n : ℕ, M₀ ≤ M → M + s ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * (M + s : ℕ) →
      ∀ {k₁ r : ℕ} {t : Fin r → ℕ} (U : Finset (Fin (M + s))) (P : Fin k₁ ↪ Fin (M + s)), #U = s → k₁ ≤ s →
      (∀ b, P b ∈ U) → ∀ (σ : Fin M ≃ {i // i ∉ U}) (w : Fin k₁ → Fin (M + s) → ZMod 2),
      (∀ b b', w b (P b') = if b = b' then 1 else 0) → ∀ (q : Fin k₁ → ZMod 2) (v : Fin (M + s) → Grp t),
      (∀ b, v (P b) = 0) → ∀ (d : Grp t) (I : Finset (Fin M)) (S : ℝ) (E : (Fin M → Bool) → Prop),
      11 / η * Real.log M ≤ S → Separated I S (fun i => v (σ i)) → Good p E ((M : ℝ) ^ 10)⁻¹ (fun i => v (σ i)) →
      (∀ X ∈ oneSystem (n := n) a c w q v d, ∀ j, E fun i => X (σ i) j) →
      ∀ (Λ : ℕ) (L : (Exposed U P → Fin n → Bool) → Finset (Fin n → ℕ)), (∀ A, #(L A) ≤ Λ) →
      (∀ X ∈ oneSystem (n := n) a c w q v d, (fun j => ∑ i, (X (σ i) j).toNat) ∈ L fun i => X i) →
      gr t ^ n * (#(oneSystem (n := n) a c w q v d) : ℝ) ≤
        #{X : Table (M + s) n | Reg a c X} * (gr t * Λ * MarginLower.rowWeight p n a ^ k₁ *
          (Real.exp (ε * n) * (Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s))) := by
  obtain ⟨M₁, h1⟩ := rest_count hη (half_pos hε)
  obtain ⟨M₂, h2⟩ := regular_lower hη (half_pos hε)
  refine ⟨max (max M₁ M₂) 2, ?_⟩
  intro M s n hM hn p p1 p2 a c ha hc k₁ r t U P cU ks hP σ w hw q v vP d I S E hS sep good hE Λ L cL hL
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  have q0 : 0 < 1 - p := sub_pos.2 p1'
  have g0 := gr_pos (t := t)
  set ω := MarginLower.rowWeight p n a with hω
  have ω0 : 0 < ω := by rw [hω]; unfold MarginLower.rowWeight; positivity
  have R := h1 M n (by omega) (by omega) p p1 p2 r t (fun i => v (σ i)) I S E hS sep good
  set N₁ := norma p M n with hN₁
  have N0 : 0 ≤ N₁ := norma_nonneg _ _ _
  set B := gr t * (Real.exp (ε / 2 * n) * N₁) / (gr t ^ n * ω ^ M) with hB
  have B0 : 0 ≤ B := by positivity
  have cnt := one_system_count (n := n) (a := a) (c := c) (Λ := Λ) U P hP σ w hw q v vP d E hE L cL hL B0 (by
    intro ω' col
    have := R ω' a col
    rw [hB, le_div_iff₀ (by positivity)]
    calc _ = (Fintype.card (Grp t) : ℝ) ^ n * (_ * ω ^ M) := by unfold gr; ring
      _ ≤ _ := this)
  rw [cU] at cnt
  have cw : (n.choose a : ℝ) ^ (s - k₁) * ω ^ (s - k₁) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) (row_total p0.le p1'.le n a)
  have low := h2 (M + s) n (by omega) hn p p1 p2 a c ha hc
  have sh := norma_shift p0 p1' (M := M) (s := s) (n := n) (by omega) (by omega)
  set N₂ := norma p (M + s) n with hN₂
  set Y := Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s with hY
  have Y0 : 0 ≤ Y := by positivity
  set Tt : ℝ := (#{X : Table (M + s) n | Reg a c X} : ℝ) with hT
  have ee : Real.exp (ε / 2 * n) * Real.exp (ε / 2 * n) = Real.exp (ε * n) := by rw [← Real.exp_add]; congr 1; ring
  have low' : N₂ ≤ Tt * ω ^ (M + s) * Real.exp (ε / 2 * n) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at low; exact low
  have e1 : ω ^ (M + s) = ω ^ M * ω ^ (s - k₁) * ω ^ k₁ := by
    rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
  have T0 : 0 ≤ Tt := by positivity
  calc _ ≤ gr t ^ n * ((n.choose a : ℝ) ^ (s - k₁) * (Λ * B)) := by gcongr
    _ = (n.choose a : ℝ) ^ (s - k₁) * (gr t * Λ * Real.exp (ε / 2 * n)) * N₁ / ω ^ M := by
        rw [hB]; field_simp
    _ ≤ (n.choose a : ℝ) ^ (s - k₁) * (gr t * Λ * Real.exp (ε / 2 * n)) *
          (Y * (Tt * ω ^ (M + s) * Real.exp (ε / 2 * n))) / ω ^ M := by
        gcongr
        exact sh.trans (by gcongr)
    _ = ((n.choose a : ℝ) ^ (s - k₁) * ω ^ (s - k₁)) * (Tt * (gr t * Λ * ω ^ k₁ *
          ((Real.exp (ε / 2 * n) * Real.exp (ε / 2 * n)) * Y))) := by
        rw [e1]; field_simp
    _ ≤ 1 * (Tt * (gr t * Λ * ω ^ k₁ * ((Real.exp (ε / 2 * n) * Real.exp (ε / 2 * n)) * Y))) := by gcongr
    _ = _ := by rw [one_mul, ee]

end MarginSystem
