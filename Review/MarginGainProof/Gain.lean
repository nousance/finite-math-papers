module

public import Review.MarginGainProof.PieceBound
public import Review.MarginGoodProof.SmallK

@[expose] public section

/-! # The strict saving on long relations

Lemma 14.2, first step: outside a set of tables with an extra factor exp(-cn) either all k
parity relations are short, or the table is a square and none of them is. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood
open scoped Classical

/-- There are k independent parity relations on a set of at most kW rows. -/
def ShortRel {m n : ℕ} (k W : ℕ) (X : Table m n) : Prop :=
  ∃ (U : Finset (Fin m)) (P : Fin k ↪ Fin m) (w : Fin k → Fin m → ZMod 2) (q : Fin k → ZMod 2),
    #U ≤ k * W ∧ (∀ b, P b ∈ U) ∧ (∀ b b', w b (P b') = if b = b' then 1 else 0) ∧
      (∀ b, ∀ i ∉ U, w b i = 0) ∧ ∀ b j, ∑ i, (if X i j then w b i else 0) = q b

/-- There are k independent relations over O all of whose combinations have both parities more
than W - k times. -/
def LongRel {m n : ℕ} (k W : ℕ) (X : Table m n) : Prop :=
  ∃ (i₀ : Fin m) (ι : Fin k ↪ Fin m) (V : Fin m → Fin k → OddQ), (∀ l, ι l ≠ i₀) ∧
    (∀ l, V i₀ l = 0 ∧ ∀ l', V (ι l') l = if l' = l then 1 else 0) ∧
      (∀ l, ∃ q, ∀ j, ∑ i, (if X i j then V i l else 0) = q) ∧
        ∀ z : Fin k → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W < #{i | ∑ l, par (V i l) * z l = u} + k

theorem piece_general {η δ ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∃ C₁ > (0 : ℝ), ∃ θ > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ m M s n k k₁ r : ℕ, M + s = m → m₀ ≤ m → m ≤ n → 1 ≤ k → (k : ℝ) ≤ θ * m → k₁ + r = k →
      (s : ℝ) ≤ θ * m → k₁ ≤ s →
      ∀ (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m), (∀ b, P b ∈ U) → #U = s →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ (a c : ℕ), (a : ℝ) = p * n → (c : ℝ) = p * m →
      ∀ (i₀ : Fin m) (ι : Fin r ↪ Fin m), i₀ ∉ U → (∀ l, ι l ∉ U ∧ ι l ≠ i₀) →
      ∀ (w : Fin k₁ → Fin m → ZMod 2), (∀ b b', w b (P b') = if b = b' then 1 else 0) →
      ∀ (q : Fin k₁ → ZMod 2) (W : ℕ), C₁ * rho k m ≤ W → (W : ℝ) ≤ m / 2 →
      ∀ Λ : ℕ, (∀ (σ : Fin M ≃ {i // i ∉ U}) (t : Fin r → ℕ) (v : Fin m → Grp t) (d : Grp t),
        ∃ L : (Exposed U P → Fin n → Bool) → Finset (Fin n → ℕ), (∀ A, #(L A) ≤ Λ) ∧
          ∀ X ∈ oneSystem (n := n) a c w q v d, (fun j => ∑ i, (X (σ i) j).toNat) ∈ L fun i => X i) →
      Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s * Λ ≤ Real.exp (ε * n * k) →
      (#(piece n a c k W U P i₀ ι w q) : ℝ) ≤ (#{X : Table m n | Reg a c X} : ℝ) *
        (Real.exp (-(n * k₁ * Real.binEntropy p) + 7 * ε * n * k) * gain δ (Real.binEntropy p) m n k r) := by
  obtain ⟨C₁, C0, θ, θ0, m₀, H⟩ := piece_bound hη hη1 hδ hδ1 hε
  refine ⟨C₁, C0, θ, θ0, m₀, ?_⟩
  intro m M s n k k₁ r hm
  subst hm
  exact H M s n k k₁ r

lemma entropy_le_log (p : ℝ) : Real.binEntropy p ≤ 7 / 10 := by
  linarith [Real.binEntropy_le_log_two (p := p), Real.log_two_lt_d9]

/-- The arithmetic of the gain. -/
lemma gain_small {η lam δ c₀ H : ℝ} {m n k k₁ r : ℕ} (hη : 0 < η) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hδ : δ = lam / (8 * (k + 1))) (hc1 : c₀ ≤ 3 / 10) (hc2 : c₀ ≤ η * (lam / 4))
    (h0 : η ≤ H) (h1 : H ≤ 7 / 10) (kr : k₁ + r = k) (r1 : 1 ≤ r) (mn : m ≤ n) (lm : lam * n ≤ m)
    (kn : (k : ℝ) ≤ lam / 2 * n) (alt : m < n ∨ 1 ≤ k₁) :
    Real.exp (-(n * k₁ * H)) * gain δ H m n k r ≤ 2 * Real.exp (-(k * n * H) - c₀ * n) := by
  have krr : (k₁ : ℝ) + r = k := by exact_mod_cast kr
  have r1r : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have k10 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have mnr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have H0 : 0 < H := by linarith
  have k0 : (0 : ℝ) < k + 1 := by positivity
  have δk : δ * (k + 1) = lam / 8 := by rw [hδ]; field_simp
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have δ1 : 2 * δ ≤ 1 := by nlinarith
  have key : (n : ℝ) * (r + lam / 4) ≤ (1 - 2 * δ) * (m * (n - m + k)) := by
    rcases Nat.lt_or_ge m n with h | h
    · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      have e1 : (n : ℝ) * (k + lam / 2) ≤ m * (n - m + k) := by
        have x1 : (0 : ℝ) ≤ m - k := by nlinarith
        have : (m : ℝ) - k ≤ (n - m) * (m - k) := by nlinarith
        nlinarith
      have e2 : (r : ℝ) + lam / 4 ≤ (1 - 2 * δ) * (k + lam / 2) := by nlinarith
      calc _ ≤ n * ((1 - 2 * δ) * (k + lam / 2)) := by gcongr
        _ = (1 - 2 * δ) * (n * (k + lam / 2)) := by ring
        _ ≤ _ := by have : 0 ≤ 1 - 2 * δ := by linarith
                    gcongr
    · have e : m = n := le_antisymm mn h
      have k11 : (1 : ℝ) ≤ k₁ := by exact_mod_cast alt.resolve_left (by omega)
      have e2 : (r : ℝ) + lam / 4 ≤ (1 - 2 * δ) * k := by nlinarith
      rw [e]
      calc _ ≤ n * ((1 - 2 * δ) * k) := by gcongr
        _ = _ := by ring
  unfold gain
  rw [mul_add, ← Real.exp_add, ← Real.exp_add, two_mul (Real.exp (-(k * n * H) - c₀ * n))]
  apply add_le_add
  · apply Real.exp_le_exp.2
    have x1 : (n : ℝ) * r * H ≤ n * r * (7 / 10) := by gcongr
    have x2 : (n : ℝ) * 1 ≤ n * r := by gcongr
    have x3 : c₀ * n ≤ 3 / 10 * n := by gcongr
    have x4 : k * n * H = n * k₁ * H + n * r * H := by rw [← krr]; ring
    linarith
  · apply Real.exp_le_exp.2
    have x1 : n * (r + lam / 4) * H ≤ (1 - 2 * δ) * (m * (n - m + k)) * H := by gcongr
    have x3 : c₀ * n ≤ H * (lam / 4) * n := by gcongr; exact hc2.trans (by gcongr)
    have x4 : k * n * H = n * k₁ * H + n * r * H := by rw [← krr]; ring
    linarith

theorem trichotomy {η lam : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hl : 0 < lam) {k : ℕ} (k1 : 1 ≤ k) :
    ∃ c₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∃ m₀ : ℕ, ∀ m n W : ℕ, m₀ ≤ m → m ≤ n → lam * n ≤ m →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        C * Real.log m ≤ W → (W : ℝ) ≤ α * m / Real.log m →
          (#{X : Table m n | Reg a c X ∧ k ≤ m - (tab ℝ X).rank ∧ ¬ ShortRel k W X ∧
            ¬ (m = n ∧ LongRel k W X)} : ℝ) ≤
            (#{X : Table m n | Reg a c X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₀ * n) := by
  -- constants
  obtain ⟨l, hl'⟩ : ∃ x, x = min lam 1 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl']; positivity
  have l1 : l ≤ 1 := by rw [hl']; exact min_le_right _ _
  have ll : l ≤ lam := by rw [hl']; exact min_le_left _ _
  obtain ⟨c₀, hc₀⟩ : ∃ x, x = min (3 / 10) (η * (l / 4)) := ⟨_, rfl⟩
  have c00 : 0 < c₀ := by rw [hc₀]; positivity
  have c01 : c₀ ≤ 3 / 10 := by rw [hc₀]; exact min_le_left _ _
  have c02 : c₀ ≤ η * (l / 4) := by rw [hc₀]; exact min_le_right _ _
  have k1r : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k0 : (0 : ℝ) < k := by linarith
  obtain ⟨ε, hε'⟩ : ∃ x, x = c₀ / (60 * k) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε']; positivity
  have εk : 60 * ε * k = c₀ := by rw [hε']; field_simp
  obtain ⟨δ, hδ'⟩ : ∃ x, x = l / (8 * (k + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ']; positivity
  have hδ1 : δ < 1 / 2 := by
    rw [hδ', div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨C₀, C00, θ, θ0, m₁, PB⟩ := piece_general hη hη1 hδ hδ1 hε
  obtain ⟨-, -, -, ν₀, ν00, few⟩ := small_entropy hε
  obtain ⟨ν, hν⟩ : ∃ x, x = min ν₀ (min θ (1 / 2)) := ⟨_, rfl⟩
  have ν0 : 0 < ν := by rw [hν]; positivity
  have ν1 : ν ≤ ν₀ := by rw [hν]; exact min_le_left _ _
  have ν2 : ν ≤ θ := by rw [hν]; exact (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨α, α0, m₃, S1⟩ := scale_first hε ν0 (show 0 < C₀ + 1 by linarith) k
  obtain ⟨m₄, hl4⟩ := log_small hε
  obtain ⟨κ, hκ⟩ : ∃ x, x = min (min θ ε) (l / 2) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  refine ⟨c₀ / 2, by positivity, C₀ * (k + 1), by positivity, α, α0, max (max m₁ ⌈k / κ⌉₊) (max m₃ (max m₄ 3)), ?_⟩
  intro m n W hm mn lm p p1 p2 a c ha hc W1 W2
  have m1 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have nr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have n0 : (0 : ℝ) < n := by linarith
  have kκ : (k : ℝ) ≤ κ * m := by
    have : (⌈k / κ⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈k / κ⌉₊ ≤ m)
    have := (Nat.le_ceil (k / κ)).trans this
    rw [div_le_iff₀ κ0] at this; linarith
  have kθ : (k : ℝ) ≤ θ * m := kκ.trans (by gcongr; rw [hκ]; exact (min_le_left _ _).trans (min_le_left _ _))
  have kεn : (k : ℝ) ≤ ε * n := by
    refine kκ.trans (mul_le_mul ?_ nr m0.le hε.le)
    rw [hκ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have kl : (k : ℝ) ≤ l / 2 * n := by
    refine kκ.trans (mul_le_mul ?_ nr m0.le (by positivity))
    rw [hκ]; exact min_le_right _ _
  have ln : Real.log m ≤ ε * n := by
    have := hl4 m (by omega)
    have : ε * m ≤ ε * n := by gcongr
    linarith
  have lg1 : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le m0]; linarith [Real.exp_one_lt_d9]
  obtain ⟨W₀, hW₀⟩ : ∃ x, x = ⌊α * m / Real.log m⌋₊ := ⟨_, rfl⟩
  have WW : W ≤ W₀ := by rw [hW₀]; exact Nat.le_floor W2
  have w1' : C₀ * rho k m ≤ W := by
    refine le_trans ?_ W1
    rw [mul_assoc]
    gcongr
    unfold rho
    have : (k : ℝ) * 1 ≤ k * Real.log m := by gcongr
    linarith
  obtain ⟨-, w2', w3', w4', -⟩ := S1 m n k 0 0 m W₀ (by omega) mn k1 le_rfl (Nat.zero_le _) hW₀ (Nat.zero_le _) (by omega)
  have w2 : (W : ℝ) ≤ m / 2 := le_trans (by exact_mod_cast WW) w2'
  have w3 : (k + 1) * W < m := lt_of_le_of_lt (Nat.mul_le_mul_left _ WW) w3'
  have w4 : ((k * W : ℕ) : ℝ) ≤ ν * m := le_trans (by exact_mod_cast Nat.mul_le_mul_left _ WW) w4'
  have w5 : W ≤ k * W := Nat.le_mul_of_pos_left _ (by omega)
  have fewu : (#{s : Finset (Fin m) | #s ≤ k * W} : ℝ) ≤ Real.exp (ε * m) := few m (k * W) (w4.trans (by gcongr))
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table m n | Reg a c X} : ℝ) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  have H0 : η ≤ H := hH ▸ entropy_lower hη p1 p2
  have H1 : H ≤ 7 / 10 := hH ▸ entropy_le_log p
  obtain ⟨B, hB⟩ : ∃ x, x = Tt * (Real.exp (7 * ε * n * k) * (2 * Real.exp (-(k * n * H) - c₀ * n))) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  have B0 : 0 ≤ B := by rw [hB]; positivity
  -- one choice of parameters
  let pc : (k₁ r : ℕ) → Param m k₁ r → Finset (Fin m → Fin n → Bool) := fun k₁ r d =>
    if Valid True W d ∧ 1 ≤ r ∧ (m < n ∨ 1 ≤ k₁) then piece n a c k W d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 else ∅
  have each : ∀ k₁ r : ℕ, k₁ + r = k → ∀ d : Param m k₁ r, (#(pc k₁ r d) : ℝ) ≤ B := by
    rintro k₁ r kr ⟨U, P, i₀, ι, w, q⟩
    simp only [pc]
    split_ifs with hv
    swap
    · rw [card_empty, Nat.cast_zero]; exact B0
    obtain ⟨⟨hP, h0, hι, hw, v1, -⟩, r1, alt⟩ := hv
    simp only at hP h0 hι hw v1 ⊢
    have kk : k₁ ≤ k := by omega
    have kU : k₁ ≤ #U := by
      have : univ.map P ⊆ U := by
        intro i hi; obtain ⟨b, -, rfl⟩ := mem_map.1 hi; exact hP b
      have := card_le_card this
      rwa [card_map, card_univ, Fintype.card_fin] at this
    have Um : #U ≤ m := by simpa using card_le_univ U
    obtain ⟨sup, cU⟩ := v1 trivial
    obtain ⟨-, -, -, g4, g5⟩ := S1 m n k k₁ #U (m - #U) W₀ (by omega) mn k1 le_rfl kk hW₀
      (cU.trans (Nat.mul_le_mul_left _ WW)) (by omega)
    have Uθ : (#U : ℝ) ≤ θ * m := by
      have : (#U : ℝ) ≤ (k * W₀ : ℕ) := by
        exact_mod_cast cU.trans (Nat.mul_le_mul kk WW)
      exact this.trans (g4.trans (by gcongr))
    have pb := PB m (m - #U) #U n k k₁ r (by omega) (by omega) mn k1 kθ kr Uθ kU U P hP rfl p p1 p2 a c ha hc i₀ ι h0 hι w hw q
        W w1' w2 1 (fun σ t v d => lists_first P hP σ hw sup q v d) (by rw [Nat.cast_one, mul_one]; exact g5)
    refine pb.trans ?_
    rw [← hT, ← hH, hB]
    refine mul_le_mul_of_nonneg_left ?_ Tt0
    rw [add_comm, Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact gain_small hη l0 l1 hδ' c01 c02 H0 H1 kr r1 mn (le_trans (by gcongr) lm) kl alt
  -- the union
  have sub : ({X : Table m n | Reg a c X ∧ k ≤ m - (tab ℝ X).rank ∧ ¬ ShortRel k W X ∧
      ¬ (m = n ∧ LongRel k W X)} : Finset _) ⊆
      (range (k + 1)).biUnion fun k₁ => (params m k₁ (k - k₁) (k * W)).biUnion (pc k₁ (k - k₁)) := by
    intro X hX
    obtain ⟨-, reg, def', ns, nl⟩ := mem_filter.1 hX
    have n1 : 0 < n := by omega
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have rk : (tab ℝ X).rank ≤ m := (Matrix.rank_le_card_height _).trans (by simp)
    have c0 : 0 < c := by
      have : (0 : ℝ) < c := by rw [hc]; have : 0 < p := by linarith
                               positivity
      exact_mod_cast this
    have col : ∀ j, #{i | X i j = true} = c := ((Answer.reg_same a c X).2 reg).2
    obtain ⟨k₁, r, U, P, i₀, ι, w, V, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      witness (k := k) c0 X col (by omega) (by omega) W True (fun _ => w3)
    choose q hq using h6
    obtain ⟨h7a, h7b⟩ := h7 trivial
    have r1 : 1 ≤ r := by
      by_contra h
      obtain rfl : k₁ = k := by omega
      exact ns ⟨U, P, w, q, h7b, h2, h5, h7a, hq⟩
    have alt : m < n' + 1 ∨ 1 ≤ k₁ := by
      by_contra h
      push Not at h
      obtain rfl : k₁ = 0 := by omega
      obtain rfl : r = k := by omega
      have U0 : U = ∅ := by rw [← card_eq_zero]; omega
      refine nl ⟨by omega, i₀, ι, V, fun l => (h4 l).2, fun l => (h9 l).2, h10, fun z hz u => ?_⟩
      have := h11 z hz u
      simpa [U0] using this
    obtain rfl : r = k - k₁ := by omega
    have kk : k₁ ≤ k := by omega
    refine mem_biUnion.2 ⟨k₁, mem_range.2 (by omega), mem_biUnion.2 ⟨(U, P, i₀, ι, w, q), ?_, ?_⟩⟩
    · have Uu : #U ≤ k * W := h7b.trans (Nat.mul_le_mul_right _ kk)
      have ws : w ∈ Short m k₁ (k * W) := by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        refine ⟨w, fun a => (card_le_card fun i hi => ?_).trans Uu, fun a => Submodule.subset_span ⟨a, rfl⟩⟩
        by_contra hi'
        exact (mem_filter.1 hi).2 (h7a a i hi')
      simp only [params, mem_product, mem_filter, mem_univ, true_and, and_true]
      exact ⟨Uu, ws⟩
    · simp only [pc]
      rw [ite_eq_left ⟨⟨h2, h3, h4, h5, h7, fun h => absurd trivial h⟩, r1, alt⟩]
      exact mem_filter.2 ⟨mem_univ _, reg, hq, V, h9, h10, h11⟩
  have pcard : ∀ k₁ ∈ range (k + 1), (#(params m k₁ (k - k₁) (k * W)) : ℝ) ≤ Real.exp (6 * ε * n * k) := by
    intro k₁ hk
    exact params_card hε (by have := mem_range.1 hk; omega) k1 mn (by omega) fewu kεn ln
  have en : 1 ≤ ε * n := k1r.trans kεn
  have kex : ((k : ℝ) + 1) ≤ Real.exp (ε * n * k) := by
    refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
    exact le_mul_of_one_le_left (by linarith) en
  have two : (2 : ℝ) ≤ Real.exp (ε * n * k) := le_trans (by linarith) kex
  calc _ ≤ ∑ k₁ ∈ range (k + 1), ∑ d ∈ params m k₁ (k - k₁) (k * W), (#(pc k₁ (k - k₁) d) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun k₁ _ => card_biUnion_le))
    _ ≤ ∑ k₁ ∈ range (k + 1), Real.exp (6 * ε * n * k) * B := by
        apply sum_le_sum; intro k₁ hk
        calc _ ≤ ∑ _d ∈ params m k₁ (k - k₁) (k * W), B :=
              sum_le_sum fun d _ => each _ _ (by have := mem_range.1 hk; omega) d
          _ = #(params m k₁ (k - k₁) (k * W)) * B := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := by have := pcard k₁ hk; gcongr
    _ = ((k : ℝ) + 1) * (Real.exp (6 * ε * n * k) * B) := by rw [sum_const, nsmul_eq_mul, card_range]; push_cast; rfl
    _ ≤ Real.exp (ε * n * k) * (Real.exp (6 * ε * n * k) *
          (Tt * (Real.exp (7 * ε * n * k) * (Real.exp (ε * n * k) * Real.exp (-(k * n * H) - c₀ * n))))) := by
        rw [hB]; gcongr
    _ = Tt * Real.exp (ε * n * k + 6 * ε * n * k + 7 * ε * n * k + ε * n * k + (-(k * n * H) - c₀ * n)) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := by
        rw [← hT, ← hH]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) Tt0
        have : 60 * ε * k * n = c₀ * n := by rw [εk]
        have : 0 ≤ c₀ * n := by positivity
        linarith

end MarginGain
