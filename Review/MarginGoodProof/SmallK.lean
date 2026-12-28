module

public import Review.MarginGoodProof.PieceBound
public import Review.MarginGoodProof.Scales
public import Review.MarginGoodProof.Params
public import Review.MarginGoodProof.Witness

@[expose] public section

/-! # The upper bound for small deficiencies

Sections 4 to 7 of the paper, with constants instead of the symbols o(1). -/

noncomputable section
namespace MarginGood
open Finset MarginCost MarginLowRank
open scoped Classical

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
        Real.exp (-((1 - 2 * δ) * n * k * Real.binEntropy p) + 7 * ε * n * k) := by
  obtain ⟨C₁, C0, θ, θ0, m₀, H⟩ := piece_bound hη hη1 hδ hδ1 hε
  refine ⟨C₁, C0, θ, θ0, m₀, ?_⟩
  intro m M s n k k₁ r hm
  subst hm
  exact H M s n k k₁ r

/-- The conditions on the parameters. -/
def Valid {m k₁ r : ℕ} (first : Prop) (W : ℕ) (d : Param m k₁ r) : Prop :=
  (∀ b, d.2.1 b ∈ d.1) ∧ d.2.2.1 ∉ d.1 ∧ (∀ l, d.2.2.2.1 l ∉ d.1 ∧ d.2.2.2.1 l ≠ d.2.2.1) ∧
    (∀ b b', d.2.2.2.2.1 b (d.2.1 b') = if b = b' then 1 else 0) ∧
    (first → (∀ b, ∀ i ∉ d.1, d.2.2.2.2.1 b i = 0) ∧ #d.1 ≤ k₁ * W) ∧ (¬ first → d.1 = univ.map d.2.1)

theorem small_count {η δ ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∃ c₁ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c₁ * m →
        (#{X : Table m n | Reg a c X ∧ k ≤ m - (tab ℝ X).rank} : ℝ) ≤ (#{X : Table m n | Reg a c X} : ℝ) *
          Real.exp (-((1 - 2 * δ) * n * k * Real.binEntropy p) + 14 * ε * n * k) := by
  obtain ⟨C₀, C00, θ, θ0, m₁, PB⟩ := piece_general hη hη1 hδ hδ1 hε
  obtain ⟨-, -, -, ν₀, ν00, few⟩ := small_entropy hε
  obtain ⟨ν, hν⟩ : ∃ x, x = min ν₀ (min θ (1 / 2)) := ⟨_, rfl⟩
  have ν0 : 0 < ν := by rw [hν]; positivity
  have ν1 : ν ≤ ν₀ := by rw [hν]; exact min_le_left _ _
  have ν2 : ν ≤ θ := by rw [hν]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ν3 : ν ≤ 1 / 2 := by rw [hν]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K₀, c₂, c20, m₂, S2⟩ := scale_second hε ν0 ν3 (show 0 < C₀ + 1 by linarith)
  obtain ⟨α, α0, m₃, S1⟩ := scale_first hε ν0 (show 0 < C₀ + 1 by linarith) K₀
  obtain ⟨m₄, hl⟩ := log_small hε
  refine ⟨min c₂ (min θ ε), by positivity, max (max m₁ m₂) (max m₃ (max m₄ 1)), ?_⟩
  intro m n hm mn p p1 p2 a c ha hc k k1 kc
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have nr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have k1r : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have kc2 : (k : ℝ) ≤ c₂ * m := kc.trans (by gcongr; exact min_le_left _ _)
  have kθ : (k : ℝ) ≤ θ * m := kc.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have kε : (k : ℝ) ≤ ε * m := kc.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
  have kεn : (k : ℝ) ≤ ε * n := kε.trans (by gcongr)
  have ln : Real.log m ≤ ε * n := by
    have := hl m (by omega)
    have : ε * m ≤ ε * n := by gcongr
    linarith
  have en : 1 ≤ ε * n := k1r.trans kεn
  have lg0 : 0 ≤ Real.log m := Real.log_nonneg m1
  have ρ0 : 0 ≤ rho k m := by unfold rho; linarith
  obtain ⟨first, hf⟩ : ∃ f : Prop, f = (k ≤ K₀) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ x, x = if first then ⌊α * m / Real.log m⌋₊ else ⌊ν * m⌋₊ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = if first then k * W else W := ⟨_, rfl⟩
  -- the scales
  have basic : (C₀ + 1) * rho k m ≤ W ∧ (W : ℝ) ≤ m / 2 ∧ (first → (k + 1) * W < m) ∧ (u : ℝ) ≤ ν * m ∧ W ≤ u := by
    by_cases h : first
    · obtain ⟨g1, g2, g3, g4, -⟩ := S1 m n k 0 0 m W (by omega) mn k1 (hf ▸ h) (Nat.zero_le _)
        (by rw [hW, ite_eq_left h]) (Nat.zero_le _) (by omega)
      rw [ite_eq_left h] at hu
      exact ⟨g1, g2, fun _ => g3, by rw [hu]; exact g4, by rw [hu]; exact Nat.le_mul_of_pos_left _ (by omega)⟩
    · obtain ⟨g1, g2, g3, -⟩ := S2 m n k 0 m W (by omega) mn (by rw [hf] at h; omega) kc2 (Nat.zero_le _)
        (by rw [hW, ite_eq_right h]) (by omega)
      rw [ite_eq_right h] at hu
      exact ⟨g1, g2, fun h' => absurd h' h, by rw [hu]; exact g3, hu.ge⟩
  obtain ⟨w1, w2, w3, w4, w5⟩ := basic
  have w1' : C₀ * rho k m ≤ W := by linarith
  have kW : k ≤ W := by
    have h1 : 0 ≤ C₀ * rho k m := by positivity
    have : (k : ℝ) ≤ W := by unfold rho at w1 h1; linarith
    exact_mod_cast this
  have fewu : (#{s : Finset (Fin m) | #s ≤ u} : ℝ) ≤ Real.exp (ε * m) := few m u (w4.trans (by gcongr))
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table m n | Reg a c X} : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x, x = Tt * Real.exp (-((1 - 2 * δ) * n * k * Real.binEntropy p) + 7 * ε * n * k) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  have B0 : 0 ≤ B := by rw [hB]; positivity
  -- one choice of parameters
  let pc : (k₁ r : ℕ) → Param m k₁ r → Finset (Fin m → Fin n → Bool) := fun k₁ r d =>
    if Valid first W d then piece n a c k W d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 else ∅
  have each : ∀ k₁ r : ℕ, k₁ + r = k → ∀ d : Param m k₁ r, (#(pc k₁ r d) : ℝ) ≤ B := by
    rintro k₁ r kr ⟨U, P, i₀, ι, w, q⟩
    simp only [pc]
    split_ifs with hv
    swap
    · rw [card_empty, Nat.cast_zero]; exact B0
    obtain ⟨hP, h0, hι, hw, v1, v2⟩ := hv
    simp only at hP h0 hι hw v1 v2 ⊢
    have kk : k₁ ≤ k := by omega
    have kU : k₁ ≤ #U := by
      have : univ.map P ⊆ U := by
        intro i hi; obtain ⟨b, -, rfl⟩ := mem_map.1 hi; exact hP b
      have := card_le_card this
      rwa [card_map, card_univ, Fintype.card_fin] at this
    have Um : #U ≤ m := by simpa using card_le_univ U
    rw [hB, hT]
    by_cases h : first
    · obtain ⟨sup, cU⟩ := v1 h
      obtain ⟨-, -, -, g4, g5⟩ := S1 m n k k₁ #U (m - #U) W (by omega) mn k1 (hf ▸ h) kk
        (by rw [hW, ite_eq_left h]) cU (by omega)
      have Uθ : (#U : ℝ) ≤ θ * m := by
        have : (#U : ℝ) ≤ (k * W : ℕ) := by exact_mod_cast cU.trans (Nat.mul_le_mul_right _ kk)
        exact this.trans (g4.trans (by gcongr))
      exact PB m (m - #U) #U n k k₁ r (by omega) (by omega) mn k1 kθ kr Uθ kU U P hP rfl p p1 p2 a c ha hc i₀ ι h0 hι w hw q
        W w1' w2 1 (fun σ t v d => lists_first P hP σ hw sup q v d) (by rw [Nat.cast_one, mul_one]; exact g5)
    · have cU : #U = k₁ := by rw [v2 h, card_map, card_univ, Fintype.card_fin]
      obtain ⟨-, -, -, g4⟩ := S2 m n k k₁ (m - k₁) W (by omega) mn (by rw [hf] at h; omega) kc2 kk
        (by rw [hW, ite_eq_right h]) (by omega)
      have Uθ : (k₁ : ℝ) ≤ θ * m := le_trans (by exact_mod_cast kk) kθ
      exact PB m (m - k₁) k₁ n k k₁ r (by omega) (by omega) mn k1 kθ kr Uθ le_rfl U P hP cU p p1 p2 a c ha hc i₀ ι h0 hι w hw q
        W w1' w2 ((k₁ + 1) ^ n) (fun σ t v d => lists_second P cU σ w q v d) g4
  -- the union
  have sub : ({X : Table m n | Reg a c X ∧ k ≤ m - (tab ℝ X).rank} : Finset _) ⊆
      (range (k + 1)).biUnion fun k₁ => (params m k₁ (k - k₁) u).biUnion (pc k₁ (k - k₁)) := by
    intro X hX
    obtain ⟨-, reg, def'⟩ := mem_filter.1 hX
    have n1 : 0 < n := by omega
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have rk : (tab ℝ X).rank ≤ m := (Matrix.rank_le_card_height _).trans (by simp)
    have c0 : 0 < c := by
      have : (0 : ℝ) < c := by rw [hc]; have : 0 < p := by linarith
                               positivity
      exact_mod_cast this
    have col : ∀ j, #{i | X i j = true} = c := ((Answer.reg_same a c X).2 reg).2
    obtain ⟨k₁, r, U, P, i₀, ι, w, V, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      witness (k := k) c0 X col (by omega) (by omega) W first w3
    obtain rfl : r = k - k₁ := by omega
    choose q hq using h6
    have kk : k₁ ≤ k := by omega
    refine mem_biUnion.2 ⟨k₁, mem_range.2 (by omega), mem_biUnion.2 ⟨(U, P, i₀, ι, w, q), ?_, ?_⟩⟩
    · have Uu : #U ≤ u := by
        by_cases h : first
        · rw [hu, ite_eq_left h]; exact (h7 h).2.trans (Nat.mul_le_mul_right _ kk)
        · have : #U = k₁ := by rw [(h8 h).1, card_map, card_univ, Fintype.card_fin]
          omega
      have ws : w ∈ Short m k₁ u := by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        by_cases h : first
        · refine ⟨w, fun a => (card_le_card fun i hi => ?_).trans Uu, fun a => Submodule.subset_span ⟨a, rfl⟩⟩
          by_contra hi'
          exact (mem_filter.1 hi).2 ((h7 h).1 a i hi')
        · obtain ⟨-, τ, t1, t2⟩ := h8 h
          exact ⟨τ, fun a => (t1 a).trans w5, t2⟩
      simp only [params, mem_product, mem_filter, mem_univ, true_and, and_true]
      exact ⟨Uu, ws⟩
    · simp only [pc]
      rw [ite_eq_left ⟨h2, h3, h4, h5, h7, fun h => (h8 h).1⟩]
      exact mem_filter.2 ⟨mem_univ _, reg, hq, V, h9, h10, h11⟩
  have pcard : ∀ k₁ ∈ range (k + 1), (#(params m k₁ (k - k₁) u) : ℝ) ≤ Real.exp (6 * ε * n * k) := by
    intro k₁ hk
    exact params_card hε (by have := mem_range.1 hk; omega) k1 mn (by omega) fewu kεn ln
  have kex : ((k : ℝ) + 1) ≤ Real.exp (ε * n * k) := by
    refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
    exact le_mul_of_one_le_left (by linarith) en
  calc _ ≤ ∑ k₁ ∈ range (k + 1), ∑ d ∈ params m k₁ (k - k₁) u, (#(pc k₁ (k - k₁) d) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun k₁ _ => card_biUnion_le))
    _ ≤ ∑ k₁ ∈ range (k + 1), Real.exp (6 * ε * n * k) * B := by
        apply sum_le_sum; intro k₁ hk
        calc _ ≤ ∑ _d ∈ params m k₁ (k - k₁) u, B :=
              sum_le_sum fun d _ => each _ _ (by have := mem_range.1 hk; omega) d
          _ = #(params m k₁ (k - k₁) u) * B := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := by have := pcard k₁ hk; gcongr
    _ = ((k : ℝ) + 1) * (Real.exp (6 * ε * n * k) * B) := by rw [sum_const, nsmul_eq_mul, card_range]; push_cast; rfl
    _ ≤ Real.exp (ε * n * k) * (Real.exp (6 * ε * n * k) * B) := by gcongr
    _ = _ := by
        rw [hB, ← hT, mul_left_comm (Real.exp (6 * ε * n * k)), mul_left_comm (Real.exp (ε * n * k)), ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

end MarginGood
