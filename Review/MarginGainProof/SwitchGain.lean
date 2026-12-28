module

public import Review.MarginGainProof.Exchange

@[expose] public section

/-! # Squares without sparse vectors, k ≥ 2 -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood Module
open scoped Classical

/-- Prescribed zeros and an entry 1. -/
def Zer {n : ℕ} (K₀ : Finset (Fin n)) (s : ℕ) (u : Fin n → ZMod (2 ^ s)) : Prop := (∀ i ∈ K₀, u i = 0) ∧ ∃ i, u i = 1

lemma zer_count {n k : ℕ} (K₀ : Finset (Fin n)) (cK : #K₀ = k) (s : ℕ) (hs : 1 ≤ s) :
    #{u : Fin n → ZMod (2 ^ s) | Zer K₀ s u} ≤ n ^ 2 * (2 ^ s) ^ (n - k - 1) := by
  have ne : (0 : ZMod (2 ^ s)) ≠ 1 := by
    have : Fact (1 < 2 ^ s) := ⟨Nat.one_lt_two_pow (by omega)⟩
    exact zero_ne_one
  let S : Fin n → Finset (Fin n → ZMod (2 ^ s)) := fun i₁ => univ.filter fun u => Zer K₀ s u ∧ u i₁ = 1
  have each : ∀ i₁, #(S i₁) ≤ (2 ^ s) ^ (n - k - 1) := by
    intro i₁
    by_cases h : i₁ ∈ K₀
    · have : S i₁ = ∅ := by
        rw [filter_eq_empty_iff]
        rintro u - ⟨h1, h2⟩
        exact ne ((h1.1 i₁ h).symm.trans h2)
      rw [this, card_empty]; exact Nat.zero_le _
    · have cR : #(insert i₁ K₀) = k + 1 := by rw [card_insert_of_notMem h, cK]
      have := det_count (S i₁) (insert i₁ K₀) (by
        intro u hu u' hu' e
        obtain ⟨-, ⟨a1, -⟩, a4⟩ := mem_filter.1 hu
        obtain ⟨-, ⟨b1, -⟩, b4⟩ := mem_filter.1 hu'
        funext i
        by_cases h1 : i = i₁
        · rw [h1, a4, b4]
        · by_cases hK : i ∈ K₀
          · rw [a1 i hK, b1 i hK]
          · exact e i (by simp [h1, hK]))
      rw [cR, ZMod.card] at this
      exact this
  calc _ ≤ #((univ : Finset (Fin n)).biUnion S) := card_le_card fun u hu => by
        have h := (mem_filter.1 hu).2
        obtain ⟨i, hi⟩ := h.2
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, h, hi⟩⟩
    _ ≤ ∑ i, #(S i) := card_biUnion_le
    _ ≤ ∑ _i : Fin n, (2 ^ s) ^ (n - k - 1) := sum_le_sum fun i _ => each i
    _ = n * (2 ^ s) ^ (n - k - 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self n)

/-- A relation with zeros at the two rows survives the exchange. -/
lemma exch_rel {n : ℕ} (X : Table n n) (i i' : Fin n) (C : Finset (Fin n)) (v : Fin n → OddQ) (h : v i = 0) (h' : v i' = 0) (j : Fin n) :
    ∑ r, (if exch X i i' C r j then v r else 0) = ∑ r, (if X r j then v r else 0) := by
  apply sum_congr rfl; intro r _
  by_cases h1 : r = i
  · rw [h1, h, ite_self, ite_self]
  · by_cases h2 : r = i'
    · rw [h2, h', ite_self, ite_self]
    · rw [exch_off X i i' C h1 h2]

theorem switch_gain {η τ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hτ : 0 < τ) (hτ1 : τ ≤ η * (1 - η)) {k : ℕ} (k2 : 2 ≤ k) :
    ∃ c₀ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      (#{X : Table n n | Reg a a X ∧ (n - (tab ℝ X).rank = k ∧ n - (tab ℚ X).rank ≤ k) ∧
          LongRel k (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + k) X ∧ ¬ SparseCol τ p X ∧ ¬ SparseCol τ p (flip X)} : ℝ) ≤
        (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₀ * n) := by
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have τ1 : τ ≤ 1 := by nlinarith
  obtain ⟨δ, hδ'⟩ : ∃ δ, δ = τ / (32 * k) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ']; positivity
  have hδk : δ * k = τ / 32 := by rw [hδ']; field_simp
  have hδ1 : δ < 1 / 2 := by nlinarith
  obtain ⟨n₁, H⟩ := square_use hη hη1 hδ hδ1 (show 0 < τ / 64 by positivity) k
  obtain ⟨n₂, hl⟩ := log_small (show 0 < τ / (64 * (k + 3)) by positivity)
  refine ⟨τ / 32, by positivity, max n₁ (max n₂ (max 2 ⌈8 / τ⌉₊)), ?_⟩
  intro n hn p p1 p2 a ha
  have n0 : 0 < n := by omega
  have n0r : (0 : ℝ) < n := by exact_mod_cast n0
  have n2r : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have p0 : 0 < p := by linarith
  have a0 : 0 < a := by
    have : (0 : ℝ) < a := by rw [ha]; positivity
    exact_mod_cast this
  have τn : 8 ≤ τ * n := by
    have : (⌈8 / τ⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈8 / τ⌉₊ ≤ n)
    have := (Nat.le_ceil (8 / τ)).trans this
    rw [div_le_iff₀ hτ] at this; linarith
  obtain ⟨t, ht⟩ : ∃ t, t = ⌊τ * n / 4⌋₊ := ⟨_, rfl⟩
  have t1 : (t : ℝ) ≤ τ * n / 4 := by rw [ht]; exact Nat.floor_le (by positivity)
  have t2 : τ * n / 4 < t + 1 := by rw [ht]; exact Nat.lt_floor_add_one _
  have t3 : 1 ≤ t := by
    have : (0 : ℝ) < t := by linarith
    exact_mod_cast this
  have pp : η * (1 - η) ≤ p * (1 - p) := by nlinarith
  have t4 : (t : ℝ) ≤ p * (1 - p) * n := by
    have : τ * n ≤ p * (1 - p) * n := by gcongr; linarith
    linarith
  obtain ⟨h, hh⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  have h1 : h ≤ 1 := hh ▸ entropy_le_one p
  have hp0 : 0 ≤ h := by rw [hh]; linarith [entropy_lower hη p1 p2]
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table n n | Reg a a X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  obtain ⟨B, hB⟩ : ∃ x, x = Tt * Real.exp (-((1 - δ) * k * n * h) + τ / 64 * n) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  let G : Finset (Fin n) → Finset (Table n n) := fun K₀ => univ.filter fun X => Reg a a X ∧ OneRel (Zer K₀) X
  let E : Finset (Table n n) := (powersetCard k (univ : Finset (Fin n))).biUnion G
  have cE : (#E : ℝ) ≤ (n : ℝ) ^ k * B := by
    calc (#E : ℝ) ≤ ∑ K₀ ∈ powersetCard k (univ : Finset (Fin n)), (#(G K₀) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _K₀ ∈ powersetCard k (univ : Finset (Fin n)), B := by
          apply sum_le_sum; intro K₀ hK
          have := H n k (by omega) le_rfl p p1 p2 a ha (Zer K₀) (fun s hs => zer_count K₀ (mem_powersetCard.1 hK).2 s hs)
          rw [← hT, ← hh, ← hB] at this
          exact this
      _ = (n.choose k : ℝ) * B := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
      _ ≤ _ := by gcongr; exact_mod_cast Nat.choose_le_pow n k
  obtain ⟨O, hO⟩ : ∃ O : Finset (Table n n), O = univ.filter fun X : Table n n => Reg a a X ∧ (n - (tab ℝ X).rank = k ∧ n - (tab ℚ X).rank ≤ k) ∧
          LongRel k (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + k) X ∧ ¬ SparseCol τ p X ∧ ¬ SparseCol τ p (flip X) := ⟨_, rfl⟩
  have mO : ∀ X ∈ O, Reg a a X ∧ (n - (tab ℝ X).rank = k ∧ n - (tab ℚ X).rank ≤ k) ∧
          LongRel k (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + k) X ∧ ¬ SparseCol τ p X ∧ ¬ SparseCol τ p (flip X) := by
    intro X hX; rw [hO] at hX; exact (mem_filter.1 hX).2
  rw [← hO, ← hT, ← hh]
  have tn : t ≤ n := by
    have : p * (1 - p) * n ≤ 1 * n := by gcongr; nlinarith
    have : (t : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  have : Nonempty (Fin t ↪ Fin n) := ⟨Fin.castLEEmb tn⟩
  choose! i i' f g ne hf hg using fun (X : Table n n) (hX : X ∈ O) => two_rows n0 ha X (mO X hX).1 t4 t3
  let C : Table n n → Finset (Fin t) → Finset (Fin n) := fun X S => S.map (f X) ∪ S.map (g X)
  have cC : ∀ X S, #(C X S) ≤ 2 * t := by
    intro X S
    have h1 : #(C X S) ≤ #(S.map (f X)) + #(S.map (g X)) := card_union_le _ _
    rw [card_map, card_map] at h1
    have h2 := card_le_univ S
    rw [Fintype.card_fin] at h2
    omega
  have main : #(O ×ˢ (univ : Finset (Finset (Fin t)))) ≤ #(E ×ˢ (univ : Finset (Fin n × Fin n))) := by
    apply card_le_card_of_injOn (fun q => (exch q.1 (i q.1) (i' q.1) (C q.1 q.2), (i q.1, i' q.1)))
    · rintro ⟨X, S⟩ hq
      have hX := (mem_product.1 (mem_coe.1 hq)).1
      obtain ⟨reg, ⟨-, hD⟩, long, -, -⟩ := mO X hX
      refine mem_coe.2 (mem_product.2 ⟨?_, mem_univ _⟩)
      obtain ⟨K₀, sK, -, cK⟩ := exists_subsuperset_card_eq (s := {i X, i' X}) (t := univ) (n := k) (subset_univ _)
        (card_le_two.trans k2) (by rw [card_univ, Fintype.card_fin]
                                   have := Nat.sub_le n (tab ℝ X).rank
                                   rw [(mO X hX).2.1.1] at this; exact this)
      obtain ⟨v, vz, v1, vb, q, vq⟩ := prescribed_zeros (by omega) X reg hD long K₀ cK
      have z1 : v (i X) = 0 := vz _ (sK (by simp))
      have z2 : v (i' X) = 0 := vz _ (sK (by simp))
      refine mem_biUnion.2 ⟨K₀, mem_powersetCard.2 ⟨subset_univ _, cK⟩, mem_filter.2 ⟨mem_univ _,
        exch_reg reg (ne X hX) (f X) (g X) (hf X hX) (hg X hX) S, v, ⟨_, z1⟩, v1, vb, ⟨q, fun j => ?_⟩, fun s _ => ⟨fun r hr => ?_, ?_⟩⟩⟩
      · rw [exch_rel X _ _ _ v z1 z2]; exact vq j
      · show red s (v r) = 0
        rw [vz r hr, map_zero]
      · obtain ⟨i₁, h1⟩ := v1; exact ⟨i₁, by show red s (v i₁) = 1; rw [h1, map_one]⟩
    · rintro ⟨X, S⟩ hq ⟨Y, S'⟩ hq' e
      have hX := (mem_product.1 (mem_coe.1 hq)).1
      have hY := (mem_product.1 (mem_coe.1 hq')).1
      obtain ⟨rX, ⟨dX, -⟩, -, -, -⟩ := mO X hX
      obtain ⟨rY, ⟨dY, -⟩, -, n1, n2⟩ := mO Y hY
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e2
      dsimp only at e1 e2 e3
      rw [← e2, ← e3] at e1
      have rkX : (tab ℝ X).rank ≤ n := (Matrix.rank_le_card_height _).trans (by simp)
      have rkY : (tab ℝ Y).rank ≤ n := (Matrix.rank_le_card_height _).trans (by simp)
      have XY : X = Y := exch_inj n0 a0 ha rX rY (by omega) (ne X hX) (cC X S) (cC Y S') (by linarith) (by linarith) e1 n1 n2
      subst XY
      have SS : S = S' := by
        ext s
        have key : ∀ S : Finset (Fin t), s ∈ S ↔ exch X (i X) (i' X) (C X S) (i X) (f X s) = false := by
          intro S
          have mem : f X s ∈ C X S ↔ s ∈ S := by
            simp only [C, mem_union, mem_map']
            constructor
            · rintro (h | h)
              · exact h
              · obtain ⟨s', -, e⟩ := mem_map.1 h
                have := (hg X hX s').1; rw [e, (hf X hX s).1] at this; simp at this
            · exact Or.inl
          unfold exch
          by_cases h : s ∈ S
          · rw [ite_eq_left (mem.2 h), Equiv.swap_apply_left]; simp [h, (hf X hX s).2]
          · rw [ite_eq_right (fun h' => h (mem.1 h'))]; simp [h, (hf X hX s).1]
        rw [key S, key S', e1]
      rw [SS]
  rw [card_product, card_product, card_univ, card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at main
  have main' : (#O : ℝ) * 2 ^ t ≤ #E * (n * n) := by exact_mod_cast main
  have l2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have pw : Real.exp (τ * n / 8 - 1) ≤ 2 ^ t := by
    have : (2 : ℝ) ^ t = Real.exp (t * Real.log 2) := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [this]; apply Real.exp_le_exp.2
    have : (t : ℝ) * (1 / 2) ≤ t * Real.log 2 := by gcongr
    linarith
  have poly : (n : ℝ) ^ (k + 2) * Real.exp 1 ≤ Real.exp (τ / 32 * n) := by
    have l1 := hl n (by omega)
    have e3 : Real.exp 1 ≤ (n : ℝ) ^ 2 := by nlinarith [Real.exp_one_lt_d9]
    calc _ ≤ (n : ℝ) ^ (k + 2) * n ^ 2 := by gcongr
      _ = Real.exp ((k + 4 : ℕ) * Real.log n) := by rw [Real.exp_natCast_mul, Real.exp_log n0r]; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.2
        push_cast
        have lg : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
        have e4 : (k : ℝ) + 4 ≤ 2 * (k + 3) := by linarith
        calc ((k : ℝ) + 4) * Real.log n ≤ 2 * (k + 3) * (τ / (64 * (k + 3)) * n) := mul_le_mul e4 (by linarith) lg (by positivity)
          _ = _ := by field_simp; ring
  have key : (#O : ℝ) * Real.exp (τ * n / 8 - 1) ≤ (n : ℝ) ^ (k + 2) * B := by
    calc _ ≤ (#O : ℝ) * 2 ^ t := by gcongr
      _ ≤ #E * (n * n) := main'
      _ ≤ ((n : ℝ) ^ k * B) * (n * n) := by gcongr
      _ = _ := by ring
  calc (#O : ℝ) = (#O * Real.exp (τ * n / 8 - 1)) * Real.exp (-(τ * n / 8 - 1)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ ((n : ℝ) ^ (k + 2) * B) * Real.exp (-(τ * n / 8 - 1)) := by gcongr
    _ = ((n : ℝ) ^ (k + 2) * Real.exp 1) * (B * Real.exp (-(τ * n / 8))) := by
        rw [show -(τ * n / 8 - 1) = 1 + -(τ * n / 8) by ring, Real.exp_add]; ring
    _ ≤ Real.exp (τ / 32 * n) * (B * Real.exp (-(τ * n / 8))) := by gcongr
    _ = Tt * Real.exp (τ / 32 * n + (-((1 - δ) * k * n * h) + τ / 64 * n) + -(τ * n / 8)) := by
        rw [hB]; simp only [Real.exp_add]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) Tt0
        have a1 : δ * k * (n * h) ≤ τ / 32 * (n * 1) := by rw [hδk]; gcongr
        have a2 : 0 ≤ τ * n := by positivity
        linarith

end MarginGain
