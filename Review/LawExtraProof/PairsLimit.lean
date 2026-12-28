module

public import Review.LawExtraProof.PairsCount
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Choose.Bounds
public import FiniteMath.FiniteLaw.JSSMultiplicityEvents

@[expose] public section

/-! The probabilities of disjoint equal pairs and of zero rows with one block of equal rows, for fair bits. -/

noncomputable section
namespace FiniteMath.LawPairs
open Finset Filter Matrix
open scoped Classical Topology Nat

variable {n k : ℕ}

def bit (b : Bool) : ℂ := if b then 1 else 0

theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

theorem bit_signed {a b : Bool} (h : bit a = -bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

theorem bit_zero {a : Bool} (h : bit a = 0) : a = false := by
  cases a <;> simp_all [bit]

def prob (E : Matrix (Fin n) (Fin n) ℂ → Prop) : ℝ :=
  (#{X : Matrix (Fin n) (Fin n) Bool | E (X.map bit)} : ℝ) / 2 ^ (n * n)

def corank (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop := M.rank + k ≤ n

def zeroOrEqualRows (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ t ≤ k, ∃ Z S : Finset (Fin n), Disjoint Z S ∧ #Z = t ∧ #S = k - t + 1 ∧
    (∀ i ∈ Z, ∀ j, M i j = 0) ∧
    ∀ i ∈ S, ∀ i' ∈ S, (∀ j, M i j = M i' j) ∨ ∀ j, M i j = -M i' j

def proposed (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  zeroOrEqualRows k M ∨ zeroOrEqualRows k Mᵀ

def equalPairs (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ e : Fin k × Bool ↪ Fin n, ∀ i j, M (e (i, false)) j = M (e (i, true)) j

theorem rank_zeroOrEqualRows {M : Matrix (Fin n) (Fin n) ℂ} (h : zeroOrEqualRows k M) :
    M.rank + k ≤ n := by
  obtain ⟨t, ht, Z, S, hd, hZ, hS, h0, he⟩ := h
  obtain ⟨s, hs⟩ : S.Nonempty := card_pos.1 (by omega)
  have hdis : Disjoint Z (S.erase s) := hd.mono_right (erase_subset _ _)
  have := JSS.Multiplicity.rank_delete_scalar_rows M (Z ∪ S.erase s) (by
    intro i hi
    rcases mem_union.1 hi with hi | hi
    · exact Or.inl (funext (h0 i hi))
    · refine Or.inr ⟨s, ?_, ?_⟩
      · simp only [mem_union, mem_erase, not_or]
        exact ⟨fun hz => (disjoint_left.1 hd hz) hs, by simp⟩
      · rcases he i (mem_of_mem_erase hi) s hs with h | h
        · exact ⟨1, by funext j; simpa using h j⟩
        · exact ⟨-1, by funext j; simpa using h j⟩)
  rw [card_union_of_disjoint hdis, card_erase_of_mem hs] at this
  omega

theorem rank_equalPairs {M : Matrix (Fin n) (Fin n) ℂ} (h : equalPairs k M) : M.rank + k ≤ n := by
  obtain ⟨e, he⟩ := h
  have := JSS.rank_delete_rows M (ends e) (by
    intro i hi
    obtain ⟨p, -, rfl⟩ := mem_image.1 hi
    exact Or.inr ⟨e (p, false), start_not_end e p, funext fun j => (he p j).symm⟩)
  rwa [card_ends] at this

theorem corank_of_event (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (proposed k M → corank k M) ∧ (equalPairs k M → corank k M) := by
  refine ⟨fun h => ?_, rank_equalPairs⟩
  rcases h with h | h
  · exact rank_zeroOrEqualRows h
  · have := rank_zeroOrEqualRows h
    rwa [rank_transpose] at this

theorem prob_mono {E F : Matrix (Fin n) (Fin n) ℂ → Prop} (h : ∀ M, E M → F M) :
    prob E ≤ prob F := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun X hX =>
    mem_filter.2 ⟨mem_univ _, h _ (mem_filter.1 hX).2⟩

/-! ## The proposed events are rare -/

def blockColumn (Z S : Finset (Fin n)) (c : Fin n → Bool) : Prop :=
  (∀ i ∈ Z, c i = false) ∧ ∀ i ∈ S, ∀ i' ∈ S, c i = c i'

theorem card_block {t : ℕ} (ht : t ≤ k) (Z S : Finset (Fin n)) (hd : Disjoint Z S) (hZ : #Z = t)
    (hS : #S = k - t + 1) :
    (#{X : Bits n | allColumns (blockColumn Z S) X} : ℝ) ≤ 2 ^ (n * n) * (1 / 2) ^ (k * n) := by
  obtain ⟨s, hs⟩ : S.Nonempty := card_pos.1 (by omega)
  have hdis : Disjoint Z (S.erase s) := hd.mono_right (erase_subset _ _)
  have hD : #(Z ∪ S.erase s) = k := by
    rw [card_union_of_disjoint hdis, card_erase_of_mem hs]
    omega
  have := card_columns_le (blockColumn Z S) (Z ∪ S.erase s) (by
    intro c c' hc hc' hag
    have hsv : c s = c' s := hag s (by
      simp only [mem_union, mem_erase, not_or]
      exact ⟨fun hz => (disjoint_left.1 hd hz) hs, by simp⟩)
    funext i
    by_cases h1 : i ∈ Z
    · rw [hc.1 i h1, hc'.1 i h1]
    · by_cases h2 : i ∈ S
      · rw [hc.2 i h2 s hs, hc'.2 i h2 s hs, hsv]
      · exact hag i (by simp [h1, h2]))
  rwa [hD] at this

theorem card_zeroOrEqual (k n : ℕ) :
    (#{X : Bits n | zeroOrEqualRows k (Matrix.map X bit)} : ℝ) ≤
      (k + 1) * n ^ (k + 1) * (2 ^ (n * n) * (1 / 2) ^ (k * n)) := by
  let T : Finset (Σ _ : ℕ, Finset (Fin n) × Finset (Fin n)) :=
    (range (k + 1)).sigma fun t => powersetCard t univ ×ˢ powersetCard (k - t + 1) univ
  let V : (Σ _ : ℕ, Finset (Fin n) × Finset (Fin n)) → Finset (Bits n) :=
    fun p => {X | Disjoint p.2.1 p.2.2 ∧ allColumns (blockColumn p.2.1 p.2.2) X}
  have hsub : ({X : Bits n | zeroOrEqualRows k (Matrix.map X bit)} : Finset _) ⊆
      T.biUnion V := by
    intro X hX
    obtain ⟨t, ht, Z, S, hd, hZ, hS, h0, he⟩ := (mem_filter.1 hX).2
    refine mem_biUnion.2 ⟨⟨t, Z, S⟩, ?_, mem_filter.2 ⟨mem_univ _, hd, fun j => ⟨?_, ?_⟩⟩⟩
    · simp only [T, mem_sigma, mem_range, mem_product, mem_powersetCard, subset_univ, true_and]
      exact ⟨by omega, hZ, hS⟩
    · exact fun i hi => bit_zero (h0 i hi j)
    · intro i hi i' hi'
      rcases he i hi i' hi' with h | h
      · exact bit_injective (h j)
      · exact bit_signed (h j)
  have hT : (#T : ℝ) ≤ (k + 1) * n ^ (k + 1) := by
    have : #T ≤ (k + 1) * n ^ (k + 1) := by
      simp only [T, card_sigma, card_product, card_powersetCard, card_univ, Fintype.card_fin]
      calc _ ≤ ∑ _t ∈ range (k + 1), n ^ (k + 1) := by
            refine sum_le_sum fun t ht => ?_
            have ht' : t ≤ k := by simpa [Nat.lt_succ_iff] using ht
            calc _ ≤ n ^ t * n ^ (k - t + 1) :=
                  Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
              _ = n ^ (k + 1) := by rw [← pow_add]; congr 1; omega
        _ = _ := by simp
    exact_mod_cast this
  have hV : ∀ p ∈ T, (#(V p) : ℝ) ≤ 2 ^ (n * n) * (1 / 2) ^ (k * n) := by
    rintro ⟨t, Z, S⟩ hp
    simp only [T, mem_sigma, mem_range, mem_product, mem_powersetCard, subset_univ, true_and] at hp
    by_cases hd : Disjoint Z S
    · refine le_trans ?_ (card_block (by omega : t ≤ k) Z S hd hp.2.1 hp.2.2)
      refine Nat.cast_le.2 (card_le_card ?_)
      intro X hX
      have hX' := (mem_filter.1 hX).2
      rw [mem_filter]
      exact ⟨mem_univ _, hX'.2⟩
    · have : V ⟨t, Z, S⟩ = ∅ := by
        simp only [V, filter_eq_empty_iff]
        exact fun X _ h => hd h.1
      rw [this]
      simp only [card_empty, Nat.cast_zero]
      positivity
  calc _ ≤ (#(T.biUnion V) : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ p ∈ T, (#(V p) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _p ∈ T, (2 : ℝ) ^ (n * n) * (1 / 2) ^ (k * n) := sum_le_sum hV
    _ = #T * (2 ^ (n * n) * (1 / 2) ^ (k * n)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

theorem prob_proposed_le (k n : ℕ) :
    prob (n := n) (proposed k) ≤ 2 * (k + 1) * n ^ (k + 1) * (1 / 2) ^ (k * n) := by
  have h2 : #{X : Matrix (Fin n) (Fin n) Bool | zeroOrEqualRows k (X.map bit)ᵀ} =
      #{X : Matrix (Fin n) (Fin n) Bool | zeroOrEqualRows k (X.map bit)} := by
    refine card_bij' (fun X _ => Xᵀ) (fun X _ => Xᵀ) ?_ ?_ ?_ ?_
    · exact fun X hX => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2⟩
    · exact fun X hX => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2⟩
    · exact fun X _ => transpose_transpose X
    · exact fun X _ => transpose_transpose X
  have hc : (#{X : Matrix (Fin n) (Fin n) Bool | zeroOrEqualRows k (X.map bit)} : ℝ) ≤
      (k + 1) * n ^ (k + 1) * (2 ^ (n * n) * (1 / 2) ^ (k * n)) := card_zeroOrEqual k n
  have hu : (#{X : Matrix (Fin n) (Fin n) Bool | proposed k (X.map bit)} : ℝ) ≤
      #{X : Matrix (Fin n) (Fin n) Bool | zeroOrEqualRows k (X.map bit)} +
      #{X : Matrix (Fin n) (Fin n) Bool | zeroOrEqualRows k (X.map bit)ᵀ} := by
    have : ({X : Matrix (Fin n) (Fin n) Bool | proposed k (X.map bit)} : Finset _) ⊆
        ({X : Matrix (Fin n) (Fin n) Bool | zeroOrEqualRows k (X.map bit)} : Finset _) ∪
        ({X : Matrix (Fin n) (Fin n) Bool | zeroOrEqualRows k (X.map bit)ᵀ} : Finset _) := by
      intro X hX
      rcases (mem_filter.1 hX).2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ X, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ X, h⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  rw [h2] at hu
  unfold prob
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hu
    _ ≤ (k + 1) * n ^ (k + 1) * (2 ^ (n * n) * (1 / 2) ^ (k * n)) +
        (k + 1) * n ^ (k + 1) * (2 ^ (n * n) * (1 / 2) ^ (k * n)) := by gcongr
    _ = _ := by ring

/-! ## The equal pairs -/

theorem prob_pairs_eq (k n : ℕ) :
    prob (n := n) (equalPairs k) = (#{X : Bits n | some_paired k X} : ℝ) / 2 ^ (n * n) := by
  have h (X : Bits n) : equalPairs k (Matrix.map X bit) ↔ some_paired k X :=
    exists_congr fun e => ⟨fun h j i => bit_injective (h i j), fun h i j => congrArg bit (h j i)⟩
  unfold prob
  simp only [← h]
  rfl

def mainTerm (k n : ℕ) : ℝ :=
  (n.descFactorial (2 * k) : ℝ) / (2 ^ k * k !) * (1 / 2) ^ (k * n)

theorem ratio_bounds (k n : ℕ) (hn : 2 * k ≤ n) :
    1 - (n : ℝ) ^ (4 * k) * (1 / 2) ^ n ≤ prob (n := n) (equalPairs k) / mainTerm k n ∧
      prob (n := n) (equalPairs k) / mainTerm k n ≤ 1 := by
  obtain ⟨hu, hl⟩ := union_bounds k n
  have hL : (0 : ℝ) < n.descFactorial (2 * k) := by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  have hLn : (n.descFactorial (2 * k) : ℝ) ≤ n ^ (2 * k) := by
    exact_mod_cast Nat.descFactorial_le_pow n (2 * k)
  have hm : 0 < mainTerm k n := by unfold mainTerm; positivity
  rw [prob_pairs_eq]
  set L : ℝ := (n.descFactorial (2 * k) : ℝ)
  set U : ℝ := (#{X : Bits n | some_paired k X} : ℝ)
  have hc : (0 : ℝ) < 2 ^ k * k ! := by positivity
  push_cast at hu hl
  have hmain : mainTerm k n * ((2 ^ k * k !) * 2 ^ (n * n)) = L * (2 ^ (n * n) * (1 / 2) ^ (k * n)) := by
    unfold mainTerm
    field_simp
    rfl
  have hE : (0 : ℝ) < 2 ^ (n * n) := by positivity
  constructor
  · rw [le_div_iff₀ hm, le_div_iff₀ hE]
    have hL2 : L ^ 2 ≤ (n : ℝ) ^ (4 * k) := by
      calc L ^ 2 ≤ ((n : ℝ) ^ (2 * k)) ^ 2 := by gcongr
        _ = _ := by rw [← pow_mul]; congr 1; ring
    have h3 : L ^ 3 * (2 ^ (n * n) * (1 / 2) ^ ((k + 1) * n)) ≤
        (n : ℝ) ^ (4 * k) * (1 / 2) ^ n * (L * (2 ^ (n * n) * (1 / 2) ^ (k * n))) := by
      have : L ^ 3 * (2 ^ (n * n) * (1 / 2) ^ ((k + 1) * n)) =
          L ^ 2 * ((1 / 2) ^ n * (L * (2 ^ (n * n) * (1 / 2) ^ (k * n)))) := by
        rw [add_mul, pow_add, one_mul]
        ring
      rw [this, mul_assoc]
      gcongr
    refine le_of_mul_le_mul_left ?_ hc
    calc _ = (1 - (n : ℝ) ^ (4 * k) * (1 / 2) ^ n) * (mainTerm k n * ((2 ^ k * k !) * 2 ^ (n * n))) := by
          ring
      _ = L * (2 ^ (n * n) * (1 / 2) ^ (k * n)) -
          (n : ℝ) ^ (4 * k) * (1 / 2) ^ n * (L * (2 ^ (n * n) * (1 / 2) ^ (k * n))) := by
          rw [hmain]; ring
      _ ≤ _ := by linarith
  · rw [div_le_one hm, div_le_iff₀ hE]
    refine le_of_mul_le_mul_left ?_ hc
    calc _ ≤ _ := hu
      _ = _ := by rw [← hmain]; ring

theorem equal_pairs_probability (k : ℕ) :
    Tendsto (fun n : ℕ => prob (n := n) (equalPairs k) / mainTerm k n) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 1 - (n : ℝ) ^ (4 * k) * (1 / 2) ^ n) atTop (𝓝 1) := by
    have := tendsto_pow_const_mul_const_pow_of_abs_lt_one (4 * k) (r := (1 / 2 : ℝ))
      (by rw [abs_of_pos] <;> norm_num)
    simpa using this.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * k)] with n hn using (ratio_bounds k n hn).1
  · filter_upwards [eventually_ge_atTop (2 * k)] with n hn using (ratio_bounds k n hn).2

theorem proposed_share (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, 0 < prob (n := n) (corank k) ∧
      prob (n := n) (proposed k) / prob (n := n) (corank k) ≤ C * (n : ℝ) ^ (1 - k : ℤ) := by
  refine ⟨2 * (k + 1) * (2 * (2 ^ k * k ! * 2 ^ (2 * k))), by positivity, ?_⟩
  have hhalf := (equal_pairs_probability k).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hhalf, eventually_ge_atTop (4 * k)] with n hn hnk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : ((n : ℝ) / 2) ^ (2 * k) ≤ n.descFactorial (2 * k) := by
    have h1 : ((n + 1 - 2 * k : ℕ) : ℝ) ^ (2 * k) ≤ n.descFactorial (2 * k) := by
      exact_mod_cast Nat.pow_sub_le_descFactorial n (2 * k)
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) h1
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n ≤ (n + 1 - 2 * k) * 2)
  have hm : 0 < mainTerm k n := by
    unfold mainTerm
    have : (0 : ℝ) < n.descFactorial (2 * k) := lt_of_lt_of_le (by positivity) hL
    positivity
  have hq : (0 : ℝ) < (1 / 2) ^ (k * n) := by positivity
  have hlow : (n : ℝ) ^ (2 * k) / (2 * (2 ^ k * k ! * 2 ^ (2 * k))) * (1 / 2) ^ (k * n) ≤
      prob (n := n) (corank k) := by
    rw [lt_div_iff₀ hm] at hn
    calc _ = 1 / 2 * (((n : ℝ) / 2) ^ (2 * k) / (2 ^ k * k !) * (1 / 2) ^ (k * n)) := by
          rw [div_pow (n : ℝ) 2 (2 * k)]; field_simp
      _ ≤ 1 / 2 * mainTerm k n := by unfold mainTerm; gcongr
      _ ≤ prob (n := n) (equalPairs k) := hn.le
      _ ≤ _ := prob_mono fun M => (corank_of_event k M).2
  have hpos : 0 < prob (n := n) (corank k) := lt_of_lt_of_le (by positivity) hlow
  refine ⟨hpos, ?_⟩
  rw [div_le_iff₀ hpos]
  have hz : (n : ℝ) ^ (1 - k : ℤ) * n ^ (2 * k) = n ^ (k + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hn0.ne', ← zpow_natCast]
    congr 1
    push_cast
    ring
  calc _ ≤ _ := prob_proposed_le k n
    _ = 2 * (k + 1) * (2 * (2 ^ k * k ! * 2 ^ (2 * k))) * (n : ℝ) ^ (1 - k : ℤ) *
        ((n : ℝ) ^ (2 * k) / (2 * (2 ^ k * k ! * 2 ^ (2 * k))) * (1 / 2) ^ (k * n)) := by
        rw [← hz]; field_simp
    _ ≤ _ := by gcongr

theorem suggestion_fails (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => prob (n := n) (proposed k) / prob (n := n) (corank k)) atTop (𝓝 0) := by
  obtain ⟨C, -, h⟩ := proposed_share k hk
  have h0 : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (1 - k : ℤ)) atTop (𝓝 0) := by
    have := ((tendsto_zpow_atTop_zero (𝕜 := ℝ) (by omega : (1 - k : ℤ) < 0)).comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · exact Eventually.of_forall fun n => by unfold prob; positivity
  · filter_upwards [h] with n hn using hn.2

end FiniteMath.LawPairs
