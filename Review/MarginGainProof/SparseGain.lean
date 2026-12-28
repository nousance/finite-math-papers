module

public import Review.MarginGainProof.Sparse

@[expose] public section

/-! # Excluding sparse vectors in a square -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood Module
open scoped Classical

/-- The column space of the table minus p contains a nonzero vector with entries -1, 0, 1 and at
most τn nonzero entries. -/
def SparseCol {n : ℕ} (τ p : ℝ) (X : Table n n) : Prop :=
  ∃ w y : Fin n → ℝ, w ≠ 0 ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ (#{i | w i ≠ 0} : ℝ) ≤ τ * n ∧
    ∀ i, ∑ j, ((if X i j then 1 else 0) - p) * y j = w i

/-- A vector of the column space is orthogonal to the relations and sums to zero. -/
lemma col_orth {n a : ℕ} {p : ℝ} (hn : 0 < n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : Reg a a X) {w y : Fin n → ℝ}
    (hw : ∀ i, ∑ j, ((if X i j then 1 else 0) - p) * y j = w i) {v : Fin n → ℝ} {q : ℝ}
    (hv : ∀ j, ∑ i, (if X i j then v i else 0) = q) : ∑ i, w i * v i = 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : n * q = p * n * ∑ i, v i := by
    calc (n : ℝ) * q = ∑ j : Fin n, ∑ i, (if X i j then v i else 0) := by simp [hv]
      _ = ∑ i, (a : ℝ) * v i := by
          rw [sum_comm]; apply sum_congr rfl; intro i _
          rw [← reg.1 i]; push_cast; rw [sum_mul]
          apply sum_congr rfl; intro j _; cases X i j <;> simp
      _ = _ := by rw [← mul_sum, ha]
  have e2 : q = p * ∑ i, v i := by
    have : (n : ℝ) * q = n * (p * ∑ i, v i) := by rw [e1]; ring
    exact mul_left_cancel₀ n0.ne' this
  calc ∑ i, w i * v i = ∑ j, y j * (∑ i, (if X i j then v i else 0) - p * ∑ i, v i) := by
        simp only [← hw, sum_mul, mul_sub, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl; intro j _
        rw [← sum_sub_distrib]
        apply sum_congr rfl; intro i _
        split_ifs <;> ring
    _ = 0 := by simp only [hv, ← e2, sub_self, mul_zero, sum_const_zero]

lemma entropy_mono {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) : Real.binEntropy η ≤ Real.binEntropy p := by
  have mono := Real.binEntropy_strictMonoOn.monotoneOn
  by_cases h : p ≤ 1 / 2
  · exact mono ⟨hη.le, by norm_num at hη1 ⊢; linarith⟩ ⟨by linarith, by norm_num at h ⊢; linarith⟩ p1
  · rw [← Real.binEntropy_one_sub p]
    push Not at h
    exact mono ⟨hη.le, by norm_num at hη1 ⊢; linarith⟩ ⟨by linarith, by norm_num at h ⊢; linarith⟩ (by linarith)

/-- Squares all of whose relations have both parities often and whose centered column space contains
a sparse vector. -/
theorem sparse_gain {η τ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hτ : 0 < τ) (hτ1 : τ < 1 / 2)
    (gap : Real.binEntropy τ + τ * Real.log 2 < Real.binEntropy η) {k : ℕ} (k1 : 1 ≤ k) :
    ∃ c₀ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      (#{X : Table n n | Reg a a X ∧ n - (tab ℚ X).rank ≤ k ∧ LongRel k (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + k) X ∧ SparseCol τ p X} : ℝ) ≤
        (#{X : Table n n | Reg a a X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₀ * n) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = Real.binEntropy η - (Real.binEntropy τ + τ * Real.log 2) := ⟨_, rfl⟩
  have γ0 : 0 < γ := by rw [hγ]; linarith
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨δ, hδ'⟩ : ∃ δ, δ = min (1 / 4) (γ / (4 * (k + 1))) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ']; positivity
  have hδ1 : δ < 1 / 2 := by rw [hδ']; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ2 : δ * (k + 1) ≤ γ / 4 := by
    have : δ ≤ γ / (4 * (k + 1)) := by rw [hδ']; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨n₁, H⟩ := square_use hη hη1 hδ hδ1 (show 0 < γ / 4 by positivity) (k + 1)
  refine ⟨γ / 2, by positivity, max n₁ (max 1 (2 * k)), ?_⟩
  intro n hn p p1 p2 a ha
  have n0 : 0 < n := by omega
  have n0r : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨h, hh⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  have h1 : h ≤ 1 := hh ▸ entropy_le_one p
  have h2 : Real.binEntropy η ≤ h := hh ▸ entropy_mono hη hη1 p1 p2
  have hp0 : 0 ≤ h := by rw [hh]; linarith [entropy_lower hη p1 p2]
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table n n | Reg a a X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  obtain ⟨B, hB⟩ : ∃ x, x = Tt * Real.exp (-((1 - δ) * (k + 1 : ℕ) * n * h) + γ / 4 * n) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  let 𝒲 : Finset (Fin n → SignType) := {w | (#{i | w i ≠ 0} : ℝ) ≤ τ * n}
  have room : ∀ w ∈ 𝒲, ∃ K₀ : Finset (Fin n), #K₀ = k ∧ ∀ i ∈ K₀, w i = 0 := by
    intro w hw
    have h3 := (mem_filter.1 hw).2
    have h4 : (#{i | w i ≠ 0} : ℝ) ≤ 1 / 2 * n := h3.trans (by gcongr)
    have h5 : #{i | w i ≠ 0} * 2 ≤ n := by
      have : (#{i | w i ≠ 0} : ℝ) * 2 ≤ n := by linarith
      exact_mod_cast this
    have h6 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => w i ≠ 0)
    rw [card_univ, Fintype.card_fin] at h6
    obtain ⟨K₀, hK, cK⟩ := exists_subset_card_eq (s := univ.filter fun i => ¬ w i ≠ 0) (n := k) (by omega)
    exact ⟨K₀, cK, fun i hi => not_not.1 (mem_filter.1 (hK hi)).2⟩
  choose! K₀ cK zK using room
  let G : (Fin n → SignType) → Finset (Table n n) := fun w =>
    if ∀ i₁, ∃ i₂, i₂ ≠ i₁ ∧ w i₂ ≠ 0 then univ.filter fun X => Reg a a X ∧ OneRel (Orth (K₀ w) w) X else ∅
  have each : ∀ w ∈ 𝒲, (#(G w) : ℝ) ≤ B := by
    intro w hw
    simp only [G]
    split_ifs with two
    · have := H n (k + 1) (by omega) le_rfl p p1 p2 a ha (Orth (K₀ w) w) (fun s hs => orth_count _ (cK w hw) w (zK w hw) two s hs)
      rw [← hT, ← hh, ← hB] at this
      exact this
    · rw [card_empty, Nat.cast_zero]; exact B0
  have sub : ({X : Table n n | Reg a a X ∧ n - (tab ℚ X).rank ≤ k ∧ LongRel k (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ + k) X ∧ SparseCol τ p X} : Finset _) ⊆ 𝒲.biUnion G := by
    intro X hX
    obtain ⟨-, reg, hD, long, w, y, w0, wt, wc, wy⟩ := mem_filter.1 hX
    let w' : Fin n → SignType := fun i => SignType.sign (w i)
    have e : ∀ i, ((w' i : ℤ) : ℝ) = w i := by
      intro i; simp only [w']
      rcases wt i with h | h | h <;> rw [h] <;> simp
    have nz : ∀ i, w' i ≠ 0 ↔ w i ≠ 0 := by intro i; simp only [w', ne_eq, sign_eq_zero_iff]
    have mw : w' ∈ 𝒲 := by
      refine mem_filter.2 ⟨mem_univ _, le_trans (le_of_eq ?_) wc⟩
      congr 2; ext i; simp only [mem_filter, mem_univ, true_and]; exact nz i
    have s0 : ∑ i, w i = 0 := by
      have := col_orth n0 ha reg wy (v := fun _ => 1) (q := a) (by
        intro j; rw [← reg.2 j]; push_cast; apply sum_congr rfl; intro i _; cases X i j <;> simp)
      simpa using this
    have two : ∀ i₁, ∃ i₂, i₂ ≠ i₁ ∧ w' i₂ ≠ 0 := by
      intro i₁
      by_contra hc
      push Not at hc
      have z : ∀ i, i ≠ i₁ → w i = 0 := fun i hi => by by_contra h; exact (nz i).2 h (hc i hi)
      have : w i₁ = 0 := by rw [← s0]; exact (sum_eq_single i₁ (fun i _ hi => z i hi) (by simp)).symm
      apply w0; funext i
      by_cases hi : i = i₁
      · rw [hi]; exact this
      · exact z i hi
    obtain ⟨v, vz, v1, vb, q, vq⟩ := prescribed_zeros k1 X reg hD long (K₀ w') (cK w' mw)
    refine mem_biUnion.2 ⟨w', mw, ?_⟩
    simp only [G]; rw [ite_eq_left two]
    obtain ⟨i₂, hi₂⟩ : (K₀ w').Nonempty := card_pos.1 (by rw [cK w' mw]; omega)
    refine mem_filter.2 ⟨mem_univ _, reg, v, ⟨i₂, vz i₂ hi₂⟩, v1, vb, ⟨q, vq⟩, fun s _ => ⟨fun i hi => ?_, ?_, ?_⟩⟩
    · show red s (v i) = 0
      rw [vz i hi, map_zero]
    · obtain ⟨i₁, h1⟩ := v1; exact ⟨i₁, by show red s (v i₁) = 1; rw [h1, map_one]⟩
    · have o := col_orth n0 ha reg wy (v := fun i => (((v i : OddQ) : ℚ) : ℝ)) (q := ((q : ℚ) : ℝ)) (by
        intro j; rw [← vq j]; push_cast; apply sum_congr rfl; intro i _; split_ifs <;> simp)
      have o' : ∑ i, ((w' i : ℤ) : OddQ) * v i = 0 := by
        apply Subtype.ext
        have : ((((∑ i, ((w' i : ℤ) : OddQ) * v i : OddQ) : ℚ)) : ℝ) = 0 := by
          rw [← o, AddSubmonoidClass.coe_finsetSum, Rat.cast_sum]
          apply sum_congr rfl; intro i _
          rw [← e i]
          show ((((w' i : ℤ) : ℚ) * ((v i : OddQ) : ℚ) : ℚ) : ℝ) = _
          rw [Rat.cast_mul, Rat.cast_intCast]
        exact_mod_cast this
      have := congrArg (red s) o'
      rw [map_sum, map_zero] at this
      rw [← this]; apply sum_congr rfl; intro i _
      rw [map_mul, map_intCast]
  calc _ ≤ ∑ w ∈ 𝒲, (#(G w) : ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _w ∈ 𝒲, B := sum_le_sum each
    _ = #𝒲 * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (n * (Real.binEntropy τ + τ * Real.log 2)) * B := by gcongr; exact sparse_card hτ hτ1.le n
    _ = Tt * Real.exp (n * (Real.binEntropy τ + τ * Real.log 2) + (-((1 - δ) * (k + 1 : ℕ) * n * h) + γ / 4 * n)) := by
        rw [hB, Real.exp_add (n * (Real.binEntropy τ + τ * Real.log 2))]; ring
    _ ≤ _ := by
        rw [← hT, ← hh]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) Tt0
        push_cast
        have a1 : δ * (k + 1) * h ≤ γ / 4 * 1 := by gcongr
        have a2 : δ * (k + 1) * h * n ≤ γ / 4 * 1 * n := by gcongr
        have a3 : (Real.binEntropy τ + τ * Real.log 2) * n ≤ (h - γ) * n := by gcongr; linarith
        linarith

end MarginGain
