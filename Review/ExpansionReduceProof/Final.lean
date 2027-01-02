module

public import Review.ExpansionReduceProof.Union

@[expose] public section

/-! # Counting the union: the expansion and the exact defect -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSquare

open Finset Filter Module Topology Matrix ExpansionTermsReduction ExpansionReduceSteps
open scoped Classical

variable {m n d k : ℕ} {ρ δ : ℕ → ℝ} {θ : ℝ}

/-- The finite set of listed spaces. -/
def L (hθ : 1/2 ≤ θ) (m d : ℕ) : Finset (Relations m) := (listed_finite hθ m d).toFinset

theorem mem_L {hθ : 1/2 ≤ θ} {H : Relations m} : H ∈ L hθ m d ↔ H ∈ listed θ m d :=
  Set.Finite.mem_toFinset _

theorem finsum_L (hθ : 1/2 ≤ θ) (m d : ℕ) (f : Relations m → ℝ) :
    ∑ᶠ H ∈ listed θ m d, f H = ∑ H ∈ L hθ m d, f H :=
  finsum_mem_eq_finite_toFinset_sum f _

theorem card_L (hθ : 1/2 ≤ θ) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n j : ℕ,
    ((L hθ (n - j) d).card : ℝ) ≤ C * ((n : ℝ) + 1) ^ (8 * d) := by
  obtain ⟨C, hC⟩ := listed_card hθ d
  refine ⟨C, Nat.cast_nonneg C, fun n j => ?_⟩
  have h1 : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
  calc ((L hθ (n - j) d).card : ℝ) ≤ ((C * (n - j + 1) ^ (8 * d) : ℕ) : ℝ) := by
        exact_mod_cast hC (n - j)
    _ ≤ _ := by
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (Nat.cast_nonneg C)

/-- Two witnesses on one side, for all large `n`. -/
theorem same_side_ev (h : Regime ρ δ) (d : ℕ) {b : ℝ} (hb : (1/2) ^ (d + 1) < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (H H' : Relations m), finrank ℝ H = d → finrank ℝ H' = d →
      H ≠ H' → pr (ρ n) (δ n) {x : Draw m n | Witness H (real x) ∧ Witness H' (real x)} ≤ b ^ n := by
  filter_upwards [large h (d + 1) hb] with n hn m H H' hH hH' hne
  refine (same_side_le (h.law n) hH hH' hne).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (atom_nonneg (h.law n)) _) hn.2.2 n

/-- Two listed witnesses on opposite sides, for all large `n`. -/
theorem opposite_ev (h : Regime ρ δ) (d : ℕ) (hθ : 1/2 ≤ θ) {b : ℝ} (hb : ((1/2) ^ d) ^ 2 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ H ∈ listed θ n d, ∀ H' ∈ listed θ n d,
      pr (ρ n) (δ n) {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)ᵀ} ≤ C * b ^ n := by
  have hb0 : 0 < b := lt_of_le_of_lt (by positivity) hb
  have hp : (1/2 : ℝ) ^ d < √b := (Real.lt_sqrt (by positivity)).mpr hb
  have hp0 : 0 < √b := Real.sqrt_pos.mpr hb0
  have hpp : √b * √b = b := Real.mul_self_sqrt hb0.le
  refine ⟨((max 1 (√b)⁻¹) ^ (8 * d)) ^ 2, by positivity, ?_⟩
  filter_upwards [large h d hp] with n hn H hH H' hH'
  have hl := h.law n
  have hI := active_le hθ hH
  have hJ := active_le hθ hH'
  refine (opposite_cell hl hH.1 hH'.1).trans ?_
  have ha0 : 0 ≤ atom (ρ n) (δ n) ^ d := pow_nonneg (atom_nonneg hl) d
  have h1 : (atom (ρ n) (δ n) ^ d) ^ (n - (active H').card) ≤ (max 1 (√b)⁻¹) ^ (8 * d) * √b ^ n :=
    (pow_le_pow_left₀ ha0 hn.2.2 _).trans (pow_shift hp0 (Nat.sub_le _ _) (by omega))
  have h2 : (atom (ρ n) (δ n) ^ d) ^ (n - (active H).card) ≤ (max 1 (√b)⁻¹) ^ (8 * d) * √b ^ n :=
    (pow_le_pow_left₀ ha0 hn.2.2 _).trans (pow_shift hp0 (Nat.sub_le _ _) (by omega))
  calc _ ≤ ((max 1 (√b)⁻¹) ^ (8 * d) * √b ^ n) * ((max 1 (√b)⁻¹) ^ (8 * d) * √b ^ n) :=
        mul_le_mul h1 h2 (pow_nonneg ha0 _) (by positivity)
    _ = _ := by
        have h3 : b ^ n = √b ^ n * √b ^ n := by rw [← mul_pow, hpp]
        rw [h3]
        ring

/-- The sum of the masses of the listed spaces. -/
theorem mass_sum_rate (h : Regime ρ δ) (j d : ℕ) (hθ : 1/2 ≤ θ) :
    Rate ((1/2) ^ d) fun n => ∑ H ∈ L hθ (n - j) d, mass (ρ n) (δ n) H ^ n := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  have hb0 : 0 ≤ b := le_trans (by positivity) hb1.le
  obtain ⟨C, hC0, hC⟩ := card_L hθ d
  filter_upwards [large h d hb1, poly_absorb hb0 hb2 C (8 * d)] with n h1 h2
  have hl := h.law n
  refine le_trans ?_ h2
  calc ∑ H ∈ L hθ (n - j) d, mass (ρ n) (δ n) H ^ n ≤ ∑ H ∈ L hθ (n - j) d, b ^ n :=
        sum_le_sum fun H hH => pow_le_pow_left₀ (mass_nonneg hl H)
          ((mass_le hl H (mem_L.mp hH).1).trans h1.2.2) n
    _ = (L hθ (n - j) d).card * b ^ n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC n j) (by positivity)

theorem sq_poly (n d : ℕ) : (((n : ℝ) + 1) ^ (8 * d)) ^ 2 = ((n : ℝ) + 1) ^ (16 * d) := by
  rw [← pow_mul]
  congr 1
  omega

/-- The expansion for `m = n - j` rows with `j ≥ 1`, by the first two Bonferroni bounds. -/
theorem rect_expansion (h : Regime ρ δ) {j : ℕ} (hj : 1 ≤ j) (d : ℕ) (hθ : 1/2 ≤ θ) :
    Rate (θ * (1/2) ^ d) fun n => |pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
      ∑ H ∈ L hθ (n - j) d, mass (ρ n) (δ n) H ^ n| := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  have hpos : (0 : ℝ) < (1/2) ^ d := by positivity
  have hb0 : 0 < b := lt_of_le_of_lt (mul_nonneg (by linarith) hpos.le) hb1
  have hhalf : (1/2 : ℝ) ^ (d + 1) < b := by
    rw [pow_succ]
    nlinarith
  obtain ⟨C, hC0, hC⟩ := card_L hθ d
  filter_upwards [rect_rate h hj d hθ b hb1, same_side_ev h d hhalf,
    poly_absorb hb0.le hb2 (1 + C ^ 2) (16 * d)] with n h1 h2 h3
  have hl := h.law n
  have h4 := expansion_bound hl (L hθ (n - j) d)
    (fun H => {x : Draw (n - j) n | Witness H (real x)}) {x | (real x).rank + d ≤ n - j}
    {x | (real x).rank + d ≤ n - j ∧ ¬ HasListed θ d (real x)} (β := b ^ n) (by positivity) ?_ ?_ ?_
  · have h5 : ∑ H ∈ L hθ (n - j) d, pr (ρ n) (δ n) {x : Draw (n - j) n | Witness H (real x)} =
        ∑ H ∈ L hθ (n - j) d, mass (ρ n) (δ n) H ^ n := sum_congr rfl fun H _ => witness_pr _ _ H
    rw [h5] at h4
    refine h4.trans (le_trans ?_ h3)
    have hbn : (0 : ℝ) ≤ b ^ n := by positivity
    have hone : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (16 * d) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsq : ((L hθ (n - j) d).card : ℝ) ^ 2 ≤ C ^ 2 * ((n : ℝ) + 1) ^ (16 * d) := by
      rw [← sq_poly, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hC n j) 2
    calc _ ≤ ((n : ℝ) + 1) ^ (16 * d) * b ^ n + C ^ 2 * ((n : ℝ) + 1) ^ (16 * d) * b ^ n :=
          add_le_add (h1.trans (le_mul_of_one_le_left hbn hone)) (mul_le_mul_of_nonneg_right hsq hbn)
      _ = _ := by ring
  · intro H hH x hx
    have h5 := Witness.rank hx
    rw [(mem_L.mp hH).1] at h5
    exact h5
  · intro x hx
    by_cases hW : HasListed θ d (real x)
    · obtain ⟨H, hH, hW⟩ := hW
      exact Or.inl ⟨H, mem_L.mpr hH, hW⟩
    · exact Or.inr ⟨hx, hW⟩
  · intro H hH H' hH' hne
    exact h2 _ H H' (mem_L.mp hH).1 (mem_L.mp hH').1 hne

/-- The expansion for square matrices and `d ≥ 2`. The witnesses on the two sides are counted
separately, and those on opposite sides meet with base at most `a_d²`. -/
theorem square_expansion (h : Regime ρ δ) (hd : 2 ≤ d) (hθ : 1/2 ≤ θ) :
    Rate (θ * (1/2) ^ d) fun n => |pr (ρ n) (δ n) {x : Draw n n | (real x).rank + d ≤ n} -
      2 * ∑ H ∈ L hθ n d, mass (ρ n) (δ n) H ^ n| := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  have hpos : (0 : ℝ) < (1/2) ^ d := by positivity
  have hb0 : 0 < b := lt_of_le_of_lt (mul_nonneg (by linarith) hpos.le) hb1
  have hhalf : (1/2 : ℝ) ^ (d + 1) < b := by
    rw [pow_succ]
    nlinarith
  have hsq : ((1/2 : ℝ) ^ d) ^ 2 < b := by
    refine lt_of_le_of_lt ?_ hhalf
    have h1 : (1/2 : ℝ) ^ d ≤ 1/2 := by
      calc (1/2 : ℝ) ^ d ≤ (1/2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1/2 := pow_one _
    calc ((1/2 : ℝ) ^ d) ^ 2 = (1/2) ^ d * (1/2) ^ d := sq _
      _ ≤ (1/2) ^ d * (1/2) := mul_le_mul_of_nonneg_left h1 hpos.le
      _ = (1/2) ^ (d + 1) := (pow_succ _ _).symm
  obtain ⟨C, hC0, hC⟩ := card_L hθ d
  obtain ⟨C₁, hC₁, hopp⟩ := opposite_ev h d hθ hsq
  filter_upwards [square_rate h hd hθ b hb1, same_side_ev h d hhalf, hopp,
    poly_absorb hb0.le hb2 (1 + 4 * C ^ 2 * (1 + C₁)) (16 * d)] with n h1 h2 h3 h4
  have hl := h.law n
  have hbn : (0 : ℝ) ≤ b ^ n := by positivity
  let S : Finset (Bool × Relations n) := univ ×ˢ L hθ n d
  let E : Bool × Relations n → Set (Draw n n) := fun q =>
    bif q.1 then {x | Witness q.2 (real x)} else {x | Witness q.2 (real x)ᵀ}
  have h5 := expansion_bound hl S E {x | (real x).rank + d ≤ n} {x | Residual θ d (real x)}
    (β := (1 + C₁) * b ^ n) (by positivity) ?_ ?_ ?_
  · have h6 : ∑ q ∈ S, pr (ρ n) (δ n) (E q) = 2 * ∑ H ∈ L hθ n d, mass (ρ n) (δ n) H ^ n := by
      rw [sum_product, Fintype.sum_bool, two_mul]
      congr 1
      · exact sum_congr rfl fun H _ => witness_pr _ _ H
      · exact sum_congr rfl fun H _ => witness_pr_transpose _ _ H
    rw [h6] at h5
    refine h5.trans (le_trans ?_ h4)
    have hone : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (16 * d) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hS : (S.card : ℝ) = 2 * (L hθ n d).card := by
      rw [card_product, card_univ, Fintype.card_bool]
      push_cast
      rfl
    have hcard : ((L hθ n d).card : ℝ) ≤ C * ((n : ℝ) + 1) ^ (8 * d) := hC n 0
    have hsq' : (S.card : ℝ) ^ 2 ≤ 4 * C ^ 2 * ((n : ℝ) + 1) ^ (16 * d) := by
      rw [hS, ← sq_poly]
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
      nlinarith
    have h7 : (S.card : ℝ) ^ 2 * ((1 + C₁) * b ^ n) ≤
        4 * C ^ 2 * ((n : ℝ) + 1) ^ (16 * d) * ((1 + C₁) * b ^ n) :=
      mul_le_mul_of_nonneg_right hsq' (by positivity)
    calc _ ≤ ((n : ℝ) + 1) ^ (16 * d) * b ^ n +
          4 * C ^ 2 * ((n : ℝ) + 1) ^ (16 * d) * ((1 + C₁) * b ^ n) :=
          add_le_add (h1.trans (le_mul_of_one_le_left hbn hone)) h7
      _ = _ := by ring
  · rintro ⟨s, H⟩ hq x hx
    have hH := (mem_L.mp (mem_product.mp hq).2).1
    cases s
    · have h6 := Witness.rank (show Witness H (real x)ᵀ from hx)
      rw [Matrix.rank_transpose, hH] at h6
      exact h6
    · have h6 := Witness.rank (show Witness H (real x) from hx)
      rw [hH] at h6
      exact h6
  · intro x hx
    by_cases hW : HasListed θ d (real x)
    · obtain ⟨H, hH, hW⟩ := hW
      exact Or.inl ⟨(true, H), mem_product.mpr ⟨mem_univ _, mem_L.mpr hH⟩, hW⟩
    by_cases hW' : HasListed θ d (real x)ᵀ
    · obtain ⟨H, hH, hW'⟩ := hW'
      exact Or.inl ⟨(false, H), mem_product.mpr ⟨mem_univ _, mem_L.mpr hH⟩, hW'⟩
    · exact Or.inr ⟨hx, hW, hW'⟩
  · rintro ⟨s, H⟩ hq ⟨s', H'⟩ hq' hne
    have hH := mem_L.mp (mem_product.mp hq).2
    have hH' := mem_L.mp (mem_product.mp hq').2
    have hle1 : b ^ n ≤ (1 + C₁) * b ^ n := by nlinarith
    have hle2 : C₁ * b ^ n ≤ (1 + C₁) * b ^ n := by nlinarith
    cases s <;> cases s'
    · have hne' : H ≠ H' := fun hn => hne (by rw [hn])
      refine le_trans (le_of_eq ?_) ((h2 n H H' hH.1 hH'.1 hne').trans hle1)
      exact pr_transpose (ρ n) (δ n) {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)}
    · rw [Set.inter_comm]
      exact (h3 H' hH' H hH).trans hle2
    · exact (h3 H hH H' hH').trans hle2
    · have hne' : H ≠ H' := fun hn => hne (by rw [hn])
      exact (h2 n H H' hH.1 hH'.1 hne').trans hle1

/-- The expansion in both regimes. -/
theorem expansion_rate {j d : ℕ} {a : ℝ} (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2)
    (hθ : 1/2 ≤ θ) (h : Regime ρ δ) :
    Rate (θ * (1/2) ^ d) fun n => |pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
      a * ∑ H ∈ L hθ (n - j) d, mass (ρ n) (δ n) H ^ n| := by
  rcases hreg with ⟨hj, -, rfl⟩ | ⟨rfl, hd, rfl⟩
  · simpa only [one_mul] using rect_expansion h hj d hθ
  · exact square_expansion h hd hθ

/-- The tail at the next defect, from the expansion at that defect. -/
theorem tail_rate {j d : ℕ} {a : ℝ} (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2)
    (h : Regime ρ δ) :
    Rate ((1/2) ^ (d + 1)) fun n => pr (ρ n) (δ n)
      {x : Draw (n - j) n | (real x).rank + (d + 1) ≤ n - j} := by
  have hθ : (1/2 : ℝ) ≤ 1/2 := le_rfl
  have hreg' : 1 ≤ j ∧ 1 ≤ d + 1 ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d + 1 ∧ a = 2 := by
    rcases hreg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, by omega, h3⟩
    · exact Or.inr ⟨h1, by omega, h3⟩
  have hpos : (0 : ℝ) < (1/2) ^ (d + 1) := by positivity
  have h1 := (expansion_rate hreg' hθ h).le (show (1/2 : ℝ) * (1/2) ^ (d + 1) ≤ (1/2) ^ (d + 1) by
    nlinarith)
  have h2 := (mass_sum_rate h j (d + 1) hθ).poly hpos.le
    (fun n => sum_nonneg fun H _ => pow_nonneg (mass_nonneg (h.law n) H) n) a 0
  refine (Rate.add hpos.le h1 h2).mono (Eventually.of_forall fun n => ?_)
  have h3 := le_abs_self (pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + (d + 1) ≤ n - j} -
    a * ∑ H ∈ L hθ (n - j) (d + 1), mass (ρ n) (δ n) H ^ n)
  simp only [pow_zero, mul_one]
  linarith

/-- The expansion for the exact defect, by subtraction. -/
theorem exact_rate {j d : ℕ} {a : ℝ} (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2)
    (hθ : 1/2 ≤ θ) (h : Regime ρ δ) :
    Rate (θ * (1/2) ^ d) fun n => |pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d = n - j} -
      a * ∑ H ∈ L hθ (n - j) d, mass (ρ n) (δ n) H ^ n| := by
  have hpos : (0 : ℝ) < (1/2) ^ d := by positivity
  have hB : 0 ≤ θ * (1/2) ^ d := mul_nonneg (by linarith) hpos.le
  have h1 := expansion_rate hreg hθ h
  have h2 := (tail_rate hreg h).le (show (1/2 : ℝ) ^ (d + 1) ≤ θ * (1/2) ^ d by
    rw [pow_succ]
    nlinarith)
  refine (Rate.add hB h1 h2).mono (Eventually.of_forall fun n => ?_)
  have h3 := pr_union_add_inter (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d = n - j}
    {x | (real x).rank + (d + 1) ≤ n - j}
  have h4 : {x : Draw (n - j) n | (real x).rank + d = n - j} ∪ {x | (real x).rank + (d + 1) ≤ n - j} =
      {x | (real x).rank + d ≤ n - j} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  have h5 : {x : Draw (n - j) n | (real x).rank + d = n - j} ∩ {x | (real x).rank + (d + 1) ≤ n - j} =
      ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  have h6 : pr (ρ n) (δ n) (∅ : Set (Draw (n - j) n)) = 0 := by simp [pr]
  rw [h4, h5, h6, add_zero] at h3
  have h7 := pr_nonneg (h.law n) {x : Draw (n - j) n | (real x).rank + (d + 1) ≤ n - j}
  obtain ⟨h8, h9⟩ := abs_le.mp (le_refl |pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
    a * ∑ H ∈ L hθ (n - j) d, mass (ρ n) (δ n) H ^ n|)
  rw [abs_le]
  constructor <;> linarith

/-- Two witnesses on opposite sides, summed over all pairs of listed spaces. -/
theorem opposite_rate (h : Regime ρ δ) (d : ℕ) (hθ : 1/2 ≤ θ) :
    Rate (((1/2) ^ d) ^ 2) fun n => ∑ H ∈ L hθ n d, ∑ H' ∈ L hθ n d,
      pr (ρ n) (δ n) {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)ᵀ} := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  have hb0 : 0 ≤ b := le_trans (by positivity) hb1.le
  obtain ⟨C, hC0, hC⟩ := card_L hθ d
  obtain ⟨C₁, hC₁, hopp⟩ := opposite_ev h d hθ hb1
  filter_upwards [hopp, poly_absorb hb0 hb2 (C ^ 2 * C₁) (16 * d)] with n h1 h2
  refine le_trans ?_ h2
  have hcard : ((L hθ n d).card : ℝ) ≤ C * ((n : ℝ) + 1) ^ (8 * d) := hC n 0
  calc ∑ H ∈ L hθ n d, ∑ H' ∈ L hθ n d,
        pr (ρ n) (δ n) {x : Draw n n | Witness H (real x) ∧ Witness H' (real x)ᵀ}
      ≤ ∑ H ∈ L hθ n d, ∑ H' ∈ L hθ n d, C₁ * b ^ n :=
        sum_le_sum fun H hH => sum_le_sum fun H' hH' => h1 H (mem_L.mp hH) H' (mem_L.mp hH')
    _ = ((L hθ n d).card : ℝ) ^ 2 * (C₁ * b ^ n) := by
        simp only [sum_const, nsmul_eq_mul]
        ring
    _ ≤ (C * ((n : ℝ) + 1) ^ (8 * d)) ^ 2 * (C₁ * b ^ n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
    _ = _ := by
        rw [mul_pow, sq_poly]
        ring

/-- A random row lies in the span of `k` given vectors with probability at most `p^(n - k)`. -/
theorem span_wm {ρ δ : ℝ} (h : IsLaw ρ δ) (g : Fin k → Fin n → ℝ) :
    wm ρ δ (fun y : Fin n → Fin 3 => (fun i => letter (y i)) ∈ Submodule.span ℝ (Set.range g)) ≤
      atom ρ δ ^ (n - k) := by
  let A : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => g a i
  have h1 := finrank_leftKer A
  rw [Fintype.card_fin] at h1
  have h2 : A.rank ≤ k := Matrix.rank_le_width A
  have h3 : wm ρ δ (fun y : Fin n → Fin 3 => (fun i => letter (y i)) ∈
      Submodule.span ℝ (Set.range g)) ≤ mass ρ δ (leftKer A) := by
    refine wm_mono h fun y hy u hu => ?_
    let F : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, u i • LinearMap.proj i
    have hF (v : Fin n → ℝ) : F v = ∑ i, u i * v i := by simp [F]
    have h4 : Submodule.span ℝ (Set.range g) ≤ F.ker := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hF]
      exact mem_leftKer.mp hu a
    have h5 := LinearMap.mem_ker.mp (h4 hy)
    rwa [hF] at h5
  refine h3.trans ((mass_le h (leftKer A) rfl).trans ?_)
  exact pow_le_pow_of_le_one (atom_nonneg h) (atom_le_one h) (by omega)

end FiniteMath.Verification.ExpansionReduceSquare
end
