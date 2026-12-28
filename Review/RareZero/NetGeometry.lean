module

public import Review.Tikhomirov.Lattice5.Corollary

@[expose] public section

/-!
# Distribution-independent geometry of the rounded net

The permutation and box arguments use only incompressibility, a positive
scale, and coordinatewise approximation. They are proved here without a
Bernoulli-specific special-vector structure, so they apply to the actual
ternary rounded vector.
-/

namespace RareZero

open Finset Tikhomirov Tikhomirov.Lattice5

noncomputable section

variable {n : ℕ}

theorem rounded_special_permutation (hn : 2 ≤ n) {δ ν T₀ : ℝ}
    (hT : 0 < T₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hν : 0 < ν)
    {x : Fin n → ℝ} (hx : x ∈ Incomp n δ ν) {Y : Fin n → ℤ}
    (hclose : ∀ i, |Real.sqrt n / T₀ * x i - (Y i : ℝ)| ≤ 1) :
    ∃ σ ∈ sortPerms n,
      (∀ i : Fin n, (i : ℝ) + 1 ≤ δ * n → ν / T₀ - 1 < |(Y (σ i) : ℝ)|) ∧
      (∀ j : ℕ, (j : ℝ) ≤ Real.logb 2 (δ * n) →
        ∀ i : Fin n, (2 : ℝ) ^ (-(j : ℝ)) * δ * n < (i : ℝ) + 1 →
          |(Y (σ i) : ℝ)| ≤ (2 : ℝ) ^ (((j : ℝ) + 1) / 2) / (Real.sqrt δ * T₀) + 1) := by
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hδn : 0 < δ * n := mul_pos hδ hnpos
  have hx' : x ∈ sphere n ∧ x ∉ Comp n δ ν := hx
  have hm : ⌊δ * n⌋₊ ≤ n := by
    have h := mul_le_mul_of_nonneg_right hδ1 hnpos.le
    rw [one_mul] at h
    exact Nat.floor_le_of_le h
  obtain ⟨σ, hσmem, hσ⟩ := exists_mem_sortPerms (fun k => x k ^ 2) hm
  refine ⟨σ, hσmem, ?_, ?_⟩
  · intro i hi
    have him : (i : ℕ) < ⌊δ * n⌋₊ := by
      have h : ((i : ℕ) + 1 : ℕ) ≤ ⌊δ * n⌋₊ := Nat.le_floor (by push_cast; exact hi)
      omega
    have hsort : ∀ a b : Fin n, (a : ℕ) < ⌊δ * n⌋₊ → ⌊δ * n⌋₊ ≤ (b : ℕ) →
        x (σ b) ^ 2 ≤ x (σ a) ^ 2 := by
      have h0 := hσ 0
      rw [pow_zero, Nat.div_one] at h0
      exact h0
    have hgt : ν ^ 2 / n < x (σ i) ^ 2 :=
      sq_gt_of_incomp hx hν.le σ (Nat.floor_le hδn.le) hn0 hsort i him
    exact lt_abs_of_lt_sq hn0 hT hgt (hclose (σ i))
  · intro j hj i hi
    have h2j : (2 : ℝ) ^ j ≤ δ * n := by
      have h := (Real.le_logb_iff_rpow_le (by norm_num) hδn).mp hj
      rw [Real.rpow_natCast] at h
      exact h
    have hpow : (0 : ℝ) < 2 ^ j := by positivity
    have hi' : δ * n / 2 ^ j < (i : ℝ) + 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at hi
      calc δ * n / 2 ^ j = ((2 : ℝ) ^ j)⁻¹ * δ * n := by ring
        _ < (i : ℝ) + 1 := hi
    have hu1 : 1 ≤ δ * n / 2 ^ j := by
      rw [le_div_iff₀ hpow]
      linarith
    have hfl : ⌊δ * n / (2 : ℝ) ^ j⌋₊ = ⌊δ * n⌋₊ / 2 ^ j := by
      have h := Nat.floor_div_natCast (δ * n) (2 ^ j)
      rw [Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    obtain ⟨l, hl⟩ : ∃ l : ℕ, ⌊δ * n / (2 : ℝ) ^ j⌋₊ = l := ⟨_, rfl⟩
    have hl1 : (1 : ℝ) ≤ l := by
      have h : 0 < ⌊δ * n / (2 : ℝ) ^ j⌋₊ := Nat.floor_pos.mpr hu1
      rw [hl] at h
      have h' : 1 ≤ l := h
      exact_mod_cast h'
    have hl_gt : δ * n / 2 ^ j < (l : ℝ) + 1 := by
      have h := Nat.lt_floor_add_one (δ * n / (2 : ℝ) ^ j)
      rw [hl] at h
      exact h
    have hl_le : (l : ℝ) ≤ δ * n / 2 ^ j := by
      have h := Nat.floor_le (le_trans zero_le_one hu1)
      rw [hl] at h
      exact h
    have hli : l ≤ (i : ℕ) := by
      have h : ((l : ℕ) : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have h' := Nat.cast_lt.mp h
      omega
    have hsort : ∀ a b : Fin n, (a : ℕ) < l → l ≤ (b : ℕ) →
        x (σ b) ^ 2 ≤ x (σ a) ^ 2 := by
      have h0 := hσ j
      rw [← hfl, hl] at h0
      exact h0
    have h1 := sq_le_of_sphere hx'.1 σ hsort i hli
    have hR0 : 0 ≤ (2 : ℝ) ^ (((j : ℝ) + 1) / 2) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    have hR2 : ((2 : ℝ) ^ (((j : ℝ) + 1) / 2)) ^ 2 = 2 ^ (j + 1) := by
      have h := rpow_half_sq (j + 1)
      rw [Nat.cast_add, Nat.cast_one] at h
      exact h
    refine abs_le_of_sq_le hn0 hT hδ hR0 ?_ (hclose (σ i))
    rw [hR2, le_div_iff₀ hδn]
    have h2l : δ * n ≤ 2 ^ j * (2 * (l : ℝ)) := by
      have h3 : δ * n / 2 ^ j ≤ 2 * (l : ℝ) := by linarith
      rw [div_le_iff₀ hpow] at h3
      linarith
    have hx0 : 0 ≤ x (σ i) ^ 2 := sq_nonneg _
    calc x (σ i) ^ 2 * (δ * n) ≤ x (σ i) ^ 2 * (2 ^ j * (2 * (l : ℝ))) :=
          mul_le_mul_of_nonneg_left h2l hx0
      _ = 2 ^ (j + 1) * ((l : ℝ) * x (σ i) ^ 2) := by ring
      _ ≤ 2 ^ (j + 1) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 ^ (j + 1) := mul_one _


/-- A rounded incompressible vector lies in the same canonical box after
one of at most16^n permutations. -/
theorem rounded_box_permutation (hn : 2 ≤ n) {δ ν T T₀ : ℝ}
    (hδn : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hT : 0 < T)
    {x : Fin n → ℝ} (hx : x ∈ Incomp n δ ν)
    (hT2 : T / 2 ≤ T₀) (hT1 : T₀ ≤ T) {Y : Fin n → ℤ}
    (hclose : ∀ i, |Real.sqrt n / T₀ * x i - (Y i : ℝ)| ≤ 1) :
    ∃ σ ∈ sortPerms n, ∀ i : Fin n, Y (σ i) ∈ boxA n δ ν T i := by
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hδ : 0 < δ := lt_of_lt_of_le (div_pos one_pos hnpos) hδn
  have hδn0 : 0 < δ * n := mul_pos hδ hnpos
  have h1δn : 1 ≤ δ * n := by
    rw [div_le_iff₀ hnpos] at hδn
    exact hδn
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hx' : x ∈ sphere n ∧ x ∉ Comp n δ ν := hx
  obtain ⟨σ, hσmem, hlow, hup⟩ :=
    rounded_special_permutation hn (by linarith) hδ (by linarith) hν hx hclose
  have hT0 : 0 < T₀ := by linarith
  have hνT : ν / T ≤ ν / T₀ := by
    rw [div_le_div_iff₀ hT hT0]
    exact mul_le_mul_of_nonneg_left hT1 hν.le
  refine ⟨σ, hσmem, fun i => ?_⟩
  unfold boxA
  split_ifs with h0 h1
  · -- the first coordinate
    have hi0 : (i : ℝ) = 0 := by exact_mod_cast h0
    rw [mem_sdiff]
    refine ⟨mem_boxRange ?_, not_mem_boxHole ?_⟩
    · exact first_coordinate_le hx'.1 hT hT2 (σ i) (hclose (σ i))
    · have h := hlow i (by rw [hi0]; linarith)
      linarith
  · -- `i > δ n`
    have h := hup 0 (by rw [Nat.cast_zero]; exact Real.logb_nonneg (by norm_num) h1δn) i
      (by rw [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul]; exact h1)
    rw [Nat.cast_zero, zero_add] at h
    refine mem_boxRange ?_
    have h2 := div_threshold_le (R := (2 : ℝ) ^ ((1 : ℝ) / 2))
      (Real.rpow_pos_of_pos (by norm_num) _).le hsδ hT hT2
    rw [← sqrt_eight] at h2
    linarith
  · -- the blocks `2^{-j} δ n < i ≤ 2^{-j+1} δ n`
    have h1' : (i : ℝ) + 1 ≤ δ * n := not_lt.mp h1
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hspec := blockIndex_spec (δ := δ) (n := n) (i := (i : ℕ) + 1) (Nat.succ_pos _)
      (by push_cast; exact h1')
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, blockIndex δ n ((i : ℕ) + 1) = J + 1 := ⟨_, rfl⟩
    rw [hJ]
    rw [hJ, Nat.add_sub_cancel] at hspec
    push_cast at hspec
    obtain ⟨hs1, hs2⟩ := hspec
    have hP : (0 : ℝ) < 2 ^ J := by positivity
    have h2J : (2 : ℝ) ^ (J + 1) ≤ δ * n := by
      have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ (i : ℝ) + 1 by linarith) hP.le
      rw [pow_succ]
      linarith
    have hlog : ((J + 1 : ℕ) : ℝ) ≤ Real.logb 2 (δ * n) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hδn0, Real.rpow_natCast]
      exact h2J
    have hidx : (2 : ℝ) ^ (-((J + 1 : ℕ) : ℝ)) * δ * n < (i : ℝ) + 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have hP' : (0 : ℝ) < 2 ^ (J + 1) := by positivity
      calc ((2 : ℝ) ^ (J + 1))⁻¹ * δ * n = δ * n / 2 ^ (J + 1) := by ring
        _ < (i : ℝ) + 1 := by
            rw [div_lt_iff₀ hP']
            linarith
    have hupJ := hup (J + 1) hlog i hidx
    rw [mem_sdiff]
    refine ⟨mem_boxRange ?_, not_mem_boxHole ?_⟩
    · have h2 := div_threshold_le (R := (2 : ℝ) ^ ((((J + 1 : ℕ) : ℝ) + 1) / 2))
        (Real.rpow_pos_of_pos (by norm_num) _).le hsδ hT hT2
      rw [two_mul_rpow_half] at h2
      linarith
    · have h := hlow i h1'
      linarith

end

end RareZero
