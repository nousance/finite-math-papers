module

public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.Threshold
public import Review.Tikhomirov.Lattice5.Basic
public import Review.Tikhomirov.Lattice5.Sorting
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-!
# Lemma 5.4: special permutations

`specialPermutationsWith_holds`: Lemma 5.4 of Tikhomirov's paper
(TeX 1810-1821) in the form `Statements.specialPermutationsWith C₅₃ c₅₃ 16`,
for arbitrary values `C₅₃`, `c₅₃` of the constants of Lemma 5.3 (they enter
only through the predicate `IsSpv`, of which only the first property,
`‖(√n/T) x - Y‖_∞ ≤ 1`, is used). The universal constant is `C₅₄ = 16`.

The set of permutations is `sortPerms n` of `Sorting.lean`; it depends on `n`
only, as in the paper's statement (the paper's proof builds it from `⌊δ n⌋`,
TeX 1826-1832). Given `x ∈ Incomp_n(δ, ν)`, the permutation `σ` is one that
sorts `i ↦ x_i²` at the scales `⌊δ n⌋ / 2^j`; `⌊δ n⌋ / 2^j = ⌊2^{-j} δ n⌋`
(`Nat.floor_div_natCast`), which are the cardinalities of TeX 1828.

The two coordinate bounds (TeX 1816-1819), as proved here:

* `sq_gt_of_incomp`: for `i ≤ δ n` (1-based), `x_{σ(i)}² > ν²/n`. The paper
  (TeX 1847-1850) writes `∑_{ℓ > δn} x_{σ(ℓ)}² ≥ ν²` and concludes a strict
  inequality for one term. With `Comp_n(δ, ν)` defined by `‖x - y‖ ≤ ν`
  (TeX 335-337, `Comp` in `Defs.lean`) incompressibility gives the strict
  `∑_{ℓ > δn} x_{σ(ℓ)}² > ν²` (`incomp_tail`), and the strict conclusion
  follows from at most `n` terms.
* the upper bound for `i > 2^{-j} δ n`, `2^j ≤ δ n`: with `u = 2^{-j} δ n ≥ 1`,
  `⌊u⌋ x_{σ(i)}² ≤ 1` (`sq_le_of_sphere`) and `⌊u⌋ ≥ u/2`, which is the step
  `1/√⌊u⌋ ≤ 2^{(j+1)/2}/√(δ n)` of TeX 1858-1859.

`specialPermutations_aux` is the form used by `Corollary.lean`.
-/

namespace Tikhomirov.Lattice5

open Finset

noncomputable section

variable {n : ℕ}

/-- `∑_{a < l} c = l c` over `Fin n`, for `l ≤ n`. -/
theorem sum_ite_lt {l : ℕ} (hl : l ≤ n) (c : ℝ) :
    ∑ a : Fin n, (if (a : ℕ) < l then c else 0) = l * c := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < l then c else 0) n]
  have h0 : ∑ a ∈ range n, (if a < l then c else 0)
      = ∑ _a ∈ (range n).filter (fun a => a < l), c :=
    (sum_filter (fun a => a < l) (fun _ => c)).symm
  have h : (range n).filter (fun a => a < l) = range l := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  rw [h0, h, sum_const, card_range, nsmul_eq_mul]

/-- Incompressibility, for the arrangement given by a permutation `σ`: the
coordinates of `x ∈ Incomp_n(δ, ν)` outside the first `m ≤ δ n` positions have
sum of squares greater than `ν²` (strictly). -/
theorem incomp_tail {δ ν : ℝ} {x : Fin n → ℝ} (hx : x ∈ Incomp n δ ν) (hν : 0 ≤ ν)
    (σ : Equiv.Perm (Fin n)) {m : ℕ} (hm : (m : ℝ) ≤ δ * n) :
    ν ^ 2 < ∑ b : Fin n, (if (b : ℕ) < m then 0 else x (σ b) ^ 2) := by
  have hx' : x ∈ sphere n ∧ x ∉ Comp n δ ν := hx
  by_contra hcon
  rw [not_lt] at hcon
  apply hx'.2
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ,
      ∀ k, y k = if ((σ.symm k : Fin n) : ℕ) < m then x k else 0 := ⟨_, fun _ => rfl⟩
  have hc : suppCard y ≤ m := by
    unfold suppCard
    calc _ ≤ ((univ.filter fun a : Fin n => (a : ℕ) < m).image σ).card := by
          refine card_le_card fun k hk => ?_
          rw [mem_filter] at hk
          refine mem_image.mpr ⟨σ.symm k, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.apply_symm_apply k⟩
          by_contra hlt
          apply hk.2
          rw [hy, ite_eq_right hlt]
      _ ≤ (univ.filter fun a : Fin n => (a : ℕ) < m).card := card_image_le
      _ ≤ (range m).card :=
          card_le_card_of_injOn (fun a : Fin n => (a : ℕ))
            (fun a ha => mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp ha)).2))
            (fun a _ b _ h => Fin.ext h)
      _ = m := card_range m
  have hsum : ∑ k, (x - y) k ^ 2
      = ∑ b : Fin n, (if (b : ℕ) < m then 0 else x (σ b) ^ 2) := by
    refine (Equiv.sum_comp σ (fun k => (x - y) k ^ 2)).symm.trans ?_
    refine sum_congr rfl fun b _ => ?_
    simp only [Pi.sub_apply, hy, Equiv.symm_apply_apply]
    split_ifs
    · simp
    · simp
  have h2 : l2norm (x - y) ≤ ν := by
    unfold l2norm
    rw [hsum]
    calc Real.sqrt _ ≤ Real.sqrt (ν ^ 2) := Real.sqrt_le_sqrt hcon
      _ = ν := Real.sqrt_sq hν
  exact (show x ∈ sphere n ∧ ∃ y : Fin n → ℝ, (suppCard y : ℝ) ≤ δ * n ∧ l2norm (x - y) ≤ ν
    from ⟨hx'.1, y, (Nat.cast_le.mpr hc).trans hm, h2⟩)

/-- For `x ∈ Incomp_n(δ, ν)` arranged by `σ` so that the first `m ≤ δ n`
positions carry `m` largest squares: each of them is greater than `ν²/n`
(TeX 1846-1850). -/
theorem sq_gt_of_incomp {δ ν : ℝ} {x : Fin n → ℝ} (hx : x ∈ Incomp n δ ν) (hν : 0 ≤ ν)
    (σ : Equiv.Perm (Fin n)) {m : ℕ} (hm : (m : ℝ) ≤ δ * n) (hn : 0 < n)
    (hsort : ∀ a b : Fin n, (a : ℕ) < m → m ≤ (b : ℕ) → x (σ b) ^ 2 ≤ x (σ a) ^ 2)
    (i : Fin n) (hi : (i : ℕ) < m) : ν ^ 2 / n < x (σ i) ^ 2 := by
  by_contra hcon
  rw [not_lt] at hcon
  have htail := incomp_tail hx hν σ hm
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hle : ∑ b : Fin n, (if (b : ℕ) < m then 0 else x (σ b) ^ 2)
      ≤ ∑ _b : Fin n, ν ^ 2 / n := by
    refine sum_le_sum fun b _ => ?_
    split_ifs with hb
    · positivity
    · exact (hsort i b hi (not_lt.mp hb)).trans hcon
  have hcancel : (n : ℝ) * (ν ^ 2 / n) = ν ^ 2 := by
    rw [mul_comm, div_mul_cancel₀ _ hn0]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcancel] at hle
  exact absurd htail (not_lt.mpr hle)

/-- For a unit vector arranged by `σ` so that the first `l` positions carry
`l` largest squares: `l x_{σ(i)}² ≤ 1` for every later position `i`
(TeX 1855-1856). -/
theorem sq_le_of_sphere {x : Fin n → ℝ} (hx : x ∈ sphere n) (σ : Equiv.Perm (Fin n))
    {l : ℕ}
    (hsort : ∀ a b : Fin n, (a : ℕ) < l → l ≤ (b : ℕ) → x (σ b) ^ 2 ≤ x (σ a) ^ 2)
    (i : Fin n) (hi : l ≤ (i : ℕ)) : (l : ℝ) * x (σ i) ^ 2 ≤ 1 := by
  have hx' : ∑ k, x k ^ 2 = 1 := hx
  have hsum : ∑ a : Fin n, x (σ a) ^ 2 = 1 :=
    (Equiv.sum_comp σ (fun k => x k ^ 2)).trans hx'
  have hle : ∑ a : Fin n, (if (a : ℕ) < l then x (σ i) ^ 2 else 0)
      ≤ ∑ a : Fin n, x (σ a) ^ 2 := by
    refine sum_le_sum fun a _ => ?_
    split_ifs with ha
    · exact hsort a i ha hi
    · positivity
  rw [sum_ite_lt (hi.trans i.isLt.le), hsum] at hle
  exact hle

/-- First coordinate bound of Lemma 5.4 for one coordinate (TeX 1850-1851):
`x_k² > ν²/n` and `|(√n/T) x_k - y_k| ≤ 1` give `|y_k| > ν/T - 1`. -/
theorem lt_abs_of_lt_sq {T ν xk yk : ℝ} (hn : 0 < n) (hT : 0 < T)
    (hgt : ν ^ 2 / n < xk ^ 2) (hclose : |Real.sqrt n / T * xk - yk| ≤ 1) :
    ν / T - 1 < |yk| := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have h1 : ν < Real.sqrt n * |xk| := by
    by_contra hc
    rw [not_lt] at hc
    have h2 := pow_le_pow_left₀ (mul_nonneg hsn.le (abs_nonneg xk)) hc 2
    rw [mul_pow, Real.sq_sqrt hnpos.le, sq_abs] at h2
    rw [div_lt_iff₀ hnpos] at hgt
    linarith
  have h2 : ν / T < Real.sqrt n / T * |xk| := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right hT).mpr h1
  have h3 := abs_spv_ge (div_pos hsn hT).le hclose
  linarith

/-- Second coordinate bound of Lemma 5.4 for one coordinate (TeX 1858-1859):
`x_k² ≤ R²/(δ n)` and `|(√n/T) x_k - y_k| ≤ 1` give `|y_k| ≤ R/(√δ T) + 1`. -/
theorem abs_le_of_sq_le {T δ R xk yk : ℝ} (hn : 0 < n) (hT : 0 < T) (hδ : 0 < δ)
    (hR : 0 ≤ R) (hle : xk ^ 2 ≤ R ^ 2 / (δ * n))
    (hclose : |Real.sqrt n / T * xk - yk| ≤ 1) :
    |yk| ≤ R / (Real.sqrt δ * T) + 1 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hB : 0 ≤ R / (Real.sqrt δ * Real.sqrt n) :=
    div_nonneg hR (mul_pos hsδ hsn).le
  have hBsq : (R / (Real.sqrt δ * Real.sqrt n)) ^ 2 = R ^ 2 / (δ * n) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hnpos.le]
  have h0 : xk ^ 2 ≤ (R / (Real.sqrt δ * Real.sqrt n)) ^ 2 := by
    rw [hBsq]
    exact hle
  have hx : |xk| ≤ R / (Real.sqrt δ * Real.sqrt n) := by
    have h := Real.abs_le_sqrt h0
    rw [Real.sqrt_sq hB] at h
    exact h
  have h1 := abs_spv_le (div_pos hsn hT).le hclose
  have h2 : Real.sqrt n / T * |xk| ≤ Real.sqrt n / T * (R / (Real.sqrt δ * Real.sqrt n)) :=
    mul_le_mul_of_nonneg_left hx (div_pos hsn hT).le
  have h3 : Real.sqrt n / T * (R / (Real.sqrt δ * Real.sqrt n)) = R / (Real.sqrt δ * T) := by
    rw [div_mul_div_comm,
      div_eq_div_iff (mul_pos hT (mul_pos hsδ hsn)).ne' (mul_pos hsδ hT).ne']
    ring
  linarith

/-- Positivity of the threshold in the paper's range (from `min_le_threshold`). -/
theorem threshold_pos {p L : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hL : 1 ≤ L)
    (x : Fin n → ℝ) : 0 < threshold p x L := by
  have hLpos : 0 < L := by linarith
  exact lt_of_lt_of_le (lt_min one_pos (div_pos (pow_pos (by linarith) n) hLpos))
    (min_le_threshold hp0.le (by linarith) hLpos x)

/-- **Lemma 5.4, the property of the permutations** (TeX 1813-1819): for
`x ∈ Incomp_n(δ, ν)` and any integer vector `Y` with `‖(√n/T) x - Y‖_∞ ≤ 1`,
`T = T_p(x, L)`, some `σ ∈ sortPerms n` gives both coordinate bounds. -/
theorem specialPermutations_aux (hn : 2 ≤ n) {C c p δ s ν L : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hν : 0 < ν) (hL : 1 ≤ L)
    {x : Fin n → ℝ} (hx : x ∈ Incomp n δ ν) {Y : Fin n → ℤ}
    (hY : IsSpv C c p x L s Y) :
    ∃ σ ∈ sortPerms n,
      (∀ i : Fin n, (i : ℝ) + 1 ≤ δ * n →
        ν / threshold p x L - 1 < |(Y (σ i) : ℝ)|) ∧
      (∀ j : ℕ, (j : ℝ) ≤ Real.logb 2 (δ * n) →
        ∀ i : Fin n, (2 : ℝ) ^ (-(j : ℝ)) * δ * n < (i : ℝ) + 1 →
          |(Y (σ i) : ℝ)|
            ≤ (2 : ℝ) ^ (((j : ℝ) + 1) / 2) / (Real.sqrt δ * threshold p x L) + 1) := by
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hδn : 0 < δ * n := mul_pos hδ hnpos
  have hT : 0 < threshold p x L := threshold_pos hp0 hp1 hL x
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
    exact lt_abs_of_lt_sq hn0 hT hgt (hY.close (σ i))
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
    refine abs_le_of_sq_le hn0 hT hδ hR0 ?_ (hY.close (σ i))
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

/-- **Lemma 5.4** (TeX 1810-1821) with the universal constant `C₅₄ = 16`, for
any values of the constants of Lemma 5.3. -/
theorem specialPermutationsWith_holds (C₅₃ c₅₃ : ℝ) :
    Statements.specialPermutationsWith C₅₃ c₅₃ 16 := by
  intro n hn
  refine ⟨sortPerms n, ?_, ?_⟩
  · have h := card_sortPerms_le n
    exact_mod_cast h
  · intro p δ s ν L hp0 hp1 hδ hδ1 _ _ hν _ hL x hx Y hY
    exact specialPermutations_aux hn hp0 hp1 hδ (by linarith) hν hL hx hY

/-- **Lemma 5.4** (TeX 1810-1821): the universal constant exists. -/
theorem specialPermutations_holds (C₅₃ c₅₃ : ℝ) :
    Statements.specialPermutations C₅₃ c₅₃ :=
  ⟨16, by norm_num, specialPermutationsWith_holds C₅₃ c₅₃⟩

end

end Tikhomirov.Lattice5
