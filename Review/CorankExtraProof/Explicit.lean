module

public import Review.CorankExtraProof.LargeCorank
public import Review.CorankExtraProof.Laws
public import Review.CorankExtraProof.SmallCorank

@[expose] public section

/-!
# One explicit cutoff for all deficiencies

With `Q = u 2^(210u)` the two ranges `2^(210u+1) k ≤ n` and its complement lose at most `5/u` and
`6/u`. The border for signs costs at most another `1/u`.
-/

noncomputable section
namespace CorankExtra.Explicit

variable {u m n k : ℕ}

lemma room (hu : 16 ≤ u) : 35*(u * 2^(210*u) + 3) + 1 ≤ 2^(211*u) := by
  have h42 : ∀ s, 16 ≤ s → 42*s ≤ 2^s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ s h ih => rw [pow_succ 2 s]; omega
  have hP : 1 ≤ 2^(210*u) := Nat.one_le_two_pow
  have h1 : 42*u*2^(210*u) ≤ 2^(211*u) := by
    calc 42*u*2^(210*u) ≤ 2^u * 2^(210*u) := Nat.mul_le_mul_right _ (h42 u hu)
      _ = _ := by rw [← pow_add]; congr 1; ring
  have h2 : 42*u*2^(210*u) = 35*(u*2^(210*u)) + 7*(u*2^(210*u)) := by ring
  have h3 : u ≤ u*2^(210*u) := Nat.le_mul_of_pos_right u hP
  omega

/-- The binary tail. The cutoff is stated for `n + 1` in order to serve the border as well. -/
theorem binary (hu : 16 ≤ u) (hn : 2^(2^(211*u)) ≤ n + 1) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Sparse.tail ℝ n k ≤ (2:ℝ)^(-(1 - 6/(u:ℝ))*n*k) := by
  have huR0 : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  rcases le_or_gt (2^(210*u+1) * k) n with h | h
  · refine (SmallCorank.tail ℝ hu hk h).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : 5/(u:ℝ) ≤ 6/u := div_le_div_of_nonneg_right (by norm_num) huR0.le
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n:ℝ)*k)
    linarith
  · have hP : 0 < 2^(210*u) := by positivity
    have hQ : 16 ≤ u * 2^(210*u) := hu.trans (Nat.le_mul_of_pos_right u hP)
    have hcut : 2^(35*(u * 2^(210*u) + 3)) ≤ n := by
      have h1 := (Nat.pow_le_pow_right (n := 2) (by decide) (room hu)).trans hn
      rw [pow_succ] at h1
      have h2 : 1 ≤ 2^(35*(u * 2^(210*u) + 3)) := Nat.one_le_two_pow
      omega
    refine (LargeCorank.tail ℝ hQ hcut hkn).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hPR : (0:ℝ) < 2^(210*u) := by positivity
    have h1 : (n:ℝ) ≤ 2 * 2^(210*u) * k := by
      have h2 : n ≤ 2 * 2^(210*u) * k := by rw [← pow_succ']; exact h.le
      exact_mod_cast h2
    have h3 : 3/((u * 2^(210*u) : ℕ):ℝ)*(n:ℝ)^2 ≤ 6/u*(n*k) := by
      push_cast
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) huR0]
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * (u:ℝ) * n)
      linarith
    linarith

theorem square_signs (hu : 16 ≤ u) (hn : 2^(2^(211*u)) ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    Corank.signProbability ℝ n k ≤ (2:ℝ)^(-(1 - 7/(u:ℝ))*n*k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have huR0 : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  rw [Corank.sign_law ℝ (by omega)]
  refine (binary hu hn hk (by omega)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hun : u ≤ n := by
    have h1 : u < 2^u := Nat.lt_two_pow_self
    have h2 : 2^u ≤ 2^(2^(211*u)) := by
      apply Nat.pow_le_pow_right (by decide)
      exact (show u ≤ 211*u by omega).trans (Nat.lt_two_pow_self).le
    omega
  have h1 : (1:ℝ) ≤ 1/u * n := by
    rw [one_div_mul_eq_div, one_le_div huR0]
    exact_mod_cast hun
  have h2 : (1 - 7/(u:ℝ))*((n + 1 : ℕ):ℝ) ≤ (1 - 6/(u:ℝ))*n := by
    push_cast
    have h3 : 0 ≤ 1/(u:ℝ) := by positivity
    have h4 : 7/(u:ℝ) = 7*(1/u) := by ring
    have h5 : 6/(u:ℝ) = 6*(1/u) := by ring
    rw [h4, h5]
    linarith
  have h6 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  linarith

/-- The iterated logarithm in the statement gives the double power. -/
lemma cutoff (hu : 0 < u) (hn : 211 * (u : ℝ) ≤ Real.logb 2 (Real.logb 2 n)) :
    2^(2^(211*u)) ≤ n := by
  have huR0 : (0:ℝ) < 211 * u := by positivity
  have hx0 : 0 ≤ Real.logb 2 (n:ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  have hx : 0 < Real.logb 2 (n:ℝ) := by
    refine lt_of_le_of_ne hx0 fun h => ?_
    rw [← h, Real.logb_zero] at hn
    linarith
  have hn0 : (0:ℝ) < n := by
    refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero ?_)
    rintro rfl
    simp at hx
  have h1 := (Real.le_logb_iff_rpow_le (by norm_num) hx).mp hn
  have h2 := (Real.le_logb_iff_rpow_le (by norm_num) hn0).mp h1
  have h3 : (2:ℝ)^(211*(u:ℝ)) = ((2^(211*u) : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  rw [h3, Real.rpow_natCast] at h2
  exact_mod_cast h2

def loss (n k : ℕ) (p : ℝ) : ℝ := 1 + Real.logb 2 p / ((n : ℝ) * k)

def Within (n k : ℕ) (δ p : ℝ) : Prop := 0 < p ∧ 0 ≤ loss n k p ∧ loss n k p ≤ δ

lemma within {δ p : ℝ} (hn : 0 < n) (hk : 0 < k) (hl : (2:ℝ)^(-(n:ℝ)*k) ≤ p)
    (hu : p ≤ (2:ℝ)^(-(1-δ)*n*k)) : Within n k δ p := by
  have hx : 0 < (n:ℝ) * k := by positivity
  have hp : 0 < p := (by positivity : (0:ℝ) < 2^(-(n:ℝ)*k)).trans_le hl
  have h1 := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hp).mpr hl
  have h2 := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).mpr hu
  refine ⟨hp, ?_, ?_⟩
  · unfold loss
    rw [← neg_le_iff_add_nonneg', le_div_iff₀ hx]
    linarith
  · unfold loss
    rw [← le_sub_iff_add_le', div_le_iff₀ hx]
    linarith

lemma Within.mono {δ ε p : ℝ} (h : Within n k δ p) (hδ : δ ≤ ε) : Within n k ε p :=
  ⟨h.1, h.2.1, h.2.2.trans hδ⟩

theorem explicit_signs (hu : 16 ≤ u) (hn : 211 * (u : ℝ) ≤ Real.logb 2 (Real.logb 2 n))
    (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) :
    Within n k (7 / u) (exact (signs m n) k) ∧ Within n k (7 / u) (tail (signs m n) k) := by
  have h := square_signs hu (cutoff (by omega) hn) hk (hkm.trans_le hmn)
  obtain ⟨hl, he, hs⟩ := SignRectangle.sandwich ℝ hk hkm hmn
  rw [signs_exact hkm.le, signs_tail hkm.le]
  exact ⟨within (by omega) hk hl (he.trans (hs.trans h)), within (by omega) hk (hl.trans he)
    (hs.trans h)⟩

theorem explicit_bits (hu : 16 ≤ u) (hn : 211 * (u : ℝ) ≤ Real.logb 2 (Real.logb 2 n))
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    Within n k (7 / u) (exact (bits m n) k) ∧ Within n k (7 / u) (tail (bits m n) k) := by
  have h := binary hu ((cutoff (by omega) hn).trans (Nat.le_succ n)) hk (hkm.trans hmn)
  have hl := bits_exact_lower hk hkm hmn
  have he := bits_exact_le m n k
  have hs := (bits_square_upper k hmn).trans ((bits_square n k).trans_le h)
  have h67 : 6/(u:ℝ) ≤ 7/u := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg u)
  exact ⟨(within (by omega) hk hl (he.trans hs)).mono h67,
    (within (by omega) hk (hl.trans he) hs).mono h67⟩

/-- Rounding `log₂ log₂ n / 211` down to an integer. -/
lemma order {x : ℝ} (hx : 3376 ≤ x) :
    16 ≤ ⌊x/211⌋₊ ∧ 211 * (⌊x/211⌋₊ : ℝ) ≤ x ∧ 7 / (⌊x/211⌋₊ : ℝ) ≤ 1570 / x := by
  have hx0 : 0 ≤ x/211 := by positivity
  have h1 : 16 ≤ ⌊x/211⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h2 := Nat.floor_le hx0
  have h3 := Nat.lt_floor_add_one (x/211)
  have h4 : (16:ℝ) ≤ (⌊x/211⌋₊ : ℝ) := by exact_mod_cast h1
  refine ⟨h1, by linarith, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem order_of_error (hn : 3376 ≤ Real.logb 2 (Real.logb 2 n))
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    let δ := 1570 / Real.logb 2 (Real.logb 2 n)
    (k < m → Within n k δ (exact (signs m n) k) ∧ Within n k δ (tail (signs m n) k)) ∧
    Within n k δ (exact (bits m n) k) ∧ Within n k δ (tail (bits m n) k) := by
  obtain ⟨hu, hle, hδ⟩ := order hn
  refine ⟨fun h => ?_, ?_⟩
  · have := explicit_signs hu hle hk h hmn
    exact ⟨this.1.mono hδ, this.2.mono hδ⟩
  · have := explicit_bits hu hle hk hkm hmn
    exact ⟨this.1.mono hδ, this.2.mono hδ⟩

end CorankExtra.Explicit
