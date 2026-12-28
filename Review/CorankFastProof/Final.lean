module

public import Review.CorankFastProof.Choose
public import Review.CorankExtraProof.Explicit

@[expose] public section

/-! # Joining the ranges -/

noncomputable section
namespace CorankFast
open CorankExtra CorankExtra.Explicit

variable {m n k u : ℕ}

lemma clog_facts (hu : 16 ≤ u) : 4 ≤ Nat.clog 2 u ∧ u ≤ 2^Nat.clog 2 u ∧ Nat.clog 2 u ≤ u :=
  ⟨le_trans (by decide) (Nat.clog_mono_right 2 hu), Nat.le_pow_clog (by norm_num) u,
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le⟩

/-- Few missing dimensions. -/
theorem small (hu : 16 ≤ u) (hN : 2^64*u^2*Nat.clog 2 u + k ≤ n) (hk : 2^55*u*k ≤ n) :
    Sparse.tail ℝ n k ≤ (2:ℝ)^(-(1 - 5/(u:ℝ))*n*k) := by
  obtain ⟨h4, h2, h1⟩ := clog_facts hu
  exact tail_small ℝ hu h2 h4 (fun N k hk hN hkN => spare_le ℝ hu h4 h1 hk hN hkN) hN hk

/-- The condition under which the loss is at most `7/u`. -/
def Ready (n k u : ℕ) : Prop :=
  2^61*(u:ℝ)^2 ≤ Real.logb 2 n ∨
    (2^66*u^2*Nat.clog 2 u ≤ n ∧ (k:ℝ) ≤ n/(2^56*u))

lemma five_six (c : ℝ) (hc : c ≤ 6) :
    (2:ℝ)^(-(1 - c/(u:ℝ))*n*k) ≤ (2:ℝ)^(-(1 - 6/(u:ℝ))*n*k) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 : c/(u:ℝ) ≤ 6/u := div_le_div_of_nonneg_right hc (Nat.cast_nonneg u)
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n:ℝ)*k)
  linarith

lemma power_of_log {x : ℕ} (hx : 0 < x) (h : (x:ℝ) ≤ Real.logb 2 n) : 2^x ≤ n := by
  have hn : (0:ℝ) < n := by
    refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero ?_)
    rintro rfl
    rw [Nat.cast_zero, Real.logb_zero] at h
    have : (0:ℝ) < x := by exact_mod_cast hx
    linarith
  have h1 := (Real.le_logb_iff_rpow_le (by norm_num) hn).mp h
  rw [Real.rpow_natCast] at h1
  exact_mod_cast h1

/-- The binary tail, with the condition stated for `n + 1` as well. -/
theorem binary (hu : 16 ≤ u) {l : ℕ} (hl : Ready l k u) (hln : l ≤ n + 1) (hk : 1 ≤ k)
    (hkn : k ≤ n) : u ≤ n ∧ Sparse.tail ℝ n k ≤ (2:ℝ)^(-(1 - 6/(u:ℝ))*n*k) := by
  have huR : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  obtain ⟨h4, h2, h1⟩ := clog_facts hu
  rcases hl with hl | ⟨hl, hlk⟩
  · have hpow : 2^(2^61*u^2) ≤ n + 1 :=
      (power_of_log (by positivity) (by push_cast; linarith)).trans hln
    have hu2 : 16*u ≤ u^2 := by rw [pow_two]; exact Nat.mul_le_mul_right u hu
    have hcut : 2^(35*(2^55*u^2 + 3)) ≤ n := by
      have h1 : 35*(2^55*u^2+3)+1 ≤ 2^61*u^2 := by omega
      have h2 := (Nat.pow_le_pow_right (n := 2) (by decide) h1).trans hpow
      rw [pow_succ] at h2
      have h3 : 1 ≤ 2^(35*(2^55*u^2 + 3)) := Nat.one_le_two_pow
      omega
    have hcube : 2^65*(u*u*u) ≤ n := by
      refine le_trans ?_ hcut
      have hx : u ≤ 2^u := Nat.lt_two_pow_self.le
      calc 2^65*(u*u*u) ≤ 2^65*(2^u*2^u*2^u) := by gcongr
        _ = 2^(65+(u+u+u)) := by rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have hun : u ≤ n := by
      have : u ≤ u*u*u := by
        calc u = 1*1*u := by ring
          _ ≤ u*u*u := by gcongr <;> omega
      omega
    refine ⟨hun, ?_⟩
    rcases le_or_gt (2^55*u*k) n with h | h
    · refine (small hu ?_ h).trans (five_six 5 (by norm_num))
      have h5 : 2^64*u^2*Nat.clog 2 u ≤ 2^64*(u*u*u) := by
        calc 2^64*u^2*Nat.clog 2 u ≤ 2^64*u^2*u := Nat.mul_le_mul_left _ h1
          _ = _ := by ring
      have h6 : k ≤ u*k := Nat.le_mul_of_pos_left k (by omega)
      have e : 2^55*u*k = 2^55*(u*k) := by ring
      omega
    · have hQ : 16 ≤ 2^55*u^2 := by omega
      refine (LargeCorank.tail ℝ hQ hcut hkn).trans ?_
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h1 : (n:ℝ) ≤ 2^55*u*k := by exact_mod_cast h.le
      have h3 : 3/((2^55*u^2 : ℕ):ℝ)*(n:ℝ)^2 ≤ 6/u*(n*k) := by
        push_cast
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) huR]
        have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * (u:ℝ) * n)
        have h5 : 0 ≤ 2^55*(u:ℝ)^2*(n*k) := by positivity
        nlinarith
      linarith
  · have hlk' : 2^56*u*k ≤ l := by
      rw [le_div_iff₀ (by positivity)] at hlk
      have : (2^56*(u:ℝ)*k) ≤ l := by linarith
      exact_mod_cast this
    have e1 : 2^56*u*k = 2^56*(u*k) := by ring
    have e2 : 2^55*u*k = 2^55*(u*k) := by ring
    have e3 : 2^66*u^2*Nat.clog 2 u = 2^66*(u^2*Nat.clog 2 u) := by ring
    have e4 : 2^64*u^2*Nat.clog 2 u = 2^64*(u^2*Nat.clog 2 u) := by ring
    have h6 : k ≤ u*k := Nat.le_mul_of_pos_left k (by omega)
    have h7 : u ≤ u^2*Nat.clog 2 u :=
      (Nat.le_self_pow two_ne_zero u).trans (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨by omega, (small hu ?_ ?_).trans (five_six 5 (by norm_num))⟩ <;> omega

theorem square_signs (hu : 16 ≤ u) (hl : Ready n k u) (hk : 1 ≤ k) (hkn : k < n) :
    Corank.signProbability ℝ n k ≤ (2:ℝ)^(-(1 - 7/(u:ℝ))*n*k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have huR0 : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  rw [Corank.sign_law ℝ (by omega)]
  obtain ⟨hun, hb⟩ := binary hu hl le_rfl hk (by omega : k ≤ n)
  refine hb.trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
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

theorem faster_signs (hu : 16 ≤ u) (hn : Ready n k u) (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) :
    Within n k (7 / u) (exact (signs m n) k) ∧ Within n k (7 / u) (tail (signs m n) k) := by
  have h := square_signs hu hn hk (hkm.trans_le hmn)
  obtain ⟨hl, he, hs⟩ := SignRectangle.sandwich ℝ hk hkm hmn
  rw [signs_exact hkm.le, signs_tail hkm.le]
  exact ⟨within (by omega) hk hl (he.trans (hs.trans h)), within (by omega) hk (hl.trans he)
    (hs.trans h)⟩

theorem faster_bits (hu : 16 ≤ u) (hn : Ready n k u) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    Within n k (7 / u) (exact (bits m n) k) ∧ Within n k (7 / u) (tail (bits m n) k) := by
  have h := (binary hu hn (Nat.le_succ n) hk (hkm.trans hmn)).2
  have hl := bits_exact_lower hk hkm hmn
  have he := bits_exact_le m n k
  have hs := (bits_square_upper k hmn).trans ((bits_square n k).trans_le h)
  have h67 : 6/(u:ℝ) ≤ 7/u := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg u)
  exact ⟨(within (by omega) hk hl (he.trans hs)).mono h67,
    (within (by omega) hk (hl.trans he) hs).mono h67⟩

/-- The four probabilities of the rectangle theorem. -/
def All (m n k : ℕ) (δ : ℝ) : Prop :=
  (k < m → Within n k δ (exact (signs m n) k) ∧ Within n k δ (tail (signs m n) k)) ∧
    Within n k δ (exact (bits m n) k) ∧ Within n k δ (tail (bits m n) k)

lemma All.mono {δ ε : ℝ} (h : All m n k δ) (hd : δ ≤ ε) : All m n k ε :=
  ⟨fun hk => ⟨(h.1 hk).1.mono hd, (h.1 hk).2.mono hd⟩, h.2.1.mono hd, h.2.2.mono hd⟩

theorem all_ready (hu : 16 ≤ u) (hn : Ready n k u) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    All m n k (7/u) :=
  ⟨fun h => faster_signs hu hn hk h hmn, faster_bits hu hn hk hkm hmn⟩

lemma prob_le_one {S : Set (Mat m n)} (hS : S.ncard ≠ 0) (E : Mat m n → Prop) : prob S E ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (Set.sep_subset S E) (Set.finite_of_ncard_ne_zero hS)

/-- Without any condition the loss is at most one. -/
theorem all_one (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) : All m n k 1 := by
  have h1 {p : ℝ} (hp : p ≤ 1) : p ≤ (2:ℝ)^(-(1-(1:ℝ))*n*k) := by simpa using hp
  have hb : (bits m n).ncard ≠ 0 := by rw [bits_card]; positivity
  have hs : (signs m n).ncard ≠ 0 := by rw [signs_card]; positivity
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨hl, he, -⟩ := SignRectangle.sandwich ℝ hk h hmn
    rw [← signs_exact h.le] at hl he
    rw [← signs_tail h.le] at he
    exact ⟨within (by omega) hk hl (h1 (prob_le_one hs _)),
      within (by omega) hk (hl.trans he) (h1 (prob_le_one hs _))⟩
  · have hl := bits_exact_lower hk hkm hmn
    exact ⟨within (by omega) hk hl (h1 (prob_le_one hb _)),
      within (by omega) hk (hl.trans (bits_exact_le m n k)) (h1 (prob_le_one hb _))⟩

/-- Rounding the reciprocal of a positive number. -/
lemma round {w : ℝ} (hw : 0 < w) {P : Prop} (hbig : 1 ≤ 16*w → P)
    (hsmall : ∀ u : ℕ, 16 ≤ u → (u:ℝ)*w ≤ 1 → 7/(u:ℝ) ≤ 14*w → P) : P := by
  by_cases h : 16 ≤ ⌊1/w⌋₊
  · have h1 : (⌊1/w⌋₊ : ℝ) ≤ 1/w := Nat.floor_le (by positivity)
    have h2 := Nat.lt_floor_add_one (1/w)
    have h3 : (16:ℝ) ≤ (⌊1/w⌋₊ : ℝ) := by exact_mod_cast h
    refine hsmall _ h ((le_div_iff₀ hw).mp h1) ?_
    rw [div_lt_iff₀ hw] at h2
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · apply hbig
    have h2 := Nat.lt_floor_add_one (1/w)
    have h3 : (⌊1/w⌋₊ : ℝ) + 1 ≤ 16 := by exact_mod_cast (show ⌊1/w⌋₊ + 1 ≤ 16 by omega)
    exact ((div_lt_iff₀ hw).mp (h2.trans_le h3)).le

lemma log_ge_one (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (show 0 < n by omega)), Real.rpow_one]
  exact_mod_cast hn

theorem order_uniform (hn : 2 ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    All m n k (2^35 / √(Real.logb 2 n)) := by
  have hL := log_ge_one hn
  set L := Real.logb 2 n with hLd
  have hs : 0 < √L := Real.sqrt_pos.mpr (by linarith)
  have hsq : √L^2 = L := Real.sq_sqrt (by linarith)
  refine round (w := 2^31/√L) (by positivity) (fun h => ?_) (fun u hu h1 h2 => ?_)
  · exact (all_one hk hkm hmn).mono (h.trans (le_of_eq (by ring)))
  · refine (all_ready hu (Or.inl ?_) hk hkm hmn).mono (h2.trans ?_)
    · rw [← mul_div_assoc, div_le_one hs] at h1
      have h3 := pow_le_pow_left₀ (by positivity) h1 2
      rw [hsq] at h3
      nlinarith [sq_nonneg (u:ℝ)]
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hs.le

lemma clog_le (hu : 16 ≤ u) (hun : u ≤ n) : (Nat.clog 2 u : ℝ) ≤ 2 * Real.logb 2 n := by
  have hL := log_ge_one (show 2 ≤ n by omega)
  have h1 : (Nat.clog 2 u : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast Nat.clog_mono_right 2 hun
  have h2 : 2^(Nat.clog 2 n).pred < n := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
  have h3 : (((Nat.clog 2 n).pred : ℕ):ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (show 0 < n by omega)),
      Real.rpow_natCast]
    exact_mod_cast h2.le
  have h4 : (Nat.clog 2 n : ℝ) ≤ ((Nat.clog 2 n).pred : ℕ) + 1 := by
    have : Nat.clog 2 n ≤ (Nat.clog 2 n).pred + 1 := by
      rw [Nat.pred_eq_sub_one]; omega
    exact_mod_cast this
  linarith

theorem order_small (hn : 2 ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    All m n k (2^60 * ((k:ℝ)/n + √(Real.logb 2 n / n))) := by
  have hL := log_ge_one hn
  set L := Real.logb 2 n with hLd
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  set z := √(L/n) with hz
  have hz0 : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hsq : z^2 = L/n := Real.sq_sqrt (by positivity)
  have hy : 0 < (k:ℝ)/n := by positivity
  refine round (w := 2^56*((k:ℝ)/n + z)) (by positivity) (fun h => ?_) (fun u hu h1 h2 => ?_)
  · exact (all_one hk hkm hmn).mono (h.trans (le_of_eq (by ring)))
  · have huR : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have h3 : (u:ℝ)*(2^56*((k:ℝ)/n)) ≤ 1 := by
      have : 0 ≤ (u:ℝ)*(2^56*z) := by positivity
      linarith
    have h4 : (u:ℝ)*(2^34*z) ≤ 1 := by
      have h5 : 0 ≤ (u:ℝ)*(2^56*((k:ℝ)/n)) := by positivity
      have h6 : 0 ≤ (u:ℝ)*z := by positivity
      linarith
    have h5 : 2^56*(u:ℝ)*k ≤ n := by
      have e : (u:ℝ)*(2^56*((k:ℝ)/n)) = 2^56*u*k/n := by ring
      rw [e, div_le_one hnR] at h3
      exact h3
    have hun : u ≤ n := by
      have h6 : 2^56*u*k ≤ n := by exact_mod_cast h5
      calc u ≤ 2^56*u*k := by
            have : u ≤ u*k := Nat.le_mul_of_pos_right u hk
            have e : 2^56*u*k = 2^56*(u*k) := by ring
            omega
        _ ≤ n := h6
    refine (all_ready hu (Or.inr ⟨?_, ?_⟩) hk hkm hmn).mono (h2.trans ?_)
    · have h7 := pow_le_pow_left₀ (by positivity) h4 2
      have e : ((u:ℝ)*(2^34*z))^2 = 2^68*u^2*L/n := by rw [mul_pow, mul_pow, hsq]; ring
      rw [e, one_pow, div_le_one hnR] at h7
      have h8 := clog_le hu hun
      have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 2^66*(u:ℝ)^2)
      have h10 : 2^66*(u:ℝ)^2*(Nat.clog 2 u) ≤ n := by
        have : 0 ≤ (u:ℝ)^2*L := by positivity
        linarith
      exact_mod_cast h10
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · have : 0 ≤ (k:ℝ)/n + z := by positivity
      linarith

end CorankFast
