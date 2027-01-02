module

public import Review.DiagonalRowsProof.Fourth

@[expose] public section

/-! # Summing over the residual rows -/

set_option autoImplicit false

noncomputable section
namespace DiagonalRows
open Finset MarginLowRank.Answer MarginPairs MarginMatch
open scoped Classical

variable {h m n a c : ℕ} {p : ℝ}

lemma rs_le (p0 : 0 ≤ p) (p1 : p ≤ 1) (U : Fin h → Fin n → Bool) (l : Fin n) : |rs p U l| ≤ h := by
  unfold rs
  rw [abs_neg]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun q _ => abs_bit p0 p1 _).trans (by simp))

lemma rs_sum (ha : (a : ℝ) = p * n) (U : Fin h → Fin n → Bool) (hU : ∀ i, U i ∈ words n a) : ∑ l, rs p U l = 0 := by
  unfold rs
  rw [sum_neg_distrib, sum_comm, sum_eq_zero fun q _ => bit_sum ha (hU q), neg_zero]

/-- The sum over the triples of residual rows. -/
lemma triple_total (R : Finset (Fin m)) (hR : 2 ≤ #R) (f : Fin m → Fin m → Fin m → ℝ) {τ ε : ℝ} (hf0 : ∀ i k, f i i k = 0)
    (hf : ∀ i ∈ R, ∀ j ∈ R, ∀ k ∈ R, i ≠ j → k ≠ i → k ≠ j → |f i j k - τ| ≤ ε) :
    |∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ R with k ≠ i ∧ k ≠ j, f i j k - #R * (#R - 1) * (#R - 2) * τ| ≤ #R * (#R - 1) * (#R - 2) * ε := by
  have one : ∀ i ∈ R, ∀ j ∈ R.erase i, |∑ k ∈ R with k ≠ i ∧ k ≠ j, f i j k - (#R - 2) * τ| ≤ (#R - 2) * ε := by
    intro i hi j hj
    obtain ⟨ji, hj'⟩ := mem_erase.1 hj
    have cd : (#(R.filter fun k => k ≠ i ∧ k ≠ j) : ℝ) = #R - 2 := by
      have : R.filter (fun k => k ≠ i ∧ k ≠ j) = (R.erase i).erase j := by ext k; simp; tauto
      rw [this, card_erase_of_mem hj, card_erase_of_mem hi, Nat.sub_sub, Nat.cast_sub (by omega)]; norm_num
    have e : ∑ k ∈ R with k ≠ i ∧ k ≠ j, f i j k - (#R - 2) * τ = ∑ k ∈ R with k ≠ i ∧ k ≠ j, (f i j k - τ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, cd]
    rw [e, ← cd, ← nsmul_eq_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun k hk => ?_)
    obtain ⟨k1, k2, k3⟩ := mem_filter.1 hk
    exact hf i hi j hj' k k1 ji.symm k2 k3
  have two : ∀ i ∈ R, |∑ j ∈ R, ∑ k ∈ R with k ≠ i ∧ k ≠ j, f i j k - (#R - 1) * (#R - 2) * τ| ≤ (#R - 1) * (#R - 2) * ε := by
    intro i hi
    have cd : (#(R.erase i) : ℝ) = #R - 1 := by rw [card_erase_of_mem hi, Nat.cast_sub (by omega)]; norm_num
    rw [← add_sum_erase R _ hi, sum_eq_zero fun k _ => hf0 i k, zero_add]
    have e : ∑ j ∈ R.erase i, ∑ k ∈ R with k ≠ i ∧ k ≠ j, f i j k - (#R - 1) * (#R - 2) * τ =
        ∑ j ∈ R.erase i, (∑ k ∈ R with k ≠ i ∧ k ≠ j, f i j k - (#R - 2) * τ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, cd]; ring
    rw [e, ← cd, mul_assoc, ← nsmul_eq_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun j hj => one i hi j hj)
  have e : ∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ R with k ≠ i ∧ k ≠ j, f i j k - #R * (#R - 1) * (#R - 2) * τ =
      ∑ i ∈ R, (∑ j ∈ R, ∑ k ∈ R with k ≠ i ∧ k ≠ j, f i j k - (#R - 1) * (#R - 2) * τ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  rw [e, mul_assoc (#R : ℝ), mul_assoc (#R : ℝ), ← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ two)

/-- The mean of the fourth moment of the residual rows. -/
theorem mean_YX (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool), (∀ i, U i ∈ words n a) →
        0 < #(comp a c ρ U) ∧ |avU a c ρ U (YX p ρ) - Phi (m - h) n (p * (1 - p))| ≤ ε * n ^ 2 := by
  obtain ⟨n₁, h1⟩ := tests cgm h hl hη (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n₂, h2⟩ := exists_nat_ge ((2 * h + 4) / lam)
  obtain ⟨n₃, h3⟩ := exists_nat_ge (15 * ((h : ℝ) + 1) ^ 3 / (lam / 2) / (ε / 2))
  refine ⟨max n₁ (max n₂ (max n₃ 2)), fun m n hn hm hmn p p1 p2 a c ha hc ρ U hU => ?_⟩
  obtain ⟨P, T3, T1⟩ := h1 m n (by omega) hm hmn p p1 p2 a c ha hc ρ U hU
  refine ⟨P, ?_⟩
  have p0 : 0 ≤ p := by linarith
  have p1' : p ≤ 1 := by linarith
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have cR := card_resid ρ
  have big : 2 * (h : ℝ) + 4 ≤ lam * n := by
    rw [div_le_iff₀ hl] at h2
    have : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = p * (1 - p) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact mul_nonneg p0 (by linarith)
  have s1 : s ≤ 1 / 4 := by rw [hs]; nlinarith [sq_nonneg (p - 1 / 2)]
  have M2 : (2 : ℝ) ≤ #(resid ρ) := by rw [cR]; linarith
  have Mn : (#(resid ρ) : ℝ) ≤ n := by rw [cR]; linarith
  have Mg : lam / 2 * n ≤ #(resid ρ) - 1 := by rw [cR]; linarith
  obtain ⟨e, he⟩ : ∃ e, e = min ε (1 / 2) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact lt_min hε (by norm_num)
  have e1 : e ≤ ε := by rw [he]; exact min_le_left _ _
  have e2 : e ≤ 1 / 2 := by rw [he]; exact min_le_right _ _
  rw [← he, ← hs] at T3 T1
  -- the mean of the identity
  have id : 2 * ((#(resid ρ) : ℝ) - 1) * avU a c ρ U (YX p ρ) =
      ∑ i ∈ resid ρ, ∑ j ∈ resid ρ, ∑ k ∈ resid ρ with k ≠ i ∧ k ≠ j, avU a c ρ U (fun X => tdiff p X i j k) +
        2 * avU a c ρ U (fun X => ∑ k ∈ resid ρ, (∑ q, lap p (U q) (X k)) ^ 2) + fixedPart p #(resid ρ) U := by
    rw [← avU_mul, avU_congr ρ U fun X hX => residual_identity ha hc ρ U hX, avU_add, avU_add, avU_const ρ U P, avU_mul, avU_sum]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [avU_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [avU_sum]
  have T := triple_total (resid ρ) (by exact_mod_cast M2) (fun i j k => avU a c ρ U (fun X => tdiff p X i j k)) (τ := 2 * n * s ^ 2 / (n - 1)) (ε := e)
    (fun i k => by
      have : ∀ X : Fin m → Fin n → Bool, tdiff p X i i k = 0 := by intro X; simp [tdiff, dif]
      simp only [this]; exact avU_const ρ U P 0) T3
  have x0 : 0 ≤ avU a c ρ U (fun X => ∑ k ∈ resid ρ, (∑ q, lap p (U q) (X k)) ^ 2) := by unfold avU; positivity
  have x1 : avU a c ρ U (fun X => ∑ k ∈ resid ρ, (∑ q, lap p (U q) (X k)) ^ 2) ≤ (h : ℝ) ^ 2 * #(resid ρ) * n := by
    calc _ ≤ avU a c ρ U (fun X => ∑ k ∈ resid ρ, h * ∑ q, lap p (U q) (X k) ^ 2) := by
          refine avU_mono ρ U fun X _ => sum_le_sum fun k _ => ?_
          have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin h))) (f := fun q => lap p (U q) (X k))
          simpa using this
      _ = ∑ k ∈ resid ρ, h * ∑ q, avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) := by
          rw [avU_sum]; exact sum_congr rfl fun k _ => by rw [avU_mul, avU_sum]
      _ ≤ ∑ k ∈ resid ρ, h * ∑ q : Fin h, (n : ℝ) := by
          gcongr with k hk q _
          have := (abs_le.1 (T1 q k hk)).2
          have s2 : s ^ 2 ≤ 1 / 2 := by nlinarith
          nlinarith
      _ = _ := by simp; ring
  have R0 := rs_sum ha U hU
  have D := diagonal_part (M := #(resid ρ)) (s := s) (c := 1 - 2 * p) (h := h) (by linarith) h0 s0 s1 (by rw [abs_le]; constructor <;> linarith)
    (rs p U) R0 (rs_le p0 p1' U)
  have r1 : ∑ l, rs p U l ^ 2 ≤ (h : ℝ) ^ 2 * n := by
    refine (sum_le_card_nsmul _ _ ((h : ℝ) ^ 2) fun l _ => ?_).trans (by simp [mul_comm])
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (rs_le p0 p1' U l) 2
  have fp : fixedPart p #(resid ρ) U = 2 * (#(resid ρ) : ℝ) ^ 2 * (n * s) ^ 2 - 4 * (n * s) * ∑ l, rs p U l ^ 2 +
      (n * (2 * (#(resid ρ) : ℝ) ^ 2 * s * (#(resid ρ) * s - (1 - 2 * s))) +
        (∑ l, (#(resid ρ) * s + (1 - 2 * p) * rs p U l - (1 - 2 * s)) * (2 * #(resid ρ) * (#(resid ρ) * s + (1 - 2 * p) * rs p U l) - 2 * rs p U l ^ 2) -
          n * (2 * (#(resid ρ) : ℝ) ^ 2 * s * (#(resid ρ) * s - (1 - 2 * s))))) := by
    unfold fixedPart; rw [← hs]; ring
  rw [fp] at id
  have C := close_up n2 M2 Mn (by positivity : 0 < lam / 2) Mg h0 s0 s1 e0.le id T x0 x1 (by positivity) r1 D
  rw [cR] at C
  rw [← hs]
  refine C.trans ?_
  have n3 : 15 * ((h : ℝ) + 1) ^ 3 / (lam / 2) ≤ ε / 2 * n := by
    rw [div_le_iff₀ (by positivity)] at h3
    have : (n₃ : ℝ) ≤ n := by exact_mod_cast (by omega : n₃ ≤ n)
    nlinarith
  have n0 : (0 : ℝ) ≤ n := by linarith
  calc _ ≤ ε / 2 * n ^ 2 + (ε / 2 * n) * n := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The mean of the fourth moment of the table. -/
theorem mean_YY (cgm : DenseEnumeration) (h : ℕ) {lam η ε : ℝ} (hl : 0 < lam) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ (ρ : Fin h ↪ Fin m) (U : Fin h → Fin n → Bool), (∀ i, U i ∈ words n a) →
        0 < #(comp a c ρ U) ∧
        |avU a c ρ U (YY p) - ∑ i, ∑ j with j ≠ i, lap p (U i) (U j) ^ 2 - Phi m n (p * (1 - p))| ≤ ε * n ^ 2 := by
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨e, he⟩ : ∃ e, e = ε / (8 * (h + 1)) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  obtain ⟨n₁, h1⟩ := tests cgm h hl hη e0
  obtain ⟨n₂, h2⟩ := mean_YX cgm h hl hη (half_pos hε)
  obtain ⟨n₃, h3⟩ := exists_nat_ge (8 * ((h : ℝ) + 1) ^ 2 / (ε / 4))
  refine ⟨max n₁ (max n₂ (max n₃ 2)), fun m n hn hm hmn p p1 p2 a c ha hc ρ U hU => ?_⟩
  obtain ⟨P, -, T1⟩ := h1 m n (by omega) hm hmn p p1 p2 a c ha hc ρ U hU
  obtain ⟨-, Q⟩ := h2 m n (by omega) hm hmn p p1 p2 a c ha hc ρ U hU
  refine ⟨P, ?_⟩
  have p0 : 0 ≤ p := by linarith
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have n0 : (0 : ℝ) ≤ n := by linarith
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have cR := card_resid ρ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = #(resid ρ) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  rw [← hM] at cR
  have Mn : M ≤ n := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = p * (1 - p) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact mul_nonneg p0 (by linarith)
  have s1 : s ≤ 1 / 4 := by rw [hs]; nlinarith [sq_nonneg (p - 1 / 2)]
  rw [← hs] at T1 Q ⊢
  obtain ⟨off, hoff⟩ : ∃ off, off = ∑ i, ∑ j with j ≠ i, lap p (U i) (U j) ^ 2 := ⟨_, rfl⟩
  have split : ∀ X ∈ comp a c ρ U, YY p X = (off + h * (n * s) ^ 2) + (2 * ∑ q, ∑ k ∈ resid ρ, lap p (U q) (X k) ^ 2 + YX p ρ X) := by
    intro X hX
    have hx := (mem_filter.1 hX).2.2
    unfold YY YX
    rw [resid_split ρ]
    simp only [resid_split ρ fun j => lap p _ (X j) ^ 2, hx, sum_add_distrib]
    have d : ∑ q, ∑ q', lap p (U q) (U q') ^ 2 = off + h * (n * s) ^ 2 := by
      have : ∀ q, ∑ q', lap p (U q) (U q') ^ 2 = ∑ q' with q' ≠ q, lap p (U q) (U q') ^ 2 + (n * s) ^ 2 := by
        intro q
        rw [← add_sum_erase univ _ (mem_univ q), lap_self ha (hU q), ← hs, add_comm]
        congr 1
        exact sum_congr (by ext x; simp) fun _ _ => rfl
      rw [sum_congr rfl fun q _ => this q, sum_add_distrib, hoff]; simp
    have sw : ∑ k ∈ resid ρ, ∑ q, lap p (X k) (U q) ^ 2 = ∑ q, ∑ k ∈ resid ρ, lap p (U q) (X k) ^ 2 := by
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [lap_comm]
    rw [d, sw]; ring
  have E : avU a c ρ U (YY p) = (off + h * (n * s) ^ 2) + (2 * ∑ q, ∑ k ∈ resid ρ, avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) + avU a c ρ U (YX p ρ)) := by
    rw [avU_congr ρ U split, avU_add, avU_const ρ U P, avU_add, avU_mul, avU_sum]
    congr 4
    funext q; rw [avU_sum]
  have cross : |∑ q, ∑ k ∈ resid ρ, avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) - h * M * (n * s ^ 2)| ≤ h * M * (e * n) := by
    have : ∑ q, ∑ k ∈ resid ρ, avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) - h * M * (n * s ^ 2) =
        ∑ q : Fin h, ∑ k ∈ resid ρ, (avU a c ρ U (fun X => lap p (U q) (X k) ^ 2) - n * s ^ 2) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← hM]; ring
    rw [this]
    calc _ ≤ ∑ q : Fin h, ∑ k ∈ resid ρ, e * n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun q _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => T1 q k hk))
      _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← hM]; ring
  rw [← hoff, E]
  rw [← cR] at Q
  have mM : (m : ℝ) = M + h := by linarith
  have poly : Phi m n s - (Phi M n s + h * (n * s) ^ 2 + 2 * (h * M * (n * s ^ 2))) =
      n * s ^ 2 * (h ^ 2 + h) - (1 - 2 * s) * s * n * h + s ^ 2 * (2 * h * M + h ^ 2) := by rw [mM]; unfold Phi; ring
  have pb : |n * s ^ 2 * (h ^ 2 + h) - (1 - 2 * s) * s * n * h + s ^ 2 * (2 * h * M + h ^ 2)| ≤ 8 * ((h : ℝ) + 1) ^ 2 * n := by
    have s2 : s ^ 2 ≤ 1 := by nlinarith
    have t0 : 0 ≤ (1 - 2 * s) * s := mul_nonneg (by linarith) s0
    have t1 : (1 - 2 * s) * s ≤ 1 := by nlinarith
    have b1 : 0 ≤ n * s ^ 2 * ((h : ℝ) ^ 2 + h) ∧ n * s ^ 2 * ((h : ℝ) ^ 2 + h) ≤ n * 1 * ((h : ℝ) ^ 2 + h) := ⟨by positivity, by gcongr⟩
    have b2 : 0 ≤ (1 - 2 * s) * s * n * h ∧ (1 - 2 * s) * s * n * h ≤ 1 * n * h := ⟨by positivity, by gcongr⟩
    have b3 : 0 ≤ s ^ 2 * (2 * h * M + (h : ℝ) ^ 2) ∧ s ^ 2 * (2 * h * M + (h : ℝ) ^ 2) ≤ 1 * (2 * h * n + (h : ℝ) ^ 2) := ⟨by positivity, by gcongr⟩
    have b4 : (h : ℝ) ^ 2 ≤ h ^ 2 * n := le_mul_of_one_le_right (by positivity) (by linarith)
    have hn0 : 0 ≤ (h : ℝ) * n := by positivity
    rw [abs_le]
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have c1 : h * M * (e * n) ≤ ε / 8 * n ^ 2 := by
    have : h * e ≤ ε / 8 := by
      rw [he, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    calc _ = (h * e) * (M * n) := by ring
      _ ≤ ε / 8 * (n * n) := by gcongr
      _ = _ := by ring
  have c2 : 8 * ((h : ℝ) + 1) ^ 2 * n ≤ ε / 4 * n ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at h3
    have : (n₃ : ℝ) ≤ n := by exact_mod_cast (by omega : n₃ ≤ n)
    have t : 8 * ((h : ℝ) + 1) ^ 2 ≤ ε / 4 * n := h3.trans (by rw [mul_comm]; gcongr)
    calc _ ≤ (ε / 4 * n) * n := mul_le_mul_of_nonneg_right t n0
      _ = _ := by ring
  rw [← poly] at pb
  obtain ⟨q1, q2⟩ := abs_le.1 Q
  obtain ⟨r1, r2⟩ := abs_le.1 cross
  obtain ⟨u1, u2⟩ := abs_le.1 pb
  clear split T1 E
  rw [abs_le]
  constructor <;> linarith

/-- The same with Y_0(M). -/
lemma Phi_near {M n s g : ℝ} (M1 : 1 < M) (Mn : M ≤ n) (g0 : 0 < g) (Mg : g * n ≤ M - 1) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 4) :
    |(M ^ 2 * n ^ 2 * s ^ 2 + M ^ 2 * n * s * (M * s - (1 - 2 * s))) / (M - 1) + M ^ 2 * s ^ 2 - Phi M n s| ≤ 3 / g * n := by
  have d0 : 0 < M - 1 := by linarith
  have n0 : 0 < n := by linarith
  have M0 : 0 < M := by linarith
  have e : (M ^ 2 * n ^ 2 * s ^ 2 + M ^ 2 * n * s * (M * s - (1 - 2 * s))) / (M - 1) + M ^ 2 * s ^ 2 - Phi M n s =
      (n ^ 2 * s ^ 2 + n * s ^ 2 * M - (1 - 2 * s) * s * n * M) / (M - 1) := by unfold Phi; field_simp; ring
  rw [e, abs_div, abs_of_pos d0, div_le_iff₀ d0]
  have s2 : s ^ 2 ≤ 1 := by nlinarith
  have t0 : 0 ≤ (1 - 2 * s) * s := mul_nonneg (by linarith) s0
  have t1 : (1 - 2 * s) * s ≤ 1 := by nlinarith
  have b1 : 0 ≤ n ^ 2 * s ^ 2 ∧ n ^ 2 * s ^ 2 ≤ n ^ 2 * 1 := ⟨by positivity, by gcongr⟩
  have b2 : 0 ≤ n * s ^ 2 * M ∧ n * s ^ 2 * M ≤ n * 1 * n := ⟨by positivity, by gcongr⟩
  have b3 : 0 ≤ (1 - 2 * s) * s * n * M ∧ (1 - 2 * s) * s * n * M ≤ 1 * n * n := ⟨by positivity, by gcongr⟩
  have t := mul_le_mul_of_nonneg_left Mg (by positivity : 0 ≤ 3 / g * n)
  have t' : 3 / g * n * (g * n) = 3 * n ^ 2 := by field_simp
  rw [t'] at t
  rw [abs_le]
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, sq_nonneg n]

end DiagonalRows
