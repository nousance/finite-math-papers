module

public import Review.SymmBlockRankProof.Core

@[expose] public section

/-! # The principal block in Theorem 9.2 for fair bits below the crossing at scale `ω_t` -/

noncomputable section
namespace FiniteMath.SymmBlockRank
open Finset Module Matrix FiniteMath.SymmCount
open scoped Classical

/-- `X` has a principal block of order `m` and rank at most `r`. -/
def HasBlock {n : ℕ} (X : Board n) (m : ℕ) (r : ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card = m ∧
    (((rational X).submatrix (fun i : S => i.1) (fun i : S => i.1)).rank : ℝ) ≤ r

theorem lead_low {n x : ℝ} (x0 : 0 ≤ x) (h : x ≤ 4*n/5) : lead n x = n*x/2 - x^2/8 :=
  max_eq_right (by nlinarith)

set_option maxHeartbeats 1000000 in
theorem block_theorem {c p : ℕ} [Fact p.Prime] (hc : CharBound p c) (hN : Catalogues) {κ₀ κ₁ : ℝ}
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool) (u : ℝ), n₀ ≤ n →
      κ₀*n ≤ t → (t:ℝ) ≤ κ₁*n → omega t ≤ u → u ≤ c₀ → ∀ 𝓕 ⊆ family n t hollow exactRank,
      (∀ X ∈ 𝓕, ¬ HasBlock X (n - t/2) (C*Real.sqrt u*n)) → (𝓕.card : ℝ) < (2:ℝ)^(lead n t - u*(n:ℝ)^2) := by
  obtain ⟨Ku, Ku0, hup⟩ := exact_upper hc hN
  obtain ⟨β, B, K, hB, K0, hpar⟩ := params hc hN
  set G := 2/κ₀ with hG
  have G0 : 0 < G := by positivity
  set A := 4*K with hA
  have A0 : 0 ≤ A := by positivity
  set κ := 1 - 5*κ₁/4 with hκ
  have κ0 : 0 < κ := by rw [hκ]; linarith
  obtain ⟨C, C0, hcore⟩ := core (β := β) (K := K) (H := G^2 + G*A) hB A0 G0.le κ0 (by positivity)
  obtain ⟨s₀, hs₀⟩ := hpar 9
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max (40/κ₀) (max (2*s₀/κ₀) (16/κ₀)))
  refine ⟨min 1 (κ₀/(40*(1+2*Ku))), 3*C + A + 1, by positivity, by positivity, n₁ + 1, ?_⟩
  intro n t hollow ex u hn ht0 ht1 hω hu 𝓕 h𝓕 hfail
  by_contra hcon
  push Not at hcon
  have u1 : u ≤ 1 := hu.trans (min_le_left _ _)
  have u2 : u ≤ κ₀/(40*(1+2*Ku)) := hu.trans (min_le_right _ _)
  have n1 : (n₁:ℝ) + 1 ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by have : (0:ℝ) ≤ n₁ := Nat.cast_nonneg _; linarith
  have b1 : 40 ≤ κ₀*n := by
    have : 40/κ₀ ≤ n := (le_max_left _ _).trans (hn₁.trans (by linarith))
    rwa [div_le_iff₀' h₀] at this
  have b2 : 2*(s₀:ℝ) ≤ κ₀*n := by
    have : 2*s₀/κ₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (hn₁.trans (by linarith)))
    rwa [div_le_iff₀' h₀] at this
  have t0 : (0:ℝ) < t := by linarith
  have tn' : (t:ℝ) ≤ 4*n/5 := ht1.trans (by nlinarith)
  have tn : t ≤ n := by exact_mod_cast (by linarith : (t:ℝ) ≤ n)
  have t1 : (1:ℝ) ≤ t := by linarith
  have ω0 : 0 < omega (t:ℝ) := by
    have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) t)
    exact lt_of_lt_of_le (by positivity) (inv_le_omega (Nat.cast_nonneg (α := ℝ) t))
  have u0 : 0 < u := lt_of_lt_of_le ω0 hω
  have ne : 𝓕.Nonempty := by
    have : (0:ℝ) < 𝓕.card := lt_of_lt_of_le (by positivity) hcon
    exact card_pos.1 (by exact_mod_cast this)
  -- one exact rank
  obtain ⟨s, hsT, 𝓑, sub, hrk, neB, hB1⟩ := pigeon 𝓕 ne (range (t+1)) (fun X => (rational X).rank) (fun X hX => by
    have h := (mem_filter.1 (h𝓕 hX)).2.2
    refine mem_range.2 (Nat.lt_succ_of_le ?_)
    cases ex
    · simpa using h
    · simp only [ite_true] at h; exact h.le) (N := (2:ℝ)^(n:ℝ)) (by
    rw [card_range, Real.rpow_natCast]
    have : t + 1 ≤ 2^n := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right two_pos tn)
    exact_mod_cast this)
  have hst : s ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hsT)
  have st : (s:ℝ) ≤ t := by exact_mod_cast hst
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have fam : 𝓑 ⊆ family n s hollow true := fun X hX => mem_filter.2 ⟨mem_univ _, (mem_filter.1 (h𝓕 (sub hX))).2.1, by
    simpa using hrk X hX⟩
  have low := peel hcon hB1
  have L1 := lead_low t0.le tn'
  have L2 := lead_low s0 (st.trans tn')
  have sω : 1 ≤ s → (s:ℝ)*omega s ≤ 2*(t*u) := fun h =>
    (omega_mono (by exact_mod_cast h) st).trans (by gcongr)
  have up : (𝓑.card : ℝ) ≤ (2:ℝ)^(lead n s + Ku*(n*(2*(t*u)))) := by
    rcases Nat.eq_zero_or_pos s with h | h
    · have h1 : 𝓑.card ≤ 1 := by
        rw [h] at fam; exact (card_le_card fam).trans (rank_zero_card n hollow)
      refine le_trans (by exact_mod_cast h1) (Real.one_le_rpow one_le_two ?_)
      have : 0 ≤ lead n s := le_trans (by positivity) (le_max_left _ _)
      positivity
    · refine (Nat.cast_le.2 (card_le_card fam)).trans ((hup n s hollow h (hst.trans tn)).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
      have := sω h
      rw [mul_assoc]; gcongr
  have cmp := (Real.rpow_le_rpow_left_iff one_lt_two).1 (low.trans up)
  rw [L1, L2] at cmp
  have half : (t:ℝ)/2 ≤ s := by
    have h1 : 3*(n:ℝ)*(t-s)/10 ≤ (n*t/2 - (t:ℝ)^2/8) - (n*s/2 - (s:ℝ)^2/8) := by
      have : 0 ≤ (t-s:ℝ)*(4*n/5*2 - t - s) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have h2 : Ku*(n*(2*(t*u))) ≤ n*(2*Ku*(n*u)) := by
      have : (t:ℝ)*u ≤ n*u := by gcongr
      calc Ku*(n*(2*(t*u))) = n*(2*Ku*(t*u)) := by ring
        _ ≤ _ := by gcongr
    have h3 : (n:ℝ)*(3*(t-s)/10) ≤ n*((1+2*Ku)*(n*u) + 1) := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 n0
    have h5 : (1+2*Ku)*(n*u) ≤ κ₀*n/40 := by
      have : u*(40*(1+2*Ku)) ≤ κ₀ := by rwa [le_div_iff₀ (by positivity)] at u2
      nlinarith
    linarith
  have s2 : (s₀:ℝ) ≤ s := by linarith
  obtain ⟨L, hL9, hp⟩ := hs₀ s (by exact_mod_cast s2)
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hp.one
  have nG : (n:ℝ) ≤ G*s := by
    rw [hG, div_mul_eq_mul_div, le_div_iff₀ h₀]; linarith
  have hK : K*(s*omega s) ≤ A*(u*s) := by
    have h1 := sω hp.one
    calc K*(s*omega s) ≤ K*(2*(t*u)) := by gcongr
      _ ≤ K*(2*((2*s)*u)) := by gcongr; linarith
      _ = _ := by rw [hA]; ring
  have unit := hp.unit.trans hK
  have sbig : (20:ℝ) ≤ s := by linarith
  have r1 : (s:ℝ)/4 + κ*s ≤ n - s := by
    have : κ*s ≤ κ*n := by gcongr; linarith
    have h2 : (s:ℝ) ≤ κ₁*n := st.trans ht1
    rw [hκ] at this ⊢; nlinarith
  have hsn : s ≤ n := hst.trans tn
  have hRL : s + L < L*(n-s) := by
    have h1 : ((n-s : ℕ):ℝ) = n - s := by rw [Nat.cast_sub hsn]
    have h2 : (s:ℝ) + L < L*((n-s : ℕ):ℝ) := by
      rw [h1]
      have : (s:ℝ)/4 ≤ n - s := by have : 0 ≤ κ*s := by positivity
                                   linarith
      nlinarith
    exact_mod_cast h2
  obtain ⟨X, hX, T, c1, c2⟩ := hcore n s L hollow u hsn hp u0 u1 hK r1 (by linarith) hRL 𝓑 fam (by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) low
    rw [L1]
    have h1 : (n:ℝ)*s/2 - (s:ℝ)^2/8 ≤ n*t/2 - (t:ℝ)^2/8 := by
      have : 0 ≤ (t-s:ℝ)*(4*n - t - s) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have h2 : u*(n:ℝ)^2 ≤ G^2*(u*(s:ℝ)^2) := by
      calc u*(n:ℝ)^2 ≤ u*(G*s)^2 := by gcongr
        _ = _ := by ring
    have h3 : (n:ℝ) ≤ G*A*(u*(s:ℝ)^2) := by
      calc (n:ℝ) ≤ G*s*1 := by linarith
        _ ≤ G*s*(A*(u*s)) := by gcongr
        _ = _ := by ring
    linarith)
  obtain ⟨S, S1, S2⟩ := resize (Nat.sub_le n (t/2)) T (rational X)
  refine hfail X (sub hX) ⟨S, S1, ?_⟩
  have gs : Real.sqrt u*s ≤ Real.sqrt u*n := by gcongr
  have g0 : 0 ≤ Real.sqrt u*s := by positivity
  have ug : u*s ≤ Real.sqrt u*s := by gcongr; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have m1 : ((n - t/2 - T.card : ℕ) : ℝ) ≤ 1/2 + C*(Real.sqrt u*s) := by
    rcases le_total (n - t/2) T.card with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
    · rw [Nat.cast_sub h, Nat.cast_sub ((Nat.div_le_self _ _).trans tn)]
      have : (t:ℝ) ≤ 2*((t/2 : ℕ):ℝ) + 1 := by
        have : t ≤ 2*(t/2) + 1 := by omega
        exact_mod_cast this
      linarith
  have S2' : (((rational X).submatrix (fun i : S => i.1) (fun i : S => i.1)).rank : ℝ) ≤
      (dg T * rational X * dg T).rank + 2*((n - t/2 - T.card : ℕ) : ℝ) := by exact_mod_cast S2
  have f1 : 1 ≤ A*(Real.sqrt u*s) := unit.trans (by gcongr)
  have f2 : (3*C + A)*(Real.sqrt u*s) ≤ (3*C + A)*(Real.sqrt u*n) := by gcongr
  have f3 : 0 ≤ Real.sqrt u*n := by positivity
  calc _ ≤ _ := S2'
    _ ≤ (3*C + A)*(Real.sqrt u*n) := by linarith
    _ ≤ _ := by nlinarith

theorem block_rank_theorem (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {κ₀ κ₁ : ℝ}
    (h₀ : 0 < κ₀) (h₁ : κ₁ < 4/5) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool) (u : ℝ), n₀ ≤ n →
      κ₀*n ≤ t → (t:ℝ) ≤ κ₁*n → omega t ≤ u → u ≤ c₀ → ∀ 𝓕 ⊆ family n t hollow exactRank,
      (∀ X ∈ 𝓕, ¬ HasBlock X (n - t/2) (C*Real.sqrt u*n)) → (𝓕.card : ℝ) < (2:ℝ)^(lead n t - u*(n:ℝ)^2) := by
  obtain ⟨c, hc⟩ := character_bias_sample p Cf hFR
  exact block_theorem hc (catalogues_of_naming (naming_of_inputs hc
    (FiniteMath.SymmNaming.peeling_input p (Fact.out : p.Prime).two_le) (FiniteMath.SymmNaming.short_input Cf hFR))) h₀ h₁

end FiniteMath.SymmBlockRank
