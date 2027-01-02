module

public import Review.SymmTypesProof.Family
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Choice of the orders -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset
open scoped Classical

theorem fr_card_same {N a : ℕ} (h : a ≤ N) : (fr N a a).card = a.choose 2 := by
  rw [← prs_card]; congr 1; ext e; simp only [fr, mem_filter, mem_prs]; omega

theorem fr_card_all {N a : ℕ} (h : a ≤ N) : (fr N a N).card = a.choose 2 + a*(N-a) := by
  have : fr N a N = prs a ∪ range a ×ˢ Ico a N := by
    ext e; simp only [fr, mem_filter, mem_prs, mem_union, mem_product, mem_range, mem_Ico]; omega
  rw [this, card_union_of_disjoint, prs_card, card_product, card_range, Nat.card_Ico]
  rw [disjoint_left]; intro e h1 h2
  simp only [mem_prs, mem_product, mem_range, mem_Ico] at h1 h2; omega

theorem choose_real (n : ℕ) : ((n.choose 2 : ℕ):ℝ) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    push_cast
    rw [ih]; ring

/-- Rank contributed by the groups. -/
def sig (C : ℝ) (n b : ℕ) : ℕ := (n/b+2)*(⌊C * (b:ℝ)^((2:ℝ)/3)⌋₊+1)

set_option maxHeartbeats 1600000 in
/-- For large orders there are a group size `b` and a number `B` of reserved vertices with every error small. -/
theorem orders (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (ε : ℝ) (ε0 : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ b B : ℕ, 1 ≤ b ∧ 1 ≤ B ∧
    ((2 * sig C n b + 9 : ℕ):ℝ) * n + 4*n + n*b + b*b ≤ ε * (n*B) ∧ (B:ℝ) ≤ ε * n ∧ ((2 * sig C n b + 9 : ℕ):ℝ) ≤ ε * B ∧
    (k:ℝ) * n ≤ ε * (B*B) ∧ (n:ℝ)*B ≤ (n:ℝ)^((19:ℝ)/10) ∧ 1/ε ≤ n := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 6*(2*C+1)+19 := ⟨_, rfl⟩
  have Q1 : 1 ≤ Q := by rw [hQ]; linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2*Q/ε + 4*k/ε + 1/ε + 2 := ⟨_, rfl⟩
  have X2 : 2 ≤ X := by rw [hX]; have : 0 ≤ 2*Q/ε + 4*k/ε + 1/ε := by positivity
                        linarith
  refine ⟨⌈X^20⌉₊, fun n hn => ?_⟩
  have hn' : X^20 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have n0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n:ℝ)^((1:ℝ)/20) := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have pw : ∀ m : ℕ, x^m = (n:ℝ)^((m:ℝ)/20) := fun m => by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; ring
  have xn : x^20 = n := by rw [pw]; norm_num
  have Xx : X ≤ x := by
    by_contra h
    push Not at h
    have : x^20 < X^20 := pow_lt_pow_left₀ h x0.le (by norm_num)
    linarith
  have x2 : 2 ≤ x := X2.trans Xx
  have x1 : 1 ≤ x := by linarith
  have e1 : 2*Q ≤ ε * x := by
    have : 2*Q/ε ≤ x := le_trans (by rw [hX]; have : 0 ≤ 4*k/ε + 1/ε := by positivity
                                     linarith) Xx
    rw [div_le_iff₀ ε0] at this; linarith
  have e2 : 4*k ≤ ε * x := by
    have : 4*k/ε ≤ x := le_trans (by rw [hX]; have : 0 ≤ 2*Q/ε + 1/ε := by positivity
                                     linarith) Xx
    rw [div_le_iff₀ ε0] at this; linarith
  have e3 : 1/ε ≤ x := le_trans (by rw [hX]; have : 0 ≤ 2*Q/ε + 4*k/ε := by positivity
                                    linarith) Xx
  obtain ⟨b, hb⟩ : ∃ b, b = ⌈x^15⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ⌊x^18⌋₊ := ⟨_, rfl⟩
  have b1 : x^15 ≤ b := by rw [hb]; exact Nat.le_ceil _
  have p15 : 1 ≤ x^15 := one_le_pow₀ x1
  have b2 : (b:ℝ) ≤ 2*x^15 := by
    rw [hb]; exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have p18 : 2 ≤ x^18 := by
    calc (2:ℝ) ≤ x := x2
      _ = x^1 := (pow_one x).symm
      _ ≤ x^18 := pow_le_pow_right₀ x1 (by norm_num)
  have B1 : (B:ℝ) ≤ x^18 := by rw [hB]; exact Nat.floor_le (by positivity)
  have B2 : x^18/2 ≤ B := by have := Nat.lt_floor_add_one (x^18); rw [hB]; linarith
  have b0 : 1 ≤ b := by rw [hb]; exact Nat.ceil_pos.2 (by positivity)
  have hB0 : 1 ≤ B := by
    have : (0:ℝ) < B := lt_of_lt_of_le (by positivity) B2
    exact_mod_cast this
  have p5 : 1 ≤ x^5 := one_le_pow₀ x1
  have p10 : 1 ≤ x^10 := one_le_pow₀ x1
  have nb : ((n/b : ℕ):ℝ) ≤ x^5 := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ (by linarith), ← xn]
    calc x^20 = x^5 * x^15 := by ring
      _ ≤ _ := by gcongr
  have b23 : (b:ℝ)^((2:ℝ)/3) ≤ 2*x^10 := by
    calc (b:ℝ)^((2:ℝ)/3) ≤ (2*x^15)^((2:ℝ)/3) := by gcongr
      _ = 2^((2:ℝ)/3) * x^10 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), pw 15, pw 10, ← Real.rpow_mul n0.le]; norm_num
      _ ≤ 2^(1:ℝ) * x^10 := by gcongr <;> norm_num
      _ = 2*x^10 := by rw [Real.rpow_one]
  have fl : ((⌊C * (b:ℝ)^((2:ℝ)/3)⌋₊ : ℕ):ℝ) ≤ C*(2*x^10) := (Nat.floor_le (by positivity)).trans (by gcongr)
  have hs : ((sig C n b : ℕ):ℝ) ≤ 3*(2*C+1)*x^15 := by
    unfold sig
    push_cast
    calc (((n/b:ℕ):ℝ)+2)*((⌊C * (b:ℝ)^((2:ℝ)/3)⌋₊:ℝ)+1) ≤ (3*x^5)*((2*C+1)*x^10) := by
          refine mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hp : ((2 * sig C n b + 9 : ℕ):ℝ) ≤ (6*(2*C+1)+9)*x^15 := by push_cast; nlinarith
  have big : Q * x^15 ≤ ε * B := by
    calc Q*x^15 ≤ (ε*x/2)*x^15 := by gcongr; linarith
      _ = ε*x*x^15/2 := by ring
      _ ≤ ε*(x*x^15*x^2)/2 := by
        have : 1 ≤ x^2 := one_le_pow₀ x1
        have h0 : 0 ≤ x*x^15 := by positivity
        have : x*x^15 ≤ x*x^15*x^2 := le_mul_of_one_le_right h0 this
        nlinarith
      _ = ε*(x^18/2) := by ring
      _ ≤ ε*B := by gcongr
  refine ⟨b, B, b0, hB0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have bb : (b:ℝ)*b ≤ 4*(n*x^15) := by
      calc (b:ℝ)*b ≤ (2*x^15)*(2*x^15) := by gcongr
        _ = 4*(x^15*x^15) := by ring
        _ ≤ 4*(x^20*x^15) := by gcongr <;> norm_num [x1]
        _ = _ := by rw [xn]
    calc ((2 * sig C n b + 9 : ℕ):ℝ) * n + 4*n + n*b + b*b ≤
          ((6*(2*C+1)+9)*x^15)*n + 4*n*x^15 + n*(2*x^15) + 4*(n*x^15) := by
          have : 4*(n:ℝ) ≤ 4*n*x^15 := le_mul_of_one_le_right (by positivity) p15
          gcongr
      _ = n*(Q*x^15) := by rw [hQ]; ring
      _ ≤ n*(ε*B) := by gcongr
      _ = _ := by ring
  · refine B1.trans ?_
    rw [← xn]
    have h1 : 1 ≤ ε*x := by rw [div_le_iff₀ ε0] at e3; linarith
    calc x^18 = 1*(1*x^18) := by ring
      _ ≤ (ε*x)*(x*x^18) := by gcongr
      _ = _ := by ring
  · refine le_trans ?_ big
    refine hp.trans ?_
    gcongr; rw [hQ]; linarith
  · have h1 : (x^18/2)*(x^18/2) ≤ (B:ℝ)*B := by gcongr
    calc (k:ℝ)*n = k*x^20 := by rw [xn]
      _ ≤ (ε*x/4)*x^20 := by gcongr; linarith
      _ ≤ (ε*x/4)*x^35 := by gcongr <;> norm_num [x1]
      _ = ε*((x^18/2)*(x^18/2)) := by ring
      _ ≤ _ := by gcongr
  · calc (n:ℝ)*B ≤ x^20*x^18 := by rw [xn]; gcongr
      _ = x^38 := by ring
      _ = _ := by rw [pw]; norm_num
  · refine e3.trans ?_
    rw [← xn]
    exact le_self_pow₀ x1 (by norm_num)

set_option maxHeartbeats 3200000 in
/-- The two branches of free positions. -/
theorem branch {η ε : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) (hε : ε = η/1000) {n B σ t T N : ℕ} (hN : N + B = n) (hB : 1 ≤ B)
    (h2 : (B:ℝ) ≤ ε*n) (h3 : ((2*σ+9 : ℕ):ℝ) ≤ ε*B) (h6 : 1/ε ≤ n) (ht : η*n ≤ t) (htn : t ≤ n) (hT : T = t ∨ T + 1 = t) :
    2*B ≤ T ∧ ∃ a g : ℕ, (g = a ∨ (g = N ∧ 2*a ≤ N)) ∧ g ≤ N ∧ T+6+σ-2*B ≤ min g (2*a) ∧ min g (2*a) ≤ T+6+σ-2*B+1 ∧
      min ((n.choose 2 : ℕ):ℝ) (max ((t:ℝ)^2/2) (n*t/2 - (t:ℝ)^2/8)) - (fr N a g).card ≤ 4*(n*B) ∧
      η/16*(n*B) ≤ min ((n.choose 2 : ℕ):ℝ) (max ((t:ℝ)^2/2) (n*t/2 - (t:ℝ)^2/8)) - (fr N a g).card ∧
      η/8*(n:ℝ)^2 ≤ min ((n.choose 2 : ℕ):ℝ) (max ((t:ℝ)^2/2) (n*t/2 - (t:ℝ)^2/8)) := by
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1/1000 := by rw [hε]; linarith
  have B1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hNr : (N:ℝ) = n - B := by rw [← hN]; push_cast; ring
  have n1000 : (1000:ℝ) ≤ n := by
    refine le_trans ?_ h6
    rw [le_div_iff₀ ε0]; linarith
  have Bn : (B:ℝ) ≤ n/1000 := h2.trans (by nlinarith)
  have Bt : 1000*(B:ℝ) ≤ t := by
    have : 1000*(ε*n) = η*n := by rw [hε]; ring
    linarith
  have tn : (t:ℝ) ≤ n := by exact_mod_cast htn
  have s9 : 2*(σ:ℝ) + 9 ≤ B/1000 := by push_cast at h3; nlinarith
  have s0 : (0:ℝ) ≤ σ := Nat.cast_nonneg _
  have Tt : (t:ℝ) - 1 ≤ T ∧ (T:ℝ) ≤ t := by
    rcases hT with rfl | h
    · constructor <;> linarith
    · have : (T:ℝ) + 1 = t := by exact_mod_cast h
      constructor <;> linarith
  have h2B : 2*B ≤ T := by
    have : (2*(B:ℝ)) ≤ T := by linarith [Tt.1]
    exact_mod_cast this
  refine ⟨h2B, ?_⟩
  set r := T+6+σ-2*B with hr
  have rr : (r:ℝ) = T+6+σ-2*B := by rw [hr, Nat.cast_sub (by omega)]; push_cast; ring
  have r1 : (r:ℝ) ≤ t - B := by linarith [Tt.2]
  have r2 : (t:ℝ) - 2*B ≤ r := by linarith [Tt.1]
  set f := min ((n.choose 2 : ℕ):ℝ) (max ((t:ℝ)^2/2) (n*t/2 - (t:ℝ)^2/8)) with hf
  have t0 : (0:ℝ) < t := by linarith
  have low : η/8*(n:ℝ)^2 ≤ f := by
    refine le_min ?_ (le_max_of_le_right ?_)
    · rw [choose_real]; nlinarith
    · nlinarith
  -- all free positions lie in the core
  have inside : ∀ a g, ((fr N a g).card : ℝ) ≤ (n.choose 2 : ℕ) - n*B/2 := by
    intro a g
    have : ((fr N a g).card:ℝ) ≤ (N.choose 2 : ℕ) := by rw [← prs_card]; exact_mod_cast card_le_card (filter_subset _ _)
    refine this.trans ?_
    rw [choose_real, choose_real, hNr]; nlinarith
  have nB : 0 ≤ (n:ℝ)*B := by positivity
  have tB : η*(n*B) ≤ t*B := by nlinarith
  by_cases hc : (n:ℝ)*t/2 - (t:ℝ)^2/8 ≤ (t:ℝ)^2/2
  · have hrN : r ≤ N := by
      have : (r:ℝ) ≤ N := by rw [hNr]; linarith
      exact_mod_cast this
    have F : ((fr N r r).card:ℝ) = (r:ℝ)*(r-1)/2 := by rw [fr_card_same hrN, choose_real]
    refine ⟨r, r, Or.inl rfl, hrN, by omega, by omega, ?_, ?_, low⟩
    · refine (sub_le_sub_right (min_le_right _ _) _).trans ?_
      rw [max_eq_left hc, F]
      nlinarith
    · rcases min_cases ((n.choose 2 : ℕ):ℝ) (max ((t:ℝ)^2/2) (n*t/2 - (t:ℝ)^2/8)) with ⟨h, -⟩ | ⟨h, -⟩
      · have := inside r r
        rw [hf, h]; nlinarith
      · rw [hf, h, max_eq_left hc, F]
        have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
        have : (B:ℝ)*t ≤ (t-r)*(t+r) := by
          have h1 : (B:ℝ) ≤ t - r := by linarith
          have h4 : (t:ℝ) ≤ t + r := by linarith
          exact mul_le_mul h1 h4 t0.le (by linarith)
        nlinarith
  · push Not at hc
    have t45 : 5*(t:ℝ) ≤ 4*n := by nlinarith
    set a := (r+1)/2 with ha
    have a1 : r ≤ 2*a := by omega
    have a2 : 2*a ≤ r+1 := by omega
    have a1' : (r:ℝ) ≤ 2*a := by exact_mod_cast a1
    have a2' : 2*(a:ℝ) ≤ r+1 := by exact_mod_cast a2
    have haN : 2*a ≤ N := by
      have : 2*(a:ℝ) ≤ N := by rw [hNr]; linarith
      exact_mod_cast this
    have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
    have F : ((fr N a N).card:ℝ) = (a:ℝ)*(a-1)/2 + a*(n-B-a) := by
      rw [fr_card_all (by omega), Nat.cast_add, choose_real, Nat.cast_mul, Nat.cast_sub (by omega), hNr]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t/2 - a := ⟨_, rfl⟩
    have u1 : (B-1)/2 ≤ u := by linarith
    have u2 : u ≤ B := by linarith
    have ea : (a:ℝ) = t/2 - u := by linarith
    have B2 : (9000:ℝ) ≤ B := by linarith
    have at2 : (a:ℝ) ≤ t/2 := by linarith
    have id1 : (n:ℝ)*t/2 - (t:ℝ)^2/8 - ((a:ℝ)*(a-1)/2 + a*(n-B-a)) = n*u - u*(t/2+a)/2 + a*B + a/2 := by rw [ea]; ring
    refine ⟨a, N, Or.inr ⟨rfl, haN⟩, le_rfl, by omega, by omega, ?_, ?_, low⟩
    · refine (sub_le_sub_right (min_le_right _ _) _).trans ?_
      rw [max_eq_right hc.le, F, id1]
      have q1 : (n:ℝ)*u ≤ n*B := by gcongr
      have q2 : 0 ≤ u*(t/2+a)/2 := by have : 0 ≤ u := by linarith
                                      positivity
      have q3 : (a:ℝ)*B ≤ n*B := by gcongr; linarith
      have q4 : (a:ℝ)/2 ≤ n*B := by nlinarith
      linarith
    · rcases min_cases ((n.choose 2 : ℕ):ℝ) (max ((t:ℝ)^2/2) (n*t/2 - (t:ℝ)^2/8)) with ⟨h, -⟩ | ⟨h, -⟩
      · have := inside a N
        rw [hf, h]; nlinarith
      · rw [hf, h, max_eq_right hc.le, F, id1]
        have u0 : 0 ≤ u := by linarith
        have q1 : u*(t/2+a)/2 ≤ u*(n/2) := by
          have : (t/2+a)/2 ≤ (n:ℝ)/2 := by linarith
          calc _ = u*((t/2+a)/2) := by ring
            _ ≤ _ := by gcongr
        have q2 : 0 ≤ (a:ℝ)*B := by positivity
        have q3 : (B:ℝ)/4 ≤ u := by linarith
        have q4 : (n:ℝ)*(B/4) ≤ n*u := by gcongr
        nlinarith

end FiniteMath.SymmTypes
