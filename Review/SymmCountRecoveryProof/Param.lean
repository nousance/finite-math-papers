module

public import Review.SymmCountRecoveryProof.Heavy
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # The heavy count at the parameters of Lemma 7.5 -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

/-- `T_s = log₂ (s+2)`. -/
def logT (s : ℕ) : ℝ := Real.logb 2 ((s:ℝ)+2)

theorem one_le_logT (s : ℕ) : 1 ≤ logT s := by
  unfold logT
  have : (0:ℝ) ≤ s := Nat.cast_nonneg s
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith

theorem logb_le_logT {s : ℕ} (hs : 1 ≤ s) : Real.logb 2 s ≤ logT s := by
  have : (1:ℝ) ≤ s := by exact_mod_cast hs
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

/-- Powers of `T_s` against powers of `s`. -/
theorem logT_pow_le (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → logT s ^ M ≤ C * (s:ℝ)^ε := by
  set e : ℝ := ε/(M+1) with he
  have e0 : 0 < e := by positivity
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨((3:ℝ)^e/(e*Real.log 2))^M, by positivity, fun s hs => ?_⟩
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h1 : logT s ≤ (3:ℝ)^e/(e*Real.log 2) * (s:ℝ)^e := by
    have h2 := Real.log_le_rpow_div (x := (s:ℝ)+2) (by linarith) e0
    have h3 : ((s:ℝ)+2)^e ≤ (3:ℝ)^e * (s:ℝ)^e := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) e0.le
    unfold logT Real.logb
    rw [div_le_iff₀ l2]
    calc _ ≤ _ := h2
      _ ≤ (3:ℝ)^e * (s:ℝ)^e / e := by gcongr
      _ = _ := by field_simp
  have T0 : 0 ≤ logT s := by linarith [one_le_logT s]
  calc logT s ^ M ≤ ((3:ℝ)^e/(e*Real.log 2) * (s:ℝ)^e)^M := pow_le_pow_left₀ T0 h1 M
    _ = ((3:ℝ)^e/(e*Real.log 2))^M * (s:ℝ)^(e*M) := by
      rw [mul_pow, Real.rpow_mul (by linarith), Real.rpow_natCast]
    _ ≤ _ := by
      gcongr
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

theorem UnifSpread.mono {L J : Type} [AddCommGroup L] [Fintype J] {p : ℕ} [Fact p.Prime]
    {K K' : ℝ} {X : J → L} (hK : 0 < K) (h : K ≤ K') (hX : UnifSpread p K X) :
    UnifSpread p K' X := fun H hH x => by
  refine (hX H hH x).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : 0 ≤ Real.logb p H.index := by
    rcases Nat.eq_zero_or_pos H.index with h | h
    · simp [h]
    · exact Real.logb_nonneg p1 (by exact_mod_cast h)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left this hK h

/-- The exponent `β` used here for Lemma 7.5. -/
def heavyExp (c : ℕ) : ℝ := 1/(8*((c:ℝ)+1))

theorem heavyExp_pos (c : ℕ) : 0 < heavyExp c := by unfold heavyExp; positivity

/-- The heavy count also applies to spread thresholds as large as 2 T³.
The count below already uses 2 T^12 internally. -/
theorem heavy_param_cubic {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s r : ℕ), 1 ≤ s → r ≤ s → ∀ (K₀ : ℝ), 0 < K₀ → K₀ ≤ 2*logT s^3 →
      ∀ (J : Type) [Fintype J] [Nonempty J] (L : Type) [AddCommGroup L] (_ : L ≃+ (Fin r → ℤ))
      (X : J → L), UnifSpread p K₀ X → AddSubgroup.closure (Set.range X) = ⊤ →
      ∀ F : Finset (L →+ ℤ), (∀ f ∈ F, ∀ j, |((f (X j) : ℤ) : ℝ)| ≤ (s:ℝ)^A) →
        (∀ f ∈ F, (s:ℝ)^(-heavyExp c) * Fintype.card J ≤
          ((univ.filter fun j => f (X j) = 0).card : ℝ)) →
        (F.card : ℝ) ≤ (2:ℝ)^(C*(s/logT s^10)) := by
  obtain ⟨C₁, hC₁, hT⟩ := logT_pow_le (24*c+12) (3/4) (by norm_num)
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have p0 : (0:ℝ) < p := by linarith
  set β := heavyExp c with hβ
  have β0 : 0 < β := heavyExp_pos c
  have β1 : β ≤ 1 := by
    rw [hβ, heavyExp, div_le_one (by positivity)]
    have : (0:ℝ) ≤ c := Nat.cast_nonneg c
    linarith
  have βc : β * (2*c : ℕ) ≤ 1/4 := by
    rw [hβ, heavyExp]; push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set Cc : ℝ := 4*(2*4^(2*c)*(2*p)^(2*c)+3*4^c) with hCc
  have Cc0 : 0 ≤ Cc := by positivity
  refine ⟨(4+A)*(3/2) + (4+A)*Cc*C₁, by positivity, ?_⟩
  intro s r hs hr K₀ K₀0 hK₀ J _ _ L _ e X hX hgen F hM hz
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have s0 : (0:ℝ) < s := by linarith
  set T := logT s with hTdef
  have T1 : 1 ≤ T := one_le_logT s
  have T0 : 0 < T := by linarith
  have lT : Real.logb 2 s ≤ T := logb_le_logT hs
  have l0 : 0 ≤ Real.logb 2 s := Real.logb_nonneg one_lt_two s1
  set y : ℝ := 2*(s:ℝ)^β with hy
  have sβ1 : 1 ≤ (s:ℝ)^β := Real.one_le_rpow s1 β0.le
  have y2 : 2 ≤ y := by rw [hy]; linarith
  have p1 : (1:ℝ) < p := by linarith
  have ly : Real.logb 2 y ≤ 2*T := by
    rw [hy, Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two,
      Real.logb_rpow_eq_mul_logb_of_pos s0]
    nlinarith
  have lpy : Real.logb p y ≤ Real.logb 2 y := by
    unfold Real.logb
    exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two)
      (Real.log_le_log two_pos p2)
  have lp0 : 0 < Real.logb p y := Real.logb_pos p1 (by linarith)
  set k := ⌈Real.logb p y⌉₊ with hk
  have kne : k ≠ 0 := (Nat.ceil_pos.2 lp0).ne'
  have k1 : y ≤ (p:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow p1 (by linarith)]; exact Nat.le_ceil _
  have k2 : (p:ℝ)^k ≤ 2*p*(s:ℝ)^β := by
    have h1 : (k:ℝ) ≤ Real.logb p y + 1 := (Nat.ceil_lt_add_one lp0.le).le
    calc (p:ℝ)^k = (p:ℝ)^(k:ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (p:ℝ)^(Real.logb p y + 1) := Real.rpow_le_rpow_of_exponent_le p1.le h1
      _ = y * p := by rw [Real.rpow_add p0, Real.rpow_logb p0 p1.ne' (by linarith), Real.rpow_one]
      _ = _ := by rw [hy]; ring
  have k3 : (k:ℝ) ≤ 3*T := by
    have h1 : (k:ℝ) ≤ Real.logb p y + 1 := (Nat.ceil_lt_add_one lp0.le).le
    linarith
  set n := ⌈A*Real.logb 2 s⌉₊ + 2 with hn
  have n1 : 2*(s:ℝ)^A < (p:ℝ)^n := by
    have h1 : (s:ℝ)^A ≤ 2^⌈A*Real.logb 2 s⌉₊ := by
      calc (s:ℝ)^A = (2:ℝ)^(A*Real.logb 2 s) := by
            rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) s0]
        _ ≤ (2:ℝ)^((⌈A*Real.logb 2 s⌉₊ : ℕ):ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    have h2 : (0:ℝ) < 2^⌈A*Real.logb 2 s⌉₊ := by positivity
    calc 2*(s:ℝ)^A < 2^⌈A*Real.logb 2 s⌉₊ * 2^2 := by linarith
      _ = 2^n := by rw [hn, pow_add]
      _ ≤ _ := pow_le_pow_left₀ two_pos.le p2 _
  have n2 : (n:ℝ) ≤ (4+A)*T := by
    have h1 := (Nat.ceil_lt_add_one (a := A*Real.logb 2 s) (by positivity)).le
    have h2 : A*Real.logb 2 s ≤ A*T := by gcongr
    rw [hn]; push_cast; nlinarith
  set K : ℝ := 2*T^12 with hK
  have T12 : 1 ≤ T^12 := one_le_pow₀ T1
  have K1 : 1 ≤ K := by rw [hK]; linarith
  have KK : K₀ ≤ K := hK₀.trans (by rw [hK]; gcongr; norm_num)
  have main := heavy_count hc kne K K1 e X (hX.mono K₀0 KK) hgen F ((s:ℝ)^(-β)) (by positivity) (by
    rw [Real.rpow_neg s0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact k1) hz
    ((s:ℝ)^A) hM n n1
  refine main.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have cost : charCost p c k K ((s:ℝ)^(-β)) ≤ Cc * (T^(24*c+1) * (s:ℝ)^(1/4:ℝ)) := by
    have e1 : 1/((s:ℝ)^(-β)/2) = y := by rw [Real.rpow_neg s0.le, hy]; field_simp
    have e2 : (2*K)^(2*c) = 4^(2*c) * T^(24*c) := by
      rw [hK, show 2*(2*T^12) = 4*T^12 by ring, mul_pow, ← pow_mul]; ring_nf
    have e3 : (2*K)^c = 4^c * T^(12*c) := by
      rw [hK, show 2*(2*T^12) = 4*T^12 by ring, mul_pow, ← pow_mul]
    have e4 : ((p:ℝ)^k)^(2*c) ≤ (2*p)^(2*c) * (s:ℝ)^(1/4:ℝ) := by
      calc ((p:ℝ)^k)^(2*c) ≤ (2*p*(s:ℝ)^β)^(2*c) := by gcongr
        _ = (2*p)^(2*c) * (s:ℝ)^(β*(2*c:ℕ)) := by
          rw [mul_pow, Real.rpow_mul s0.le, Real.rpow_natCast]
        _ ≤ _ := by gcongr
    have s4 : 1 ≤ (s:ℝ)^(1/4:ℝ) := Real.one_le_rpow s1 (by norm_num)
    have e5 : T^(12*c) * T ≤ T^(24*c+1) * (s:ℝ)^(1/4:ℝ) := by
      calc T^(12*c)*T = T^(12*c+1)*1 := by rw [pow_succ, mul_one]
        _ ≤ _ := by gcongr; norm_num
    have ly0 : 0 ≤ Real.logb 2 y := Real.logb_nonneg one_lt_two (by linarith)
    unfold charCost
    rw [e1, e2, e3]
    calc _ ≤ 4*(4^(2*c)*T^(24*c)*((2*p)^(2*c) * (s:ℝ)^(1/4:ℝ))*(2*T) + 3*T*(4^c*T^(12*c))) := by gcongr
      _ = 4*(2*4^(2*c)*(2*p)^(2*c)*(T^(24*c+1)*(s:ℝ)^(1/4:ℝ)) + 3*4^c*(T^(12*c)*T)) := by ring
      _ ≤ 4*(2*4^(2*c)*(2*p)^(2*c)*(T^(24*c+1)*(s:ℝ)^(1/4:ℝ)) +
            3*4^c*(T^(24*c+1)*(s:ℝ)^(1/4:ℝ))) := by gcongr
      _ = _ := by rw [hCc]; ring
  have rs : (r:ℝ) ≤ s := by exact_mod_cast hr
  have a1 : (k:ℝ)*r/K ≤ 3*T*s/(2*T^12) := by rw [hK]; gcongr
  have a2 : (n:ℝ)*((k:ℝ)*r/K + charCost p c k K ((s:ℝ)^(-β))) ≤
      (4+A)*T*(3*T*s/(2*T^12) + Cc * (T^(24*c+1) * (s:ℝ)^(1/4:ℝ))) := by
    have : 0 ≤ charCost p c k K ((s:ℝ)^(-β)) := by
      unfold charCost
      have : 0 ≤ Real.logb 2 (1/((s:ℝ)^(-β)/2)) := by
        have e1 : 1/((s:ℝ)^(-β)/2) = y := by rw [Real.rpow_neg s0.le, hy]; field_simp
        rw [e1]; exact Real.logb_nonneg one_lt_two (by linarith)
      positivity
    gcongr
  refine a2.trans ?_
  have a3 : (4+A)*T*(3*T*s/(2*T^12)) = (4+A)*(3/2)*(s/T^10) := by field_simp
  have a4 : T*(T^(24*c+1) * (s:ℝ)^(1/4:ℝ)) ≤ C₁*(s/T^10) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc _ = T^(24*c+12) * (s:ℝ)^(1/4:ℝ) := by ring
      _ ≤ C₁*(s:ℝ)^(3/4:ℝ) * (s:ℝ)^(1/4:ℝ) := by gcongr; exact hT s hs
      _ = C₁*(s:ℝ) := by
        rw [mul_assoc, ← Real.rpow_add s0]; norm_num
  calc _ = (4+A)*T*(3*T*s/(2*T^12)) + (4+A)*Cc*(T*(T^(24*c+1) * (s:ℝ)^(1/4:ℝ))) := by ring
    _ ≤ (4+A)*(3/2)*(s/T^10) + (4+A)*Cc*(C₁*(s/T^10)) := by rw [a3]; gcongr
    _ = _ := by ring

/-- Lemma 7.5 for labels in a free group of rank `r ≤ s`. -/
theorem heavy_param {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s r : ℕ), 1 ≤ s → r ≤ s → ∀ (K₀ : ℝ), 0 < K₀ → K₀ ≤ 2*logT s^2 →
      ∀ (J : Type) [Fintype J] [Nonempty J] (L : Type) [AddCommGroup L] (_ : L ≃+ (Fin r → ℤ))
      (X : J → L), UnifSpread p K₀ X → AddSubgroup.closure (Set.range X) = ⊤ →
      ∀ F : Finset (L →+ ℤ), (∀ f ∈ F, ∀ j, |((f (X j) : ℤ) : ℝ)| ≤ (s:ℝ)^A) →
        (∀ f ∈ F, (s:ℝ)^(-heavyExp c) * Fintype.card J ≤
          ((univ.filter fun j => f (X j) = 0).card : ℝ)) →
        (F.card : ℝ) ≤ (2:ℝ)^(C*(s/logT s^10)) := by
  obtain ⟨C,C0,count⟩ := heavy_param_cubic hc A hA
  refine ⟨C,C0,fun s r hs hr K k0 k2 => count s r hs hr K k0 (k2.trans ?_)⟩
  have t := one_le_logT s
  gcongr
  norm_num

end FiniteMath.SymmCount
