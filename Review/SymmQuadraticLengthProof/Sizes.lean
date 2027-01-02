module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # Choice of the sizes with an absolute constant -/

namespace FiniteMath.SymmQuadraticLength

/-- Bounds carried through the recursion, with `N` the product of the sizes so far. -/
structure Inv (W k N b d : ℕ) : Prop where
  big : 2^k ≤ N
  live : (d+W) * 2^k ≤ (2*k+1) * (W*N)
  cost : b * 2^k + 64*W^2*N*(2*k^3+12*k^2+36*k+52) ≤ 3328*W^2*N*2^k

theorem Inv.zero (W : ℕ) : Inv W 0 1 0 0 := by
  constructor <;> simp <;> omega

theorem Inv.step {W k N b d q : ℕ} (h : Inv W k N b d) (h2 : 2 ≤ q) (hq : q ≤ 16*W*(k+1)^2) :
    Inv W (k+1) (q*N) (q*b+2*q^2*(d+W)) (d+W*q) := by
  obtain ⟨h1, h3, h4⟩ := h
  constructor
  · rw [pow_succ, mul_comm]; exact Nat.mul_le_mul h2 h1
  · have e1 : W*q*2^k ≤ W*q*N := Nat.mul_le_mul_left _ h1
    have e2 : 2*((2*k+1)*(W*N)) ≤ q*((2*k+1)*(W*N)) := Nat.mul_le_mul_right _ h2
    calc (d+W*q+W)*2^(k+1) = 2*((d+W)*2^k) + 2*(W*q*2^k) := by ring
      _ ≤ 2*((2*k+1)*(W*N)) + 2*(W*q*N) := by omega
      _ ≤ q*((2*k+1)*(W*N)) + 2*(W*q*N) := by omega
      _ = (2*(k+1)+1)*(W*(q*N)) := by ring
  · have e1 : 4*q*(2*k+1) ≤ 128*W*(k+1)^3 := by
      calc 4*q*(2*k+1) ≤ 4*(16*W*(k+1)^2)*(2*(k+1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) (by omega)
        _ = _ := by ring
    have e2 : 4*q^2*((d+W)*2^k) ≤ 4*q^2*((2*k+1)*(W*N)) := Nat.mul_le_mul_left _ h3
    have e3 : (W*N*q) * (4*q*(2*k+1)) ≤ (W*N*q) * (128*W*(k+1)^3) := Nat.mul_le_mul_left _ e1
    have e4 := Nat.mul_le_mul_left (2*q) h4
    have g1 : (q*b+2*q^2*(d+W))*2^(k+1) = 2*q*(b*2^k) + 4*q^2*((d+W)*2^k) := by ring
    have g2 : 4*q^2*((2*k+1)*(W*N)) = (W*N*q) * (4*q*(2*k+1)) := by ring
    have g3 : (W*N*q) * (128*W*(k+1)^3) +
        64*W^2*(q*N)*(2*(k+1)^3+12*(k+1)^2+36*(k+1)+52) =
        2*q*(64*W^2*N*(2*k^3+12*k^2+36*k+52)) := by ring
    have g4 : 2*q*(3328*W^2*N*2^k) = 3328*W^2*(q*N)*2^(k+1) := by ring
    have g5 : 2*q*(b*2^k + 64*W^2*N*(2*k^3+12*k^2+36*k+52)) =
      2*q*(b*2^k) + 2*q*(64*W^2*N*(2*k^3+12*k^2+36*k+52)) := by ring
    omega

/-- The exponents of the ordinary sizes, and their sums. -/
def total (u : ℕ) (K : ℕ) : ℕ := ∑ k ∈ Finset.range K, (u + Nat.clog 2 (k+1))

theorem total_succ (u K : ℕ) : total u (K+1) = total u K + (u + Nat.clog 2 (K+1)) :=
  Finset.sum_range_succ _ _

theorem clog_bound {K : ℕ} (hK : 1 ≤ K) : 2^(Nat.clog 2 K) ≤ 2*K := by
  rcases Nat.lt_or_ge 1 K with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have h2 := Nat.clog_pos (by norm_num : 1 < 2) h
    have h3 : Nat.clog 2 K = (Nat.clog 2 K).pred + 1 := by
      rw [Nat.pred_eq_sub_one]; omega
    rw [h3, pow_succ]; omega
  · have : K = 1 := by omega
    subst this; simp

theorem sizes {W : ℕ} (hW : 1 ≤ W) (P : ℕ → ℕ → ℕ → ℕ → Prop) (base : P 0 1 0 0)
    (step : ∀ k n b d : ℕ, P k n b d → ∀ t : ℕ, 1 ≤ t → 2*(W*k) ≤ 2^t →
      P (k+1) (2^t*n) (2^t*b+2*(2^t)^2*(d+W)) (d+W*2^t)) (E : ℕ) (hE : 1 ≤ E) :
    ∃ k b d : ℕ, P k (2^E) b d ∧ b ≤ 3328*W^2*2^E := by
  let u := Nat.clog 2 (2*W)
  have hu : 1 ≤ u := Nat.clog_pos (by norm_num) (by omega)
  have hu1 : 2*W ≤ 2^u := Nat.le_pow_clog (by norm_num) _
  have hu2 : 2^u ≤ 4*W := (clog_bound (K := 2*W) (by omega)).trans (by omega)
  have final : ∀ k N b d, Inv W k N b d → b ≤ 3328*W^2*N := by
    intro k N b d h
    have := h.cost
    exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans this) (by positivity : 0 < 2^k)
  -- the ordinary steps
  have ord : ∀ f, 1 ≤ f → f ≤ u → ∀ K, ∃ b d, P (K+1) (2^(f+total u K)) b d ∧
      Inv W (K+1) (2^(f+total u K)) b d := by
    intro f hf hfu K
    induction K with
    | zero =>
      have h1 := step 0 1 0 0 base f hf (by simp)
      have h2 : 2^f ≤ 16*W*(0+1)^2 := (Nat.pow_le_pow_right (by norm_num) hfu).trans (by omega)
      have h3 := (Inv.zero W).step (q := 2^f)
        (by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hf) h2
      have e : 2^(f+total u 0) = 2^f*1 := by simp [total]
      rw [e]; exact ⟨_, _, h1, h3⟩
    | succ K ih =>
      obtain ⟨b, d, hP, hI⟩ := ih
      have hc : K+1 ≤ 2^(Nat.clog 2 (K+1)) := Nat.le_pow_clog (by norm_num) _
      have hc2 := clog_bound (K := K+1) (by omega)
      have h1 := step _ _ _ _ hP (u + Nat.clog 2 (K+1)) (by omega) (by
        rw [pow_add]
        calc 2*(W*(K+1)) = (2*W)*(K+1) := by ring
          _ ≤ _ := Nat.mul_le_mul hu1 hc)
      have h2 : 2^(u + Nat.clog 2 (K+1)) ≤ 16*W*((K+1)+1)^2 := by
        rw [pow_add]
        calc _ ≤ (4*W)*(2*(K+1)) := Nat.mul_le_mul hu2 hc2
          _ ≤ _ := by nlinarith [Nat.mul_le_mul_left W (show K+1 ≤ (K+1+1)^2 by nlinarith)]
      have h3 := hI.step (q := 2^(u + Nat.clog 2 (K+1)))
        (by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (show 1 ≤ u + Nat.clog 2 (K+1) by omega)) h2
      have e : 2^(f+total u (K+1)) = 2^(u + Nat.clog 2 (K+1)) * 2^(f+total u K) := by
        rw [total_succ, ← pow_add]; congr 1; ring
      rw [e]; exact ⟨_, _, h1, h3⟩
  -- the number of ordinary sizes
  have hgrow : ∀ K, K ≤ total u K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [total_succ]; omega
  obtain ⟨K, hK1, hK2⟩ : ∃ K, total u K < E ∧ E ≤ total u (K+1) := by
    have hex : ∃ K, E ≤ total u K := ⟨E, hgrow E⟩
    have h1 := Nat.find_spec hex
    have h0 : Nat.find hex ≠ 0 := by
      intro h; rw [h] at h1; simp [total] at h1; omega
    obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨K, not_le.1 (Nat.find_min hex (by omega)), ?_⟩
    rw [← Nat.succ_eq_add_one, ← hK]; exact h1
  rw [total_succ] at hK2
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · have hEu : E ≤ u := by simpa [total] using hK2
    obtain ⟨b, d, hP, hI⟩ := ord E hE hEu 0
    have e : E + total u 0 = E := by simp [total]
    rw [e] at hP hI
    exact ⟨_, b, d, hP, final _ _ _ _ hI⟩
  · obtain ⟨J, rfl⟩ : ∃ J, K = J+1 := ⟨K-1, by omega⟩
    rw [total_succ] at hK1 hK2
    obtain ⟨f, g, hf, hfu, hg, hE'⟩ : ∃ f g, 1 ≤ f ∧ f ≤ u ∧ g ≤ Nat.clog 2 (J+1+1) ∧
        E = f + total u J + (u + Nat.clog 2 (J+1) + g) := by
      by_cases h : E ≤ total u J + (u + Nat.clog 2 (J+1)) + u
      · exact ⟨E - (total u J + (u + Nat.clog 2 (J+1))), 0, by omega, by omega, by omega, by omega⟩
      · exact ⟨u, E - (total u J + (u + Nat.clog 2 (J+1))) - u, hu, le_rfl, by omega, by omega⟩
    obtain ⟨b, d, hP, hI⟩ := ord f hf hfu J
    have hc : J+1 ≤ 2^(Nat.clog 2 (J+1)) := Nat.le_pow_clog (by norm_num) _
    have hc2 := clog_bound (K := J+1) (by omega)
    have hc3 := clog_bound (K := J+1+1) (by omega)
    have hg' : 2^g ≤ 2*(J+1+1) := (Nat.pow_le_pow_right (by norm_num) hg).trans hc3
    have h1 := step _ _ _ _ hP (u + Nat.clog 2 (J+1) + g) (by omega) (by
      rw [pow_add, pow_add]
      calc 2*(W*(J+1)) = (2*W)*(J+1)*1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hu1 hc) Nat.one_le_two_pow)
    have h2 : 2^(u + Nat.clog 2 (J+1) + g) ≤ 16*W*((J+1)+1)^2 := by
      rw [pow_add, pow_add]
      calc _ ≤ (4*W)*(2*(J+1))*(2*(J+1+1)) := Nat.mul_le_mul (Nat.mul_le_mul hu2 hc2) hg'
        _ = (16*W*(J+1+1))*(J+1) := by ring
        _ ≤ (16*W*(J+1+1))*(J+1+1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hh : 1 ≤ u + Nat.clog 2 (J+1) + g := by omega
    have h3 := hI.step (q := 2^(u + Nat.clog 2 (J+1) + g))
      (by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hh) h2
    have e : 2^E = 2^(u + Nat.clog 2 (J+1) + g) * 2^(f+total u J) := by
      rw [hE', ← pow_add]; congr 1; ring
    rw [e]
    exact ⟨_, _, _, h1, final _ _ _ _ h3⟩

end FiniteMath.SymmQuadraticLength
