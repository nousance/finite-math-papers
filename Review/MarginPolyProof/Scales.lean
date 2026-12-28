module

public import Review.MarginPolyProof.Marks
public import Review.MarginLowerProof.Upper

@[expose] public section

/-! # Choice of the last modulus and conversion between entropy and binomial scales -/

noncomputable section
namespace MarginPoly
open Finset MarginCost MarginGood
open scoped Classical

/-- Exponent of the largest power of two not exceeding b/n^16, once b ≥ n^16. -/
def last (n d : ℕ) : ℕ := Nat.log 2 (n.choose d / n ^ 16)

lemma degree_le {n d : ℕ} {p : ℝ} (p1 : p ≤ 1) (hd : (d : ℝ) = p * n) : d ≤ n := by
  have : (d : ℝ) ≤ n := by rw [hd]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) p1
  exact_mod_cast this

lemma last_le (n d : ℕ) : last n d ≤ n := by
  exact (Nat.log_mono_right ((Nat.div_le_self (n.choose d) (n ^ 16)).trans
    (Nat.choose_le_two_pow n d))).trans (Nat.log_pow (by decide : 1 < 2) n).le

lemma last_lower {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (n.choose d : ℝ) ≤ 2 * 2 ^ last n d * (n : ℝ) ^ 16 := by
  have := (Nat.div_lt_iff_lt_mul (show 0 < n ^ 16 by positivity)).1
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n.choose d / n ^ 16))
  change n.choose d < 2 ^ (last n d + 1) * n ^ 16 at this
  rw [pow_succ, mul_comm _ 2] at this
  exact_mod_cast this.le

/-- A uniform logarithmic estimate for the binomial coefficient. -/
theorem binomial_log {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      1 ≤ Real.log n ∧ n * Real.binEntropy p - 2 * Real.log n ≤ Real.log (n.choose d) ∧
        Real.log (n.choose d) ≤ n * Real.binEntropy p := by
  obtain ⟨N, H⟩ := central_rate hη one_pos
  refine ⟨max N 3, fun n d hn p p1 p2 hd => ?_⟩
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have p0 : 0 < p := by linarith
  have p3 : p < 1 := by linarith
  have dn := degree_le p3.le hd
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos dn
  have l1 : 1 ≤ Real.log n := (Real.le_log_iff_exp_le n0).2 (by linarith [Real.exp_one_lt_d9])
  refine ⟨l1, ?_, (Real.log_le_iff_le_exp b0).2 (MarginLower.choose_le_exp p0 p3 hd)⟩
  have c := H n d (by omega) (by rw [hd]; gcongr) (by rw [hd]; gcongr)
  rw [show (d : ℝ) / n = p by rw [hd]; field_simp,
    MarginEntropy.central_eq p0 p3 (by omega) dn hd] at c
  have w0 := width_pos hη p1 p2 (show 0 < n by omega)
  have W : width p n ≤ n := (width_le p n).trans (Real.sqrt_le_iff.2 ⟨n0.le, by nlinarith⟩)
  have l := Real.log_le_log (by positivity) c
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv,
    Real.log_mul b0.ne' (by positivity), Real.log_exp] at l
  linarith [Real.log_le_log w0 W]

/-- The precision reached by the old one-relation count lies before the last modulus. -/
theorem precisions {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      1 ≤ MarginSingle.top δ p n ∧ MarginSingle.top δ p n < last n d := by
  obtain ⟨N, H⟩ := binomial_log hη
  obtain ⟨N', logle⟩ := log_small (show 0 < δ * η / 20 by positivity)
  refine ⟨max N (max N' 1), fun n d hn p p1 p2 hd => ?_⟩
  obtain ⟨l1, low, -⟩ := H n d (by omega) p p1 p2 hd
  have n1 : 0 < n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have dn := degree_le (by linarith : p ≤ 1) hd
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos dn
  have H0 := entropy_lower hη p1 p2
  have Hpos : 0 < Real.binEntropy p := hη.trans_le H0
  have x := logle n (by omega)
  have y : δ * η * n ≤ δ * Real.binEntropy p * n := by gcongr
  have z : δ * Real.binEntropy p * n ≤ (1 - δ) * Real.binEntropy p * n := by gcongr; linarith
  have l2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have l2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hδ' : 0 < 1 - δ := by linarith
  let s := MarginSingle.top δ p n
  have mul : (s : ℝ) * Real.log 2 ≤ (1 - δ) * n * Real.binEntropy p :=
    (le_div_iff₀ l2).1 (Nat.floor_le (by positivity))
  have bound : (2 : ℝ) ^ (s + 1) * (n : ℝ) ^ 16 ≤ n.choose d := by
    rw [← Real.log_le_log_iff (by positivity) b0, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    linarith
  constructor
  · apply Nat.le_floor
    rw [le_div_iff₀ l2]
    push_cast
    linarith
  · exact Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.le_div_iff_mul_le
      (show 0 < n ^ 16 by positivity)).2 (by exact_mod_cast bound))

/-- Even counting every predecessor separately, the exponential mark bound
pays the required cost for each step. -/
theorem budget_of_fraction {n d S K : ℕ} {M : Marks n} (hK : K ≤ n)
    (h : ∀ s, S ≤ s → s < K → (#(M s) : ℝ) ≤ Real.exp (-(4 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n) :
    Budget d S K M := by
  intro s hS hs
  have b : (n.choose d : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n d
  have g : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ n := by exact pow_le_pow_right₀ (by norm_num) (hs.le.trans hK)
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have a : Real.exp (-(4 * n)) * ((2 : ℝ) ^ n) ^ 3 ≤ 1 := by
    rw [← pow_mul, ← Real.exp_log (by positivity : 0 < (2 : ℝ) ^ (n * 3)), Real.log_pow,
      ← Real.exp_add, Real.exp_le_one_iff]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have m := h s hS hs
  have result : (#(M s) : ℝ) * n.choose d * 2 ^ s ≤ ((2 : ℝ) ^ s) ^ n := by
    calc _ ≤ Real.exp (-(4 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n * 2 ^ n * 2 ^ n := by gcongr
      _ = (Real.exp (-(4 * n)) * ((2 : ℝ) ^ n) ^ 3) * ((2 : ℝ) ^ s) ^ n := by
        rw [pow_succ, mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) a
  exact_mod_cast result

end MarginPoly
