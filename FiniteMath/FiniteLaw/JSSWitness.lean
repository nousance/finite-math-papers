module

public import FiniteMath.FiniteLaw.JSSPrecision
public import FiniteMath.FiniteLaw.JSSLengths

@[expose] public section

/-!
# A single fixed low level suffices for exponentially small witness counts

The length of the middle block grows linearly in n, whereas the allowed
number of characters at every precision is at most q^n. The choice of
level L may depend on the required exponential rate, independently of n.
-/

noncomputable section
namespace JSS
open Filter

variable {q r i L b n B : ℕ} [Fact q.Prime] {δ h : ℝ}

theorem rare_exp_tail (a : ℕ) (hc : i*r + b + B*n ≤ L*(b/2)) :
    pr (fun V : Smooth.Blocks (G q i r) a b => Rare L V.2.1) ≤
      1 / (q:ℝ)^(B*n) := by
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hp : 0 < (q:ℝ) := by linarith only [hq]
  refine (rare_blocks_bound q L i r a b).trans ?_
  calc
    _ ≤ (q:ℝ)^(i*r) * (q:ℝ)^b * (1 / (q:ℝ)^L)^(b/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hq b) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, div_pow, one_pow, ← pow_mul, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by linarith only [hq]) hc

theorem exists_rare_level (B : ℕ) (hr : 1 ≤ r)
    (hδ : 0 < δ) (hδ' : δ < 1 / 8) (hh : 0 < h) (hh' : h ≤ 1) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ i ≤ maxLevel δ h r n,
      pr (fun V : Smooth.Blocks (G q i r) (firstLen δ r n) (midLen δ n) =>
        Rare L V.2.1) ≤ 1 / (q:ℝ)^(B*n) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (96 * ((B:ℝ) + 2) / δ)
  have hp : 0 < L := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 96 * ((B:ℝ) + 2) / δ).trans hL)
  rw [div_lt_iff₀ hδ] at hL
  refine ⟨L, hp, ?_⟩
  filter_upwards [eventually_midLen_lower hδ,
    (tendsto_midLen hδ).eventually (eventually_ge_atTop 2),
    eventually_lengths hδ hδ' r] with n hb hb' hw
  intro i hi
  apply rare_exp_tail
  have hbn : midLen δ n ≤ n := by omega
  have hrn := level_mul_le_width hδ hδ' hh hh' hr hi
  have hlen : midLen δ n ≤ 3 * (midLen δ n / 2) := by omega
  have hlen' : (midLen δ n : ℝ) ≤ 3 * ((midLen δ n / 2 : ℕ) : ℝ) := by exact_mod_cast hlen
  have hp' : δ * n / 96 ≤ ((midLen δ n / 2 : ℕ) : ℝ) := by linarith only [hb, hlen']
  have hbudget : (B+2) * n ≤ L * (midLen δ n / 2) := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hL.le (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α := ℝ) L)]
  rw [Nat.add_mul] at hbudget
  omega

end JSS
