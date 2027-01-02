module

public import Review.LawEveryProof.Pivot
public import Review.LawEveryProof.Final
public import FiniteMath.FiniteLaw.JSSSpecialize
public import FiniteMath.FiniteLaw.JSSSpecializationRank
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Proposition 16.1, coranks proportional to the size

A large prime first (Section 17.1): the letters get distinct residues, and the rank does not rise. Then Lemma 17.4 for every rank
`t ≤ n - k`, with the constant of Lemma 17.3, and the sum over `t`.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The first paragraph of Section 17: a prime above any bound, and residues of the letters that are distinct and do not
raise the rank. It follows from `JSS.exists_specialization_with_zero` and `JSS.rank_specialization_le`. -/
theorem large_prime [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (Q : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), Q < q ∧ ∃ b : ι → ZMod q, Function.Injective b ∧
      ∀ m n (M : Matrix (Fin m) (Fin n) ι), (M.map b).rank ≤ (M.map a).rank := by
  obtain ⟨q, hq, hQ, b, h1, -, -, h4⟩ := JSS.exists_specialization_with_zero a Q
  refine ⟨q, hq, hQ, fun i => PadicInt.toZMod (b i), fun i j h => ha ((h1 i j).mp h), ?_⟩
  intro m n M
  have h := JSS.rank_specialization_le (M.map b) (PadicInt.toZMod (p := q))
    (PadicInt.Coe.ringHom (p := q)) Subtype.coe_injective
  exact le_trans (by simpa [Matrix.map_map, Function.comp_def] using h) (h4 m n M)

/-- The terms of the sum over the rank: the exponents of Lemma 17.4. -/
theorem term_le (p C γ : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (hγ0 : 0 < γ) (n k t : ℕ) (hk : k ≤ n - t)
    (ht : t ≤ n) :
    (n.choose t : ℝ) ^ 2 * (p ^ ((n - t) * (n - t)) * ((C + 1) ^ (n - t) * p ^ ((t : ℝ) * ((1 - γ) * (n - t : ℕ) - γ * t)))) ≤
      4 ^ n * (C + 1) ^ n * p ^ ((n : ℝ) * k - γ * (n : ℝ) ^ 2) := by
  have h1 : (n.choose t : ℝ) ^ 2 ≤ 4 ^ n := by
    have h2 : (n.choose t : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n t
    calc (n.choose t : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : (C + 1) ^ (n - t) ≤ (C + 1) ^ n := pow_le_pow_right₀ (by linarith) (Nat.sub_le n t)
  have h3 : p ^ ((n - t) * (n - t)) * p ^ ((t : ℝ) * ((1 - γ) * (n - t : ℕ) - γ * t)) ≤
      p ^ ((n : ℝ) * k - γ * (n : ℝ) ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp0]
    refine Real.rpow_le_rpow_of_exponent_ge hp0 hp1 ?_
    have h4 : ((n - t : ℕ) : ℝ) = n - t := Nat.cast_sub ht
    have h5 : (k : ℝ) ≤ n - t := by rw [← h4]; exact_mod_cast hk
    have h6 : (t : ℝ) ≤ n := by exact_mod_cast ht
    have h7 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast [Nat.cast_mul, h4]
    nlinarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      mul_le_mul_of_nonneg_left h6 (mul_nonneg hγ0.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n))]
  have hp : 0 ≤ p ^ ((t : ℝ) * ((1 - γ) * (n - t : ℕ) - γ * t)) := Real.rpow_nonneg hp0.le _
  calc _ = (n.choose t : ℝ) ^ 2 * (C + 1) ^ (n - t) *
        (p ^ ((n - t) * (n - t)) * p ^ ((t : ℝ) * ((1 - γ) * (n - t : ℕ) - γ * t))) := by ring
    _ ≤ 4 ^ n * (C + 1) ^ n * p ^ ((n : ℝ) * k - γ * (n : ℝ) ^ 2) :=
      mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)

/-- Proposition 16.1. -/
theorem large_bound [Nontrivial ι] [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (w : ι → ℝ)
    (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) : LargeBound a w := by
  intro γ hγ0 hγ1
  have hw0 (s) : 0 ≤ w s := (hw s).le
  have hp0 := largest_pos w hw
  have hp1 := largest_lt_one w hw hs
  set p := largest w with hp
  set η := p ^ (1 / γ) with hηd
  have hη0 : 0 < η := Real.rpow_pos_of_pos hp0 _
  obtain ⟨q, hq, hQ, b, hb, hrank⟩ := large_prime a ha ⌈(Fintype.card ι : ℝ) / η⌉₊
  have _ : NeZero q := ⟨hq.out.ne_zero⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
  have hη : (Fintype.card ι : ℝ) / q < η := by
    have h1 : (Fintype.card ι : ℝ) / η < q :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hQ)
    rw [div_lt_iff₀ hη0] at h1
    rw [div_lt_iff₀ hq0]
    linarith
  obtain ⟨C₀, hC₀, hI⟩ := two_sets b hb w hw hs γ η hγ0 hη
  refine ⟨4 * (C₀ + 1), by linarith, fun n k hn hk => ?_⟩
  have h1 : tail a w n n k ≤ ∑ t : Fin (n - k + 1),
      mass w (fun X : Matrix (Fin n) (Fin n) ι => (X.map b).rank = (t : ℕ)) := by
    rw [tail_eq_mass]
    refine (mass_mono w hw0 (E' := fun X : Matrix (Fin n) (Fin n) ι => ∃ t : Fin (n - k + 1), (X.map b).rank = (t : ℕ))
      fun X hX => ⟨⟨(X.map b).rank, by have := hrank n n X; omega⟩, rfl⟩).trans (mass_exists_le w hw0 _)
  refine h1.trans ?_
  have h2 (t : Fin (n - k + 1)) : mass w (fun X : Matrix (Fin n) (Fin n) ι => (X.map b).rank = (t : ℕ)) ≤
      4 ^ n * (C₀ + 1) ^ n * p ^ ((n : ℝ) * k - γ * (n : ℝ) ^ 2) := by
    have ht : (t : ℕ) ≤ n - k := Nat.lt_succ_iff.1 t.isLt
    have h3 := rank_eq_le (n := n) (t := t) b hb w hw hs η (C₀ * p ^ ((1 - γ) * (t : ℕ))) hη0.le
      (mul_nonneg (by linarith) (Real.rpow_nonneg hp0.le _)) fun V hV X Y h => hI t V hV X Y h
    refine h3.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (factors_le p C₀ γ hp0 hp1.le (by linarith) hγ0 hγ1 t (n - t)) (pow_nonneg hp0.le _)) (by positivity)).trans ?_)
    exact term_le p C₀ γ hp0 hp1.le (by linarith) hγ0 n k t (by omega) (by omega)
  refine (sum_le_sum fun t _ => h2 t).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  have h4 : ((n - k + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : n - k + 1 ≤ n + 1)
  have h5 : 0 ≤ 4 ^ n * (C₀ + 1) ^ n * p ^ ((n : ℝ) * k - γ * (n : ℝ) ^ 2) := by
    have := Real.rpow_nonneg hp0.le ((n : ℝ) * k - γ * (n : ℝ) ^ 2)
    positivity
  calc _ ≤ ((n : ℝ) + 1) * (4 ^ n * (C₀ + 1) ^ n * p ^ ((n : ℝ) * k - γ * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right h4 h5
    _ = _ := by ring

end FiniteMath.LawEvery
