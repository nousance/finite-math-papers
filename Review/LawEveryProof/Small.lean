module

public import Review.LawEveryProof.Final
public import Review.LawEveryProof.Dense
public import Review.LawEveryProof.Delete
public import FiniteMath.FiniteLaw.JSSSpecialize

@[expose] public section

/-!
# Small coranks: Proposition 16.2

Section 20.2, "Proof of Proposition 16.2". A prime `q` larger than the number of letters is chosen, with letters in
`ℤ_q` that have distinct residues and such that the rank over `ℚ_q` is at most the original one. Proposition 18.1
(`no_sparse`) and Lemma 20.1 (`delete`) give the bound by induction on the corank.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset Matrix
open scoped Classical

/-- The sum over the deletion steps, for numbers `P n k` and `D n k`: the recursion `hrec` of Lemma 20.1 and the bound `hD`
of Proposition 18.1 give the bound of Proposition 16.2. Induction on `k` in place of the paper's sum. -/
theorem unroll (P D : ℕ → ℕ → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (δ ρ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) (hρ : ρ ≤ 2 * δ) (nD : ℕ)
    (hP0 : ∀ n, P n 0 ≤ 1)
    (hrec : ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n →
      P n k ≤ D n k + p ^ ((1 - δ) * n) * P (n - 1) (k - 1))
    (hD : ∀ n k : ℕ, nD ≤ n → 1 ≤ k → (k : ℝ) ≤ ρ * n → D n k ≤ p ^ ((1 - 4 * δ) * n * k)) :
    ∃ nB : ℕ, ∀ n k : ℕ, nB ≤ n → 1 ≤ k → (k : ℝ) ≤ ρ * n →
      P n k ≤ p ^ ((1 - 6 * δ) * n * k) := by
  -- the inductive bound
  have key : ∀ k n : ℕ, nD + k ≤ n → 2 + k ≤ n → (k : ℝ) ≤ ρ * n →
      P n k ≤ ((k : ℝ) + 1) * p ^ ((1 - 4 * δ) * ((n : ℝ) * k - (k : ℝ) * ((k : ℝ) - 1) / 2)) := by
    intro k
    induction k with
    | zero =>
      intro n _ _ _
      simpa using hP0 n
    | succ k ih =>
      intro n h1 h2 h3
      have hn2 : 2 ≤ n := by omega
      have hnk : k + 1 ≤ n := by omega
      have hr := hrec n (k + 1) hn2 (by omega) hnk
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h3' : ((k : ℝ) + 1) ≤ ρ * n := by exact_mod_cast h3
      have hρ1 : ρ ≤ 1 := by linarith
      have hih := ih (n - 1) (by omega) (by omega) (by rw [hcast]; nlinarith)
      have hDk := hD n (k + 1) (by omega) (by omega) (by exact_mod_cast h3)
      simp only [Nat.add_sub_cancel] at hr
      rw [hcast] at hih
      -- the target exponent
      set E : ℝ := (1 - 4 * δ) * ((n : ℝ) * ((k : ℝ) + 1) - ((k : ℝ) + 1) * (k : ℝ) / 2) with hE
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hnk
      have hd4 : 0 ≤ 1 - 4 * δ := by linarith
      -- first term
      have t1 : D n (k + 1) ≤ p ^ E := by
        refine le_trans hDk (Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le ?_)
        push_cast
        rw [hE]
        have : 0 ≤ ((k : ℝ) + 1) * (k : ℝ) / 2 := by positivity
        nlinarith
      -- second term
      have t2 : p ^ ((1 - δ) * n) * P (n - 1) k ≤ ((k : ℝ) + 1) * p ^ E := by
        have hpos : 0 ≤ p ^ ((1 - δ) * (n : ℝ)) := Real.rpow_nonneg hp0.le _
        calc p ^ ((1 - δ) * n) * P (n - 1) k
            ≤ p ^ ((1 - δ) * (n : ℝ)) * (((k : ℝ) + 1) *
                p ^ ((1 - 4 * δ) * (((n : ℝ) - 1) * k - (k : ℝ) * ((k : ℝ) - 1) / 2))) :=
              mul_le_mul_of_nonneg_left hih hpos
          _ = ((k : ℝ) + 1) * p ^ ((1 - δ) * (n : ℝ) +
                (1 - 4 * δ) * (((n : ℝ) - 1) * k - (k : ℝ) * ((k : ℝ) - 1) / 2)) := by
              rw [Real.rpow_add hp0]; ring
          _ ≤ ((k : ℝ) + 1) * p ^ E := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le ?_
              rw [hE]
              nlinarith
      calc P n (k + 1) ≤ D n (k + 1) + p ^ ((1 - δ) * n) * P (n - 1) k := hr
        _ ≤ p ^ E + ((k : ℝ) + 1) * p ^ E := add_le_add t1 t2
        _ = (((k + 1 : ℕ) : ℝ) + 1) * p ^ ((1 - 4 * δ) *
              ((n : ℝ) * ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2)) := by
            rw [hE]; push_cast; ring_nf
  -- a size from which p^(δ n) ≤ 1/2
  have hb1 : p ^ δ < 1 := Real.rpow_lt_one hp0.le hp1 hδ0
  have hb0 : 0 ≤ p ^ δ := Real.rpow_nonneg hp0.le _
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hb1
  refine ⟨max (2 * nD + 4) n0, fun n k hn hk hkρ => ?_⟩
  have hnD : 2 * nD + 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnn0 : n0 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk4 : 4 * (k : ℝ) ≤ n := by nlinarith
  have hk4' : 4 * k ≤ n := by exact_mod_cast hk4
  have hmain := key k n (by omega) (by omega) hkρ
  -- (k+1) * p^(δ n k) ≤ 1
  have hhalf : p ^ (δ * (n : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_mul hp0.le, Real.rpow_natCast]
    exact le_trans (pow_le_pow_of_le_one hb0 hb1.le hnn0) hn0.le
  have hpk : p ^ (δ * (n : ℝ) * k) ≤ (1 / 2 : ℝ) ^ k := by
    rw [Real.rpow_mul hp0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hhalf k
  have hk2 : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast this
  have hsmall : ((k : ℝ) + 1) * p ^ (δ * (n : ℝ) * k) ≤ 1 := by
    calc ((k : ℝ) + 1) * p ^ (δ * (n : ℝ) * k) ≤ 2 ^ k * (1 / 2 : ℝ) ^ k :=
          mul_le_mul hk2 hpk (Real.rpow_nonneg hp0.le _) (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  -- exponents
  have hexp : (1 - 5 * δ) * (n : ℝ) * k ≤
      (1 - 4 * δ) * ((n : ℝ) * k - (k : ℝ) * ((k : ℝ) - 1) / 2) := by
    have h1 : (k : ℝ) ≤ 2 * δ * n := le_trans hkρ (mul_le_mul_of_nonneg_right hρ hnR)
    have h2 : (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ δ * (n : ℝ) * k := by nlinarith
    have h3 : (0 : ℝ) ≤ (n : ℝ) * k := by positivity
    have h4 : 0 ≤ (1 - 4 * δ) * (δ * (n : ℝ) * k - (k : ℝ) * ((k : ℝ) - 1) / 2) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr h2)
    have h5 : 0 ≤ δ * δ * ((n : ℝ) * k) := mul_nonneg (mul_nonneg hδ0.le hδ0.le) h3
    nlinarith
  calc P n k ≤ ((k : ℝ) + 1) * p ^ ((1 - 4 * δ) * ((n : ℝ) * k - (k : ℝ) * ((k : ℝ) - 1) / 2)) := hmain
    _ ≤ ((k : ℝ) + 1) * p ^ ((1 - 5 * δ) * (n : ℝ) * k) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hexp) (by positivity)
    _ = (((k : ℝ) + 1) * p ^ (δ * (n : ℝ) * k)) * p ^ ((1 - 6 * δ) * (n : ℝ) * k) := by
        have hsplit : p ^ ((1 - 5 * δ) * (n : ℝ) * k) =
            p ^ (δ * (n : ℝ) * k) * p ^ ((1 - 6 * δ) * (n : ℝ) * k) := by
          rw [← Real.rpow_add hp0]; congr 1; ring
        rw [hsplit]; ring
    _ ≤ 1 * p ^ ((1 - 6 * δ) * (n : ℝ) * k) :=
        mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hp0.le _)
    _ = p ^ ((1 - 6 * δ) * (n : ℝ) * k) := one_mul _

/-- Proposition 16.2. -/
theorem small_bound {ι : Type} [Fintype ι] [Nontrivial ι] {F : Type*} [Field F] [Algebra ℚ F] (a : ι → F)
    (ha : Function.Injective a) (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) : SmallBound a w := by
  intro δ hδ hδ'
  have hp0 := largest_pos w hw
  have hp1 := largest_lt_one w hw hs
  have hp := le_largest w
  set p := largest w
  obtain ⟨q, hq, hcard, x, hxa, -, -, hrank⟩ := JSS.exists_specialization_with_zero a (Fintype.card ι)
  have hx : Function.Injective fun s => PadicInt.toZMod (x s) := fun s t h => ha ((hxa s t).mp h)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
  have hpq : 1 / (q : ℝ) ≤ p := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι * p := by
      rw [← hs, ← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun s _ => hp s
    have h2 : (Fintype.card ι : ℝ) ≤ q := by exact_mod_cast hcard.le
    rw [div_le_iff₀ hq0]
    nlinarith
  have hlog : 0 < δ * -Real.log p := mul_pos hδ (neg_pos.mpr (Real.log_neg hp0 hp1))
  obtain ⟨τ, hτ, hτ', hcount⟩ := exists_cutoff q hlog
  obtain ⟨x₁, x₂, h12⟩ := exists_pair_ne ι
  obtain ⟨ρ, hρ, n₀, hD⟩ := no_sparse hw hs x hx h12 hp0 hp1 hpq hp hδ hδ'.le hτ hτ'
  let P (n k : ℕ) : ℝ := JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => LowRank x k X)
  let D (n k : ℕ) : ℝ := JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => LowRank x k X ∧ NoSparse x τ X)
  have hP0 (n k : ℕ) : 0 ≤ P n k := mass_nonneg w (fun s => (hw s).le) _
  have hrec (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (_ : k ≤ n) :
      P n k ≤ D n k + p ^ ((1 - δ) * n) * P (n - 1) (k - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine (delete hw hs hp0.le hp x hx τ n k).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (hP0 _ _)))
    calc (#(short q (n + 1) τ) : ℝ) * p ^ (n + 1)
        ≤ Real.exp (δ * -Real.log p * (n + 1 : ℕ)) * p ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hcount _) (pow_nonneg hp0.le _)
      _ = p ^ (-δ * (n + 1 : ℕ)) * p ^ ((n + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_def_of_pos hp0 (-δ * _), Real.rpow_natCast]
          congr 2
          ring
      _ = p ^ ((1 - δ) * (n + 1 : ℕ)) := by
          rw [← Real.rpow_add hp0]
          congr 1
          ring
  have hP1 (n : ℕ) : P n 0 ≤ 1 :=
    (JSS.Sparse.mass_mono hw fun _ _ => trivial).trans_eq (JSS.Sparse.mass_univ hs)
  obtain ⟨n₁, h⟩ := unroll P D p hp0 hp1 δ (min ρ (2 * δ)) hδ hδ' (min_le_right _ _) n₀ hP1
    hrec fun n k hn hk hkn => hD n hn k hk (hkn.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)))
  refine ⟨min ρ (2 * δ), lt_min hρ (by linarith), n₁, fun n hn k hk hkn => le_trans ?_ (h n k hn hk hkn)⟩
  rw [tail_eq_mass]
  refine mass_mono w (fun s => (hw s).le) fun X hX => ?_
  have := hrank n n X
  unfold LowRank
  omega

end FiniteMath.LawEvery.Small
