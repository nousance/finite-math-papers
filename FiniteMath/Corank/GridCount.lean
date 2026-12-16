module

public import FiniteMath.Corank.Grid
public import FiniteMath.Corank.Smooth
public import FiniteMath.Corank.Subgroups

@[expose] public section

/-!
# Counting simultaneous witnesses by shifted-grid moments

Section 4 of the dyadic argument. A homomorphism can be translated by an
independently prescribed value on each witness. This gives a product bound
for its mixed moment. Independence over the middle block and Markov's
inequality then give the exponential tail, including for an empty family.
-/

noncomputable section
namespace GridCount
open Finset
open scoped BigOperators

variable {P R I : Type*} [AddCommGroup P] [AddCommGroup R] [Fintype I]
variable {L J T n m a r : ℕ} {z : I → P}

section General
variable [Fintype (P →+ R)] {u : R → ℝ}

/-- Every prescribed evaluation must pass the product threshold. -/
def compatible (u : R → ℝ) (z : I → P) (r : ℕ) (v : Fin m → P →+ R) : Prop :=
  ∀ i, 1 / (2 : ℝ) ^ (4 * r) ≤ ∏ j, u (v j (z i))

/-- One uniform homomorphism evaluated on every witness simultaneously. -/
theorem one_moment (hz : Witness.Prescribes (ZMod (2 ^ L)) z)
    (ι : ZMod (2 ^ L) →+ R) (hu : ∀ x, 0 ≤ u x)
    (hT : ∀ y, ∑ x, u (y + ι x) ^ T ≤ 2) :
    (𝔼 v : P →+ R, ∏ i, u (v (z i)) ^ T) ≤
      2 ^ Fintype.card I / (2 : ℝ) ^ (L * Fintype.card I) := by
  rw [Fintype.expect_eq_sum_div_card, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm, mul_comm ((2 : ℝ) ^ Fintype.card I)]
  have h := Witness.grid_average hz ι (fun _ y => u y ^ T)
  rw [nsmul_eq_mul, Nat.cast_pow, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at h
  rw [h]
  calc
    _ ≤ ∑ _v : P →+ R, ∏ _i : I, (2 : ℝ) := by
      refine sum_le_sum fun v _ => prod_le_prod₀ ?_ (fun _ _ => hT _)
      exact fun _ _ => sum_nonneg fun _ _ => pow_nonneg (hu _) _
    _ = _ := by rw [prod_const, card_univ, sum_const, card_univ, nsmul_eq_mul]

omit [Fintype (P →+ R)] in
private lemma flag_product (hu : ∀ x, 0 ≤ u x) (v : Fin m → P →+ R) :
    Smooth.flag (compatible u z r v) * ((1 / (2 : ℝ) ^ (4 * r)) ^ T) ^ Fintype.card I ≤
      ∏ j, ∏ i, u (v j (z i)) ^ T := by
  by_cases hc : compatible u z r v
  · rw [Smooth.flag, ite_eq_left hc, one_mul, prod_comm, ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    rw [prod_pow]
    exact pow_le_pow_left₀ (by positivity) (hc i) _
  · rw [Smooth.flag, ite_eq_right hc, zero_mul]
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hu _) _

/-- Markov's inequality with independent homomorphisms at the m positions. -/
theorem moment_tail (hz : Witness.Prescribes (ZMod (2 ^ L)) z)
    (ι : ZMod (2 ^ L) →+ R) (hu : ∀ x, 0 ≤ u x)
    (hT : ∀ y, ∑ x, u (y + ι x) ^ T ≤ 2) :
    Smooth.pr (compatible u z r : (Fin m → P →+ R) → Prop) *
      ((1 / (2 : ℝ) ^ (4 * r)) ^ T) ^ Fintype.card I ≤
        (2 ^ Fintype.card I / (2 : ℝ) ^ (L * Fintype.card I)) ^ m := by
  rw [Smooth.pr, expect_mul]
  calc
    _ ≤ 𝔼 v : Fin m → P →+ R, ∏ j, ∏ i, u (v j (z i)) ^ T :=
      expect_le_expect fun v _ => flag_product hu v
    _ = (𝔼 v : P →+ R, ∏ i, u (v (z i)) ^ T) ^ m := by
      rw [expect_pow, Fintype.piFinset_univ]
    _ ≤ _ := pow_le_pow_left₀
      (expect_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hu _) _)
      (one_moment hz ι hu hT) m

private lemma powers (b : ℕ) (hL : 1 ≤ L)
    (h : 10 * n + 4 * r * T ≤ (L - 1) * m) :
    (2 ^ b / (2 : ℝ) ^ (L * b)) ^ m ≤ 1 / 2 ^ (10 * n * b) *
      ((1 / (2 : ℝ) ^ (4 * r)) ^ T) ^ b := by
  have h' : m + (10 * n + 4 * r * T) ≤ L * m := by
    calc
      _ ≤ m + (L - 1) * m := Nat.add_le_add_left h _
      _ = L * m := by rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
  rw [div_pow, div_pow, one_pow, div_pow, one_pow, div_mul_div_comm, one_mul,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_mul,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  calc
    _ = (m + (10 * n + 4 * r * T)) * b := by ring
    _ ≤ L * m * b := Nat.mul_le_mul_right b h'
    _ = _ := by ring

/-- The tail probability for one fixed family of witnesses. -/
theorem tail (hz : Witness.Prescribes (ZMod (2 ^ L)) z)
    (ι : ZMod (2 ^ L) →+ R) (hu : ∀ x, 0 ≤ u x)
    (hT : ∀ y, ∑ x, u (y + ι x) ^ T ≤ 2)
    (h : 10 * n + 4 * r * T ≤ (L - 1) * m) :
    Smooth.pr (compatible u z r : (Fin m → P →+ R) → Prop) ≤
      1 / (2 : ℝ) ^ (10 * n * Fintype.card I) := by
  by_cases hL : 1 ≤ L
  · apply le_of_mul_le_mul_right _
      (by positivity : 0 < ((1 / (2 : ℝ) ^ (4 * r)) ^ T) ^ Fintype.card I)
    exact (moment_tail hz ι hu hT).trans (powers _ hL h)
  · have hn : n = 0 := by
      rw [show L - 1 = 0 by omega, zero_mul] at h
      omega
    simp only [hn, mul_zero, zero_mul, pow_zero, div_one]
    exact Smooth.pr_le_one _

end General

/-- The other two blocks are unrestricted. -/
lemma middle_probability {G : Type*} [Fintype G] [Nonempty G]
    (a : ℕ) (p : (Fin m → G) → Prop) :
    Smooth.pr (fun v : Smooth.Blocks G a m => p v.2.1) = Smooth.pr p := by
  rw [Smooth.pr_prod]
  change (𝔼 _ : Fin a → G, Smooth.pr (fun v : (Fin m → G) × (Fin m → G) => p v.1)) =
    Smooth.pr p
  rw [Fintype.expect_const, Smooth.pr_prod]
  unfold Smooth.pr
  simp only [Fintype.expect_const]

theorem blocks_tail [Fintype (P →+ R)] {u : R → ℝ}
    (hz : Witness.Prescribes (ZMod (2 ^ L)) z)
    (ι : ZMod (2 ^ L) →+ R) (hu : ∀ x, 0 ≤ u x)
    (hT : ∀ y, ∑ x, u (y + ι x) ^ T ≤ 2)
    (h : 10 * n + 4 * r * T ≤ (L - 1) * m) :
    Smooth.pr (fun v : Smooth.Blocks (P →+ R) a m => compatible u z r v.2.1) ≤
      1 / (2 : ℝ) ^ (10 * n * Fintype.card I) := by
  rw [middle_probability]
  exact tail hz ι hu hT h

section Dyadic
variable [Fintype (P →+ ZMod (2 ^ J))]

omit [Fintype I] [Fintype (P →+ ZMod (2 ^ J))] in
/-- Doubling a coordinate bounds the fourth power of the binary coefficient.
No choice of a logarithm of a phase is needed. -/
lemma compatible_of_double (v : Fin m → P →+ ZMod (2 ^ J))
    (w : I → Fin m → ZMod (2 ^ J))
    (hbig : ∀ i, 1 / (2 : ℝ) ^ r ≤ ∏ j, Grid.b (w i j))
    (hw : ∀ i j, v j (z i) = (2 : ℕ) • w i j) :
    compatible Grid.u z r v := by
  intro i
  calc
    _ = (1 / (2 : ℝ) ^ r) ^ 4 := by rw [div_pow, one_pow, ← pow_mul, mul_comm r]
    _ ≤ (∏ j, Grid.b (w i j)) ^ 4 := pow_le_pow_left₀ (by positivity) (hbig i) _
    _ ≤ ∏ j, Grid.u (v j (z i)) := by
      rw [← prod_pow]
      exact prod_le_prod₀ (fun _ _ => pow_nonneg (Grid.b_nonneg _) _)
        fun j _ => by rw [hw]; exact Grid.b_pow_four_le _

/-- A fixed prescribed family in the ambient group of order 2^J. Only the
moment order T, chosen before J, depends on the grid parameter L. -/
theorem dyadic_blocks_of_grid (hJ : L ≤ J) (hz : Witness.Prescribes (ZMod (2 ^ L)) z)
    (hT : ∀ ι : ZMod (2 ^ L) →+ ZMod (2 ^ J), Function.Injective ι →
      ∀ y, ∑ x, Grid.u (y + ι x) ^ T ≤ 2)
    (h : 10 * n + 4 * r * T ≤ (L - 1) * m) :
    Smooth.pr (fun v : Smooth.Blocks (P →+ ZMod (2 ^ J)) a m =>
      compatible Grid.u z r v.2.1) ≤ 1 / (2 : ℝ) ^ (10 * n * Fintype.card I) := by
  exact blocks_tail hz (DyadicSubgroups.gridMap hJ) Grid.u_nonneg
    (hT _ (DyadicSubgroups.gridMap_injective hJ)) h

/-- Union over all possible projected witnesses. -/
theorem dyadic_union_of_grid [Finite P] (I : Type*) [Fintype I]
    (hJ : L ≤ J) (hT : ∀ ι : ZMod (2 ^ L) →+ ZMod (2 ^ J), Function.Injective ι →
      ∀ y, ∑ x, Grid.u (y + ι x) ^ T ≤ 2)
    (h : 10 * n + 4 * r * T ≤ (L - 1) * m) :
    Smooth.pr (fun v : Smooth.Blocks (P →+ ZMod (2 ^ J)) a m =>
      ∃ z : I → P, Witness.Prescribes (ZMod (2 ^ L)) z ∧ compatible Grid.u z r v.2.1) ≤
      (Nat.card P : ℝ) ^ Fintype.card I / (2 : ℝ) ^ (10 * n * Fintype.card I) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let bad (v : Smooth.Blocks (P →+ ZMod (2 ^ J)) a m) (z : I → P) :=
    Witness.Prescribes (ZMod (2 ^ L)) z ∧ compatible Grid.u z r v.2.1
  have hz (z : I → P) : Smooth.pr (fun v => bad v z) ≤
      1 / (2 : ℝ) ^ (10 * n * Fintype.card I) := by
    by_cases hp : Witness.Prescribes (ZMod (2 ^ L)) z
    · exact (Smooth.pr_mono fun _ h => h.2).trans (dyadic_blocks_of_grid hJ hp hT h)
    · simp only [bad, hp, false_and, Smooth.pr, Smooth.flag, ite_false, expect_const_zero]
      positivity
  refine (Smooth.pr_union bad hz).trans_eq ?_
  rw [Fintype.card_fun, Nat.card_eq_fintype_card, Nat.cast_pow, ← mul_div_assoc, mul_one]

/-- Version using an explicit contraction estimate. -/
theorem dyadic_blocks (hJ : L ≤ J) (hz : Witness.Prescribes (ZMod (2 ^ L)) z)
    (hT : (2 : ℝ) ^ L * Grid.q L ^ T ≤ 1)
    (h : 10 * n + 4 * r * T ≤ (L - 1) * m) :
    Smooth.pr (fun v : Smooth.Blocks (P →+ ZMod (2 ^ J)) a m =>
      compatible Grid.u z r v.2.1) ≤ 1 / (2 : ℝ) ^ (10 * n * Fintype.card I) := by
  refine dyadic_blocks_of_grid hJ hz (T := T) ?_ h
  exact fun ι hi y => (Grid.sum_le ι hi y T).trans (by linarith)

/-- Union bound with an explicit contraction estimate. -/
theorem dyadic_union [Finite P] (I : Type*) [Fintype I]
    (hJ : L ≤ J) (hT : (2 : ℝ) ^ L * Grid.q L ^ T ≤ 1)
    (h : 10 * n + 4 * r * T ≤ (L - 1) * m) :
    Smooth.pr (fun v : Smooth.Blocks (P →+ ZMod (2 ^ J)) a m =>
      ∃ z : I → P, Witness.Prescribes (ZMod (2 ^ L)) z ∧ compatible Grid.u z r v.2.1) ≤
      (Nat.card P : ℝ) ^ Fintype.card I / (2 : ℝ) ^ (10 * n * Fintype.card I) := by
  refine dyadic_union_of_grid I hJ (T := T) ?_ h
  exact fun ι hi y => (Grid.sum_le ι hi y T).trans (by linarith)

end Dyadic


end GridCount
