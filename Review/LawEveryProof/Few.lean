module

public import Review.LawEveryProof.Crossing
public import Review.LawEveryProof.Phase
public import FiniteMath.Corank.GridCount

@[expose] public section

/-!
# Small coranks: few graphs have many witnesses

Lemma "Few graphs have many witnesses". A uniform homomorphism on `P` can be translated by independently prescribed
values on the witnesses `z₁, …, z_b`, so the mean of the product of the `T`th powers of the bounds `cap` at the
witnesses is at most `(2 / q^L)^b`. Markov's inequality over the `m` independent positions of the middle block gives
the probability `q^(-10 n b)` for one family of witnesses, and there are at most `|P|^b` families. This is Paper 1's
count with the prime `q` in place of `2`.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset JSS
open scoped BigOperators Classical DyadicDual

variable {q : ℕ} [Fact q.Prime]

section General

variable {P R I : Type*} [AddCommGroup P] [AddCommGroup R] [Fintype I] {L T m : ℕ} {z : I → P} {u : R → ℝ}
  {ρ : ℝ}

/-- The values of the `m` homomorphisms pass the product threshold `ρ` at every witness. -/
def Compatible (u : R → ℝ) (ρ : ℝ) (z : I → P) (v : Fin m → P →+ R) : Prop :=
  ∀ i, ρ ≤ ∏ j, u (v j (z i))

variable [Fintype (P →+ R)]

omit [Fact q.Prime] in
/-- One uniform homomorphism, evaluated at all witnesses. -/
theorem one_moment [NeZero (q ^ L)] (hz : Witness.Prescribes (ZMod (q ^ L)) z) (φ : ZMod (q ^ L) →+ R)
    (hu : ∀ x, 0 ≤ u x) (hT : ∀ y, ∑ x, u (y + φ x) ^ T ≤ 2) :
    (𝔼 v : P →+ R, ∏ i, u (v (z i)) ^ T) ≤ (2 / (q : ℝ) ^ L) ^ Fintype.card I := by
  have hq : (0 : ℝ) < (q : ℝ) ^ L := by
    have := NeZero.pos (q ^ L)
    exact_mod_cast this
  have h := Witness.grid_average hz φ (fun _ y => u y ^ T)
  rw [nsmul_eq_mul, Nat.cast_pow, ZMod.card, Nat.cast_pow] at h
  rw [Fintype.expect_eq_sum_div_card, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm,
    h, mul_comm]
  calc
    _ ≤ ∑ _v : P →+ R, ∏ _i : I, (2 : ℝ) := by
      refine sum_le_sum fun v _ => prod_le_prod₀ ?_ (fun _ _ => hT _)
      exact fun _ _ => sum_nonneg fun _ _ => pow_nonneg (hu _) _
    _ = _ := by rw [prod_const, card_univ, sum_const, card_univ, nsmul_eq_mul]

omit [Fintype (P →+ R)] in
private lemma flag_product (hρ : 0 ≤ ρ) (hu : ∀ x, 0 ≤ u x) (v : Fin m → P →+ R) :
    Smooth.flag (Compatible u ρ z v) * (ρ ^ T) ^ Fintype.card I ≤ ∏ j, ∏ i, u (v j (z i)) ^ T := by
  by_cases hc : Compatible u ρ z v
  · rw [Smooth.flag, ite_eq_left hc, one_mul, prod_comm, ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    rw [prod_pow]
    exact pow_le_pow_left₀ hρ (hc i) _
  · rw [Smooth.flag, ite_eq_right hc, zero_mul]
    exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hu _) _

omit [Fact q.Prime] in
/-- Markov's inequality with independent homomorphisms at the `m` positions. -/
theorem moment_tail [NeZero (q ^ L)] (hρ : 0 ≤ ρ) (hz : Witness.Prescribes (ZMod (q ^ L)) z)
    (φ : ZMod (q ^ L) →+ R) (hu : ∀ x, 0 ≤ u x) (hT : ∀ y, ∑ x, u (y + φ x) ^ T ≤ 2) :
    Smooth.pr (Compatible u ρ z : (Fin m → P →+ R) → Prop) * (ρ ^ T) ^ Fintype.card I ≤
      ((2 / (q : ℝ) ^ L) ^ Fintype.card I) ^ m := by
  rw [Smooth.pr, expect_mul]
  calc
    _ ≤ 𝔼 v : Fin m → P →+ R, ∏ j, ∏ i, u (v j (z i)) ^ T :=
      expect_le_expect fun v _ => flag_product hρ hu v
    _ = (𝔼 v : P →+ R, ∏ i, u (v (z i)) ^ T) ^ m := by
      rw [expect_pow, Fintype.piFinset_univ]
    _ ≤ _ := pow_le_pow_left₀
      (expect_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hu _) _)
      (one_moment hz φ hu hT) m

end General

/-- The exponents in the inequality (8). -/
private lemma powers {L m r T n : ℕ} (b : ℕ) (hL : 1 ≤ L) (h : r * T + 10 * n ≤ (L - 1) * m) :
    ((2 / (q : ℝ) ^ L) ^ b) ^ m ≤ 1 / (q : ℝ) ^ (10 * n * b) * ((1 / (q : ℝ) ^ r) ^ T) ^ b := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 : 2 / (q : ℝ) ^ L ≤ 1 / (q : ℝ) ^ (L - 1) := by
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith [pow_pos hq0 l]
  calc
    _ ≤ ((1 / (q : ℝ) ^ (L - 1)) ^ b) ^ m := by gcongr
    _ = 1 / (q : ℝ) ^ ((L - 1) * m * b) := by
      rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, ← pow_mul]
      congr 2
      ring
    _ ≤ 1 / (q : ℝ) ^ ((r * T + 10 * n) * b) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ hq1 (Nat.mul_le_mul_right b h)
    _ = _ := by
      rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, ← pow_mul, div_mul_div_comm, one_mul, ← pow_add]
      congr 2
      ring

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {c : ι → ℕ} {x₁ x₂ : ι} {p δ τ : ℝ} {n k : ℕ}

/-- The bound for one fixed family of witnesses. -/
theorem one_family (S : Scale q p (gap w x₁ x₂) δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) {P : AddSubgroup (Host (q ^ S.J) k)} {b : ℕ} {z : Fin b → P}
    (hz : Witness.Prescribes (ZMod (q ^ S.L)) z) :
    Smooth.pr (Compatible (cap w c x₁ x₂ q) (1 / (q : ℝ) ^ (S.A * k)) z :
      (Fin S.m → DyadicDual.Dual P (q ^ S.J)) → Prop) ≤ 1 / (q : ℝ) ^ (10 * n * b) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hT (y : ZMod (q ^ S.J)) : ∑ x, cap w c x₁ x₂ q (y + gridMap S.hLJ x) ^ S.T ≤ 2 := by
    have h1 := grid_sum_le hw hs hx (gridMap S.hLJ) (gridMap_injective S.hLJ) y S.T
    have h2 := S.grid
    linarith
  have h := moment_tail (m := S.m) (ρ := 1 / (q : ℝ) ^ (S.A * k)) (by positivity) hz (gridMap S.hLJ)
    (cap_nonneg hw hs) hT
  rw [Fintype.card_fin] at h
  exact le_of_mul_le_mul_right (h.trans (powers b S.hL S.moment)) (by positivity)

/-- Lemma "Few graphs have many witnesses", with the union over all families of witnesses. -/
theorem few (S : Scale q p (gap w x₁ x₂) δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) (P : AddSubgroup (Host (q ^ S.J) k)) (a b : ℕ) :
    Smooth.pr (fun v : Graph P a S.m => ∃ z : Fin b → P, Witness.Prescribes (ZMod (q ^ S.L)) z ∧
      Compatible (cap w c x₁ x₂ q) (1 / (q : ℝ) ^ (S.A * k)) z v.2.1) ≤
      (Nat.card P : ℝ) ^ b / (q : ℝ) ^ (10 * n * b) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  let _ : Fintype P := Fintype.ofFinite P
  let bad (v : Graph P a S.m) (z : Fin b → P) := Witness.Prescribes (ZMod (q ^ S.L)) z ∧
    Compatible (cap w c x₁ x₂ q) (1 / (q : ℝ) ^ (S.A * k)) z v.2.1
  have hz (z : Fin b → P) : Smooth.pr (fun v => bad v z) ≤ 1 / (q : ℝ) ^ (10 * n * b) := by
    by_cases hp : Witness.Prescribes (ZMod (q ^ S.L)) z
    · refine (Smooth.pr_mono fun _ h => h.2).trans ?_
      rw [GridCount.middle_probability a (Compatible (cap w c x₁ x₂ q) (1 / (q : ℝ) ^ (S.A * k)) z)]
      exact one_family S hw hs hx hp
    · simp only [bad, hp, false_and, Smooth.pr, Smooth.flag, ite_false, expect_const_zero]
      positivity
  refine (Smooth.pr_union bad hz).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow, ← mul_div_assoc, mul_one]

end FiniteMath.LawEvery.Small
