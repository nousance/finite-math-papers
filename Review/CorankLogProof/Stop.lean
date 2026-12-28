module

public import Review.CorankLogProof.Decode
public import Review.CorankLogProof.Seed

@[expose] public section

/-!
# Stopping the reverse sum

Charge the incidence multiplier only at indices above j. The j remaining rows and
columns still meet the real Schur condition, so after summing over the pivot we can
apply a real rank estimate at size t+j.
-/

noncomputable section
namespace CorankLog
open Finset Matrix Corner
open scoped Classical

section Mass

variable {A B : Type*} [Fintype A] [Fintype B] {E : A → B → Prop} {η K D : ℝ}

/-- Sum the last row and one power of the column count. -/
lemma mass_one (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Incidence E η K)
    (s : ℕ) (hd : K + Fintype.card A * (Fintype.card B : ℝ) * η^(s+1) ≤ D)
    (p : ℕ) (X : Finset B) :
    mass E (s+1) (p+1) X ≤ mass E s p X * D := by
  induction p generalizing X with
  | zero =>
    rw [mass_succ]
    have h0 (n : ℕ) (Z : Finset B) : mass E n 0 Z = (Z.card : ℝ)^n := by
      simp [mass, common]
    simp only [h0]
    exact (moment_step hη hK h X s).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  | succ p ih =>
    rw [mass_succ, mass_succ E s p, sum_mul]
    exact sum_le_sum fun y _ => ih _

theorem pairs_stop (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Incidence E η K)
    (hD : 0 ≤ D) {j R : ℕ} (hj : j ≤ R)
    (hd : ∀ s ≥ j, K + Fintype.card A * (Fintype.card B : ℝ) * η^(s+1) ≤ D) :
    (Nat.card (Pairs E R R) : ℝ) ≤ Nat.card (Pairs E j j) * D^(R-j) := by
  rw [count_pairs, count_pairs]
  induction R, hj using Nat.le_induction with
  | base => simp
  | succ R hj ih =>
    rw [Nat.succ_sub hj, pow_succ, ← mul_assoc]
    exact (mass_one hη hK h R (hd R hj) R univ).trans (mul_le_mul_of_nonneg_right ih hD)

end Mass

/-- Incidence is needed at each possible auxiliary rank of the real pivot. -/
def Price (F : Type*) [Field F] (t j : ℕ) (D : ℝ) : Prop :=
  ∀ b ≤ t, ∃ η K : ℝ, 0 ≤ η ∧ 0 ≤ K ∧ Bilinear F b η K ∧
    ∀ s ≥ j, K + (2:ℝ)^(2*b) * η^(s+1) ≤ D

variable {F : Type*} [Field F] {n t j : ℕ} {D : ℝ}

theorem matching_le (hD : 0 ≤ D) (h : Price F t j D) (hj : j ≤ n-t)
    (R C : Positions n t) (U : Base t) :
    (Nat.card {W // matching F R C U.val W} : ℝ) ≤ Nat.card (Seed U j) * D^(n-t-j) := by
  let b := (bits F U.val).rank
  obtain ⟨r, c, hd⟩ := exists_minor (bits F U.val) (le_refl _)
  obtain ⟨η, K, hη, hK, hB, hs⟩ := h b (bits F U.val).rank_le_width
  have hv := ((bits F U.val).submatrix r c).isUnit_nonsing_inv_det
    (isUnit_iff_ne_zero.mpr hd)
  have he := incidence_both _ U.val r c (hB _ hv)
  refine (Nat.cast_le.mpr (encode_le R C hd rfl)).trans
    ((pairs_stop hη hK he hD hj ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (decode_le _ U.val r c j)) (by positivity)))
  intro s hsj
  rw [card_cube, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← two_mul]
  exact hs s hsj

private lemma cover_sum {I X : Type*} [Fintype I] [Finite X] (P : I → X → Prop) (Q : X → Prop)
    (hc : ∀ x, Q x → ∃ i, P i x) :
    (Nat.card {x // Q x} : ℝ) ≤ ∑ i, (Nat.card {x // P i x} : ℝ) := by
  choose f hf using (show ∀ x : {x // Q x}, ∃ i, P i x.val from fun x => hc _ x.property)
  let g : {x // Q x} → Σ i, {x // P i x} := fun x => ⟨f x, x.val, hf x⟩
  have hg : Function.Injective g := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : Σ i, {x // P i x} => z.2.val) he)
  rw [← Nat.cast_sum, ← Nat.card_sigma]
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective g hg)

/-- The cost per removed row and column is uniform over real pivots. -/
theorem stop (hD : 0 ≤ D) (h : Price F t j D) (hj : j ≤ n-t) :
    (Nat.card {W : Square n // (bits ℝ W).rank = t} : ℝ) ≤
      (n.choose t : ℝ)^2 * Nat.card {W : Square (t+j) // (bits ℝ W).rank ≤ t} * D^(n-t-j) := by
  let I := Positions n t × Positions n t × Base t
  let P : I → Square n → Prop := fun i => matching F i.1 i.2.1 i.2.2.val
  have hc (W : Square n) (hw : (bits ℝ W).rank = t) : ∃ i, P i W := by
    obtain ⟨r, c, hu, ha⟩ := simultaneous F W hw
    exact ⟨(r, c, ⟨pivot r c W, hu⟩), ⟨rfl, hu, hw.le⟩, ha⟩
  refine (cover_sum P _ hc).trans ((sum_le_sum (fun i _ =>
    matching_le hD h hj i.1 i.2.1 i.2.2)).trans ?_)
  simp only [I, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, card_positions,
    ← sum_mul]
  simp only [sq, mul_assoc]
  gcongr
  exact seed_le t j

/-- A common bound over the exact ranks yields a tail bound. -/
theorem rank_sum {B : ℝ} {k : ℕ}
    (h : ∀ t ≤ n-k, (Nat.card {W : Square n // (bits ℝ W).rank = t} : ℝ) ≤ B) :
    (Nat.card {W : Square n // (bits ℝ W).rank ≤ n-k} : ℝ) ≤ ((n-k+1 : ℕ) : ℝ) * B := by
  let P := fun (s : Fin (n-k+1)) (W : Square n) => (bits ℝ W).rank = s.val
  have hc (W : Square n) (hw : (bits ℝ W).rank ≤ n-k) : ∃ i, P i W :=
    ⟨⟨_, Nat.lt_succ_of_le hw⟩, rfl⟩
  refine (cover_sum P _ hc).trans ((sum_le_sum (fun i _ =>
    h i.val (Nat.le_of_lt_succ i.isLt))).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end CorankLog
