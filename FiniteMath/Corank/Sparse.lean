module

public import FiniteMath.Corank.Normalize
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Removing sparse mod-two kernel vectors

Section 6 of the dyadic argument. The sample spaces and uniform proportions
are those of the sign-to-binary normalization. The kernel equation is over
the two-element field, while the rank cutoff can be taken over any field.

`sparse_recurrence` includes the entropy bound. `tail_bound` unrolls this
recurrence with exactly the nonsparse estimates needed along one deletion
sequence. `uniform_tail` transfers a uniform Section 5 estimate to the
full small-corank range. The Section 5 estimate itself is a hypothesis.
-/

noncomputable section
namespace Sparse
open Matrix Finset SignRank

variable {n k : ℕ}

/-- A binary column vector, with its arithmetic performed modulo two. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

def Kills (A : Square n) (v : Vec n) : Prop := bits (ZMod 2) A *ᵥ v = 0

/-- The minor left after deleting row r and column p. -/
def minor (r p : Fin (n + 1)) (A : Square (n + 1)) : Square n :=
  fun i j => A (r.succAbove i) (p.succAbove j)

/-- Reduction modulo two determines each bit exactly. -/
def bit : Bool ≃ ZMod 2 :=
  Equiv.ofBijective (fun b => if b then 1 else 0) (by
    rw [Fintype.bijective_iff_injective_and_card, ZMod.card, Fintype.card_bool]
    exact ⟨by intro a b; cases a <;> cases b <;> simp, rfl⟩)

theorem pivot {v : Vec n} (hv : v ≠ 0) : ∃ p, v p = 1 := by
  by_contra! h
  apply hv
  funext j
  obtain ⟨b, hb⟩ := bit.surjective (v j)
  cases b
  · exact hb.symm
  · exact (h j hb.symm).elim

/-- The unique entry in column p forced by the rest of one row. -/
def forced (v : Vec (n + 1)) (p : Fin (n + 1)) (x : Fin n → Bool) : Bool :=
  bit.symm (-(∑ j, bit (x j) * v (p.succAbove j)))

theorem kills_iff_forced {v : Vec (n + 1)} {p : Fin (n + 1)}
    (hp : v p = 1) (A : Square (n + 1)) :
    Kills A v ↔ ∀ i, A i p = forced v p (fun j => A i (p.succAbove j)) := by
  unfold Kills
  rw [funext_iff]
  apply forall_congr'
  intro i
  change (∑ j, bit (A i j) * v j) = 0 ↔ _
  rw [Fin.sum_univ_succAbove _ p, hp, mul_one, ← eq_neg_iff_add_eq_zero,
    forced, Equiv.eq_symm_apply]

/-- Insert the free row x into B, then insert the forced column. -/
def complete (v : Vec (n + 1)) (r p : Fin (n + 1)) (B : Square n)
    (x : Fin n → Bool) : Square (n + 1) :=
  fun i =>
    let y := Fin.insertNth (α := fun _ => Fin n → Bool) r x B i
    Fin.insertNth (α := fun _ => Bool) p (forced v p y) y

theorem kills_complete {v : Vec (n + 1)} {p : Fin (n + 1)} (hp : v p = 1)
    (r : Fin (n + 1)) (B : Square n) (x : Fin n → Bool) :
    Kills (complete v r p B x) v := by
  rw [kills_iff_forced hp]
  intro i
  simp only [complete, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem minor_complete (v : Vec (n + 1)) (r p : Fin (n + 1)) (B : Square n)
    (x : Fin n → Bool) : minor r p (complete v r p B x) = B := by
  funext i j
  simp only [minor, complete, Fin.insertNth_apply_succAbove]

/-- On the kernel event the smaller square and the n remaining bits
of row r can be chosen arbitrarily and recover the original square. -/
def fiberEquiv {v : Vec (n + 1)} {p : Fin (n + 1)} (hp : v p = 1)
    (r : Fin (n + 1)) (P : Square n → Prop) :
    {A : Square (n + 1) // Kills A v ∧ P (minor r p A)} ≃
      {B : Square n // P B} × (Fin n → Bool) where
  toFun A := (⟨minor r p A.val, A.property.2⟩, fun j => A.val r (p.succAbove j))
  invFun z := ⟨complete v r p z.1.val z.2, kills_complete hp _ _ _,
    by rw [minor_complete]; exact z.1.property⟩
  left_inv A := by
    apply Subtype.ext
    have h := (kills_iff_forced hp A.val).mp A.property.1
    change complete v r p (minor r p A.val) (fun j => A.val r (p.succAbove j)) = A.val
    funext i j
    cases i using Fin.succAboveCases r <;> cases j using Fin.succAboveCases p <;>
      simp only [complete, minor, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, h]
    rfl
  right_inv z := by
    apply Prod.ext
    · exact Subtype.ext (minor_complete _ _ _ _ _)
    · funext j
      change complete v r p z.1.val z.2 r (p.succAbove j) = z.2 j
      simp only [complete, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem joint_count {v : Vec (n + 1)} {p : Fin (n + 1)} (hp : v p = 1)
    (r : Fin (n + 1)) (P : Square n → Prop) :
    Nat.card {A : Square (n + 1) // Kills A v ∧ P (minor r p A)} =
      Nat.card {B : Square n // P B} * 2 ^ n := by
  rw [Nat.card_congr (fiberEquiv hp r P), Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- The kernel event has probability 2^(-(n+1)), independently of the minor. -/
theorem joint_probability {v : Vec (n + 1)} {p : Fin (n + 1)} (hp : v p = 1)
    (r : Fin (n + 1)) (P : Square n → Prop) :
    proportion (fun A => Kills A v ∧ P (minor r p A)) =
      proportion P / 2 ^ (n + 1) := by
  have hs : Nat.card (Square (n + 1)) = Nat.card (Square n) * 2 ^ (n + 1) * 2 ^ n := by
    rw [Nat.card_congr (SignRank.split n), Nat.card_prod, card_border,
      mul_assoc, ← pow_add, show 2 * n + 1 = n + 1 + n by omega]
  unfold proportion
  rw [joint_count hp, hs, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)), div_div]

/-- Real-valued form of the uniform proportion, to allow nonintegral exponents. -/
def prob (P : Square n → Prop) : ℝ := (proportion P : ℝ)

private theorem prob_eq (P : Square n → Prop) [DecidablePred P] :
    prob P = (#{A | P A} : ℝ) / Nat.card (Square n) := by
  simp only [prob, proportion, Rat.cast_div, Rat.cast_natCast,
    Nat.card_eq_fintype_card (α := {A // P A}), Fintype.card_subtype]

private theorem prob_mono {P Q : Square n → Prop} (h : ∀ A, P A → Q A) :
    prob P ≤ prob Q := by
  classical
  rw [prob_eq, prob_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun A hA => mem_filter.mpr ⟨mem_univ _, h A (mem_filter.mp hA).2⟩

variable (K : Type*) [Field K]

/-- The corank tail in a binary square of order n. -/
def tail (n k : ℕ) : ℝ := prob fun A : Square n => k ≤ n - (bits K A).rank

/-- Part of the corank tail with no kernel vector in S. -/
def avoiding (n k : ℕ) (S : Finset (Vec n)) : ℝ :=
  prob fun A : Square n => k ≤ n - (bits K A).rank ∧ ∀ v ∈ S, ¬ Kills A v

theorem minor_rank_le (r p : Fin (n + 1)) (A : Square (n + 1)) :
    (bits K (minor r p A)).rank ≤ (bits K A).rank :=
  Matrix.rank_submatrix_le (bits K A) r.succAbove p.succAbove

theorem minor_corank (r p : Fin (n + 1)) (A : Square (n + 1))
    (h : k + 1 ≤ n + 1 - (bits K A).rank) :
    k ≤ n - (bits K (minor r p A)).rank := by
  have := minor_rank_le K r p A
  omega

theorem fixed_vector (k : ℕ) {v : Vec (n + 1)} (hv : v ≠ 0) :
    prob (fun A : Square (n + 1) => Kills A v ∧ k + 1 ≤ n + 1 - (bits K A).rank) ≤
      tail K n k / 2 ^ (n + 1) := by
  obtain ⟨p, hp⟩ := pivot hv
  let P := fun B : Square n => k ≤ n - (bits K B).rank
  refine (prob_mono (Q := fun A => Kills A v ∧ P (minor (Fin.last n) p A))
    fun A h => ⟨h.1, minor_corank K _ _ A h.2⟩).trans ?_
  unfold tail prob
  rw [joint_probability hp, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]

/-- Union bound for a prescribed finite family of nonzero mod-two vectors.
The same vector may occur for many matrices and vice versa. -/
theorem recurrence (k : ℕ) (S : Finset (Vec (n + 1))) (hS : ∀ v ∈ S, v ≠ 0) :
    tail K (n + 1) (k + 1) ≤ avoiding K (n + 1) (k + 1) S +
      (#S : ℝ) * (tail K n k / 2 ^ (n + 1)) := by
  classical
  let P := fun A : Square (n + 1) => k + 1 ≤ n + 1 - (bits K A).rank
  let Q := fun A : Square (n + 1) => P A ∧ ∀ v ∈ S, ¬ Kills A v
  let E := fun v : Vec (n + 1) => fun A => Kills A v ∧ P A
  let F := fun v => univ.filter (E v)
  have hs : univ.filter P ⊆ univ.filter Q ∪ S.biUnion F := by
    intro A hA
    have h := (mem_filter.mp hA).2
    by_cases hv : ∀ v ∈ S, ¬ Kills A v
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h, hv⟩)
    · push Not at hv
      obtain ⟨v, hv, ha⟩ := hv
      exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, ha, h⟩⟩)
  have hc : #(univ.filter P) ≤ #(univ.filter Q) + ∑ v ∈ S, #(F v) :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  calc
    prob P ≤ prob Q + ∑ v ∈ S, prob (E v) := by
      simp only [prob_eq, div_eq_mul_inv, ← sum_mul, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      simpa only [Nat.cast_add, Nat.cast_sum, F] using (Nat.cast_le (α := ℝ)).mpr hc
    _ ≤ prob Q + ∑ _v ∈ S, tail K n k / 2 ^ (n + 1) :=
      add_le_add_right (sum_le_sum fun v hv => fixed_vector K k (hS v hv)) _
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

/-- Hamming weight. -/
def weight (v : Vec n) : ℕ := #{i | v i ≠ 0}

def short (n : ℕ) (τ : ℝ) : Finset (Vec n) :=
  univ.filter fun v => v ≠ 0 ∧ (weight v : ℝ) ≤ τ * n

theorem mem_short {τ : ℝ} {v : Vec n} :
    v ∈ short n τ ↔ v ≠ 0 ∧ (weight v : ℝ) ≤ τ * n := by
  simp [short]

/-- The weight enumerator of the binary cube. -/
theorem weight_sum (n : ℕ) (x : ℝ) :
    ∑ v : Vec n, x ^ weight v = (x + 1) ^ n := by
  have h : (∑ a : ZMod 2, if a ≠ 0 then x else 1) = x + 1 := by
    rw [← Equiv.sum_comp bit]
    simp [bit]
  have hw (v : Vec n) : x ^ weight v = ∏ i, if v i ≠ 0 then x else 1 := by
    rw [← prod_filter, prod_const]
    rfl
  simp_rw [hw]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod 2) => if a ≠ 0 then x else 1)]
  simp only [h, prod_const, card_univ, Fintype.card_fin]

/-- Binary entropy in bits on the open unit interval. -/
def entropy (τ : ℝ) : ℝ :=
  (-τ * Real.log τ - (1 - τ) * Real.log (1 - τ)) / Real.log 2

open Filter Topology in
/-- A positive cutoff can be chosen for every positive entropy budget. -/
theorem exists_cutoff {δ : ℝ} (hd : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧ entropy τ < δ := by
  have ht : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ)) (s := Set.Ioi 0) tendsto_id)
  have hlog : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have he : Tendsto (fun t => entropy t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [entropy, neg_mul, neg_zero, Real.log_one, mul_zero, sub_zero, zero_div]
      using (hlog.neg.sub (ht.mul (ht.log one_ne_zero))).div_const (Real.log 2)
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨τ, ⟨ht₀, ht₁⟩, hτ⟩ := (hr.and (he.eventually (gt_mem_nhds hd))).exists
  exact ⟨τ, ht₀, ht₁, hτ⟩

private theorem entropy_identity {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1) (n : ℕ) :
    (τ / (1 - τ) + 1) ^ n / (τ / (1 - τ)) ^ (τ * n) =
      (2 : ℝ) ^ (entropy τ * n) := by
  have hc : 0 < 1 - τ := sub_pos.mpr ht'
  have hx : 0 < τ / (1 - τ) := div_pos ht hc
  have he : τ / (1 - τ) + 1 = (1 - τ)⁻¹ := by
    field_simp
    ring
  apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), he, Real.log_inv, Real.log_div ht.ne' hc.ne']
  unfold entropy
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp
  ring

/-- The usual entropy bound, including nonintegral weight cutoffs. -/
theorem short_card (n : ℕ) {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1 / 2) :
    (#(short n τ) : ℝ) ≤ (2 : ℝ) ^ (entropy τ * n) := by
  let x := τ / (1 - τ)
  have hc : 0 < 1 - τ := by linarith
  have hx : 0 < x := div_pos ht hc
  have hx' : x ≤ 1 := (div_le_one hc).mpr (by linarith)
  rw [← entropy_identity ht (by linarith)]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr
  calc
    (#(short n τ) : ℝ) * x ^ (τ * n) = ∑ _v ∈ short n τ, x ^ (τ * n) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ short n τ, x ^ weight v := by
      apply sum_le_sum
      intro v hv
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hx hx' (mem_short.mp hv).2
    _ ≤ ∑ v : Vec n, x ^ weight v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pow_nonneg hx.le _)
    _ = (x + 1) ^ n := weight_sum n x

theorem tail_nonneg (n k : ℕ) : 0 ≤ tail K n k := by
  unfold tail prob proportion
  positivity

theorem tail_zero (n : ℕ) : tail K n 0 = 1 := by
  have h : (Nat.card (Square n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold tail prob proportion
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  simp only [Nat.zero_le, Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : Square n => True)
    (fun _ => trivial)), div_self h]

/-- The sparse term of the recurrence now has the claimed exponential cost.
No estimate on matrices avoiding all short vectors is used in this step. -/
theorem sparse_recurrence (n k : ℕ) {τ δ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1 / 2)
    (he : entropy τ ≤ δ) :
    tail K (n + 1) (k + 1) ≤ avoiding K (n + 1) (k + 1) (short (n + 1) τ) +
      (2 : ℝ) ^ (-(1 - δ) * ((n + 1 : ℕ) : ℝ)) * tail K n k := by
  apply (recurrence K k (short (n + 1) τ) (fun _ hv => (mem_short.mp hv).1)).trans
  apply add_le_add_right
  have hc := (short_card (n + 1) ht ht').trans (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))
  have h := div_nonneg (tail_nonneg K n k) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1))
  refine (mul_le_mul_of_nonneg_right hc h).trans (le_of_eq ?_)
  rw [show -(1 - δ) * ((n + 1 : ℕ) : ℝ) =
      δ * ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) by ring,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  ring

/-- Sum of the successive side lengths d + 1 through d + k. -/
def deletionSum (d k : ℕ) : ℝ := d * (k : ℝ) + (k : ℝ) * (k + 1) / 2

theorem deletionSum_succ (d k : ℕ) :
    deletionSum d (k + 1) = ((d + k + 1 : ℕ) : ℝ) + deletionSum d k := by
  unfold deletionSum
  push_cast
  ring

/-- Only the estimates from Section 5 along the deletion sequence are needed.
The induction retains the full sum of side lengths in the exponent. -/
theorem unroll (d k : ℕ) {τ δ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1 / 2)
    (he : entropy τ ≤ δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 4)
    (havoid : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      avoiding K (d + j) j (short (d + j) τ) ≤
        (2 : ℝ) ^ (-(1 - 4 * δ) * ((d + j : ℕ) : ℝ) * j)) :
    tail K (d + k) k ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-(1 - 4 * δ) * deletionSum d k) := by
  induction k with
  | zero => simp [deletionSum, tail_zero]
  | succ k ih =>
    have hi := ih (fun j hj hj' => havoid j hj (Nat.le_succ_of_le hj'))
    let a := -(1 - 4 * δ)
    let N : ℝ := ((d + k + 1 : ℕ) : ℝ)
    have hn : 0 ≤ N := Nat.cast_nonneg _
    have ha : a ≤ 0 := by unfold a; linarith
    have hsum : deletionSum d (k + 1) ≤ N * ((k + 1 : ℕ) : ℝ) := by
      unfold deletionSum N
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hm : (2 : ℝ) ^ (a * N * ((k + 1 : ℕ) : ℝ)) ≤ 2 ^ (a * deletionSum d (k + 1)) := by
      rw [mul_assoc]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonpos_left hsum ha)
    have hs : (2 : ℝ) ^ (-(1 - δ) * N) ≤ 2 ^ (a * N) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by unfold a; linarith) hn)
    refine (sparse_recurrence K (d + k) k ht ht' he).trans ?_
    refine (add_le_add ((havoid (k + 1) (by omega) le_rfl).trans hm)
      (mul_le_mul hs hi (tail_nonneg K _ _) (by positivity))).trans ?_
    rw [deletionSum_succ, mul_add a, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    change (2 : ℝ) ^ (a * N) * 2 ^ (a * deletionSum d k) +
      2 ^ (a * N) * ((k + 1 : ℝ) * 2 ^ (a * deletionSum d k)) ≤
        (((k + 1 : ℕ) : ℝ) + 1) * (2 ^ (a * N) * 2 ^ (a * deletionSum d k))
    push_cast
    exact le_of_eq (by ring)

/-- The bound in Section 6 for the full corank tail, conditional only on the
stated parameter range and the uniform estimate for the nonsparse cases. -/
theorem tail_bound (n k : ℕ) (hk : k ≤ n) {τ δ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1 / 2)
    (he : entropy τ ≤ δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 4)
    (havoid : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      avoiding K (n - k + j) j (short (n - k + j) τ) ≤
        (2 : ℝ) ^ (-(1 - 4 * δ) * ((n - k + j : ℕ) : ℝ) * j)) :
    tail K n k ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-(1 - 4 * δ) * ((n : ℝ) * k - k ^ 2)) := by
  have h := unroll K (n - k) k ht ht' he hd hd' havoid
  rw [Nat.sub_add_cancel hk] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  unfold deletionSum
  rw [Nat.cast_sub hk]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Uniform small-corank conclusion of Section 6. The premise is the Section 5
estimate for matrices with no short kernel vector, uniform for sufficiently
large n and sufficiently small k/n. The thresholds may depend on δ and τ. -/
theorem uniform_tail
    (havoid : ∀ δ τ : ℝ, 0 < δ → δ < 1 / 8 → 0 < τ → τ < 1 / 2 → entropy τ < δ →
      ∃ N : ℕ, ∃ α : ℝ, 0 < α ∧ ∀ n k : ℕ, N ≤ n → 1 ≤ k → (k : ℝ) ≤ α * n →
        avoiding K n k (short n τ) ≤ (2 : ℝ) ^ (-(1 - 4 * δ) * n * k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ n k : ℕ, N ≤ n → 1 ≤ k → (k : ℝ) ≤ ρ * n →
      tail K n k ≤ (2 : ℝ) ^ (-(1 - ε) * n * k) := by
  let δ := min (ε / 6) (1 / 16)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 / 8 := (min_le_right _ _).trans_lt (by norm_num)
  have heps : 6 * δ ≤ ε := by linarith [show δ ≤ ε / 6 from min_le_left _ _]
  obtain ⟨τ, ht, ht', he⟩ := exists_cutoff hd
  obtain ⟨N, α, hα, hu⟩ := havoid δ τ hd hd' ht ht' he
  refine ⟨2 * N, min δ (α / 2), by positivity, ?_⟩
  intro n k hn hk hr
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hk₀ : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : (k : ℝ) ≤ δ * n :=
    hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn₀)
  have hhalf : 2 * k ≤ n := by
    have h : 2 * (k : ℝ) ≤ n := by
      linarith [mul_le_mul_of_nonneg_right hd'.le hn₀]
    exact_mod_cast h
  have hkn : k ≤ n := by omega
  have hb := tail_bound K n k hkn ht ht'.le he.le hd.le (by linarith) (by
    intro j hj hj'
    apply hu _ _ (by omega) hj
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast hj'
    have hαn : (k : ℝ) ≤ α / 2 * n :=
      hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn₀)
    have hdim : (n : ℝ) ≤ 2 * ((n - k + j : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n - k + j) by omega)
    linarith [mul_le_mul_of_nonneg_left hdim hα.le])
  have hpow : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast k.lt_two_pow_self.succ_le
  refine hb.trans ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [mul_le_mul_of_nonneg_right (hk₁.trans hδ) hk₀,
    mul_le_mul_of_nonneg_right hδ hk₀,
    mul_le_mul_of_nonneg_right heps (mul_nonneg hn₀ hk₀),
    mul_nonneg hd.le (sq_nonneg (k : ℝ))]

end Sparse
