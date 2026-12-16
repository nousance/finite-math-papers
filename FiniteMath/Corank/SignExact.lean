module

public import FiniteMath.Corank.SignRows

@[expose] public section

/-!
# A finite lower bound for exact rectangular rank

A subspace of dimension t contains at most 2^t sign vectors, since
projection onto a set of pivot coordinates is injective there. Exposing
rows leaves at least half the choices full rank for every short matrix.
Each extra row can copy a fixed existing row with either sign.
-/

noncomputable section
namespace SignRectangle
open Finset Matrix
open scoped Classical

variable (K : Type*) [Field K] {m n t : ℕ}

theorem rank_prepend_lt (x : Rows m n) (v : Row n) (hv : row K v ∉ rowSpace K x) :
    (matrix K x).rank < (matrix K (prepend v x)).rank := by
  rw [rank_rowSpace, rank_rowSpace, rowSpace_prepend]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono (Set.subset_insert _ _)) ?_
  intro h
  exact hv (h (Submodule.subset_span (Set.mem_insert _ _)))

theorem rank_prepend_eq (x : Rows m n) (v : Row n) (hv : row K v ∈ rowSpace K x) :
    (matrix K (prepend v x)).rank = (matrix K x).rank := by
  rw [rank_rowSpace, rank_rowSpace, rowSpace_prepend,
    Submodule.span_insert_eq_span (show row K v ∈ Submodule.span K _ from hv)]
  rfl

lemma all_rows (m n : ℕ) : #(univ : Finset (Rows m n)) = 2 ^ (m*n) := by
  rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm n m]

variable [CharZero K]

/-- Projection to a basis of the columns of the list of cube points. -/
theorem sign_section (V : Submodule K (Fin n → K)) :
    #{v : Row n | row K v ∈ V} ≤ 2 ^ Module.finrank K V := by
  let S := (univ : Finset (Row n)).filter fun v => row K v ∈ V
  let M : Matrix S (Fin n) K := Matrix.of fun v => row K v.val
  have hr : M.rank ≤ Module.finrank K V := by
    rw [← Matrix.finrank_span_range_row]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact (mem_filter.mp v.property).2
  obtain ⟨b, hb, hspan, hlin⟩ := exists_linearIndependent K (Set.range M.col)
  let : Fintype b := ((Set.finite_range M.col).subset hb).fintype
  have hbcard := finrank_span_eq_card hlin
  rw [Subtype.range_val, hspan, Matrix.finrank_span_range_col] at hbcard
  choose idx hidx using fun u : b => hb u.property
  let f (v : S) (u : b) := v.val (idx u)
  have hinj : Function.Injective f := by
    intro v w he
    have eq (z : S → K) (hz : z ∈ Submodule.span K b) : z v = z w := by
      induction hz using Submodule.span_induction with
      | mem y hy =>
        let u : b := ⟨y, hy⟩
        change u.val v = u.val w
        rw [← hidx u]
        exact congrArg (SignRank.sign K) (congrFun he u)
      | zero => rfl
      | add y z _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂]
      | smul a y _ h => simp only [Pi.smul_apply, h]
    apply Subtype.ext
    funext j
    apply sign_injective K
    exact eq (M.col j) (by rw [hspan]; exact Submodule.subset_span (Set.mem_range_self _))
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, ← hbcard] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) hr)

def full (m n : ℕ) := words K m n (fun r => r = m)

theorem full_step (m n : ℕ) :
    2 ^ n * #(full K m n) ≤ #(full K (m+1) n) + 2 ^ (m*n) * 2 ^ m := by
  let B (x : Rows m n) :=
    ((univ : Finset (Row n)).filter fun v => row K v ∈ rowSpace K x).image
      (fun v => prepend v x)
  let f (p : Row n × Rows m n) := prepend p.1 p.2
  have hB : #(univ.biUnion B) ≤ 2 ^ (m*n) * 2 ^ m := by
    refine card_biUnion_le.trans ?_
    rw [← all_rows m n, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ => ?_
    refine card_image_le.trans ((sign_section K (rowSpace K x)).trans ?_)
    rw [← rank_rowSpace]
    exact Nat.pow_le_pow_right (by decide) (matrix K x).rank_le_height
  have hn : #(univ : Finset (Row n)) = 2 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hi : Function.Injective f := by
    intro p q h
    exact Prod.ext (prepend_inj.mp h).1 (prepend_inj.mp h).2
  rw [← hn, ← card_product, ← card_image_of_injective _ hi]
  refine le_trans ?_ (Nat.add_le_add_left hB _)
  refine le_trans ?_ (card_union_le (full K (m+1) n) (univ.biUnion B))
  apply card_le_card
  intro z hz
  obtain ⟨⟨v, x⟩, h, rfl⟩ := mem_image.mp hz
  have hx : (matrix K x).rank = m := (mem_words K).mp (mem_product.mp h).2
  by_cases hv : row K v ∈ rowSpace K x
  · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨x, mem_univ _,
      mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩))
  · apply mem_union.mpr
    left
    apply (mem_words K).mpr
    have hi := rank_prepend_lt K x v hv
    rw [hx] at hi
    exact le_antisymm (matrix K (prepend v x)).rank_le_height hi

theorem full_count_aux (m n : ℕ) :
    2 ^ (m*n) * 2 ^ n ≤ #(full K m n) * 2 ^ n + 2 ^ (m*n) * 2 ^ m := by
  induction m with
  | zero =>
    have he : full K 0 n = univ := by
      ext x
      rw [full, mem_words]
      exact iff_of_true (Nat.eq_zero_of_le_zero (matrix K x).rank_le_height) (mem_univ _)
    rw [he, all_rows]
    exact Nat.le_add_right _ _
  | succ m ih =>
    rw [Nat.succ_mul, pow_add, pow_succ]
    nlinarith only [Nat.mul_le_mul_right (2 ^ n) ih,
      Nat.mul_le_mul_right (2 ^ n) (full_step K m n)]

/-- In a strictly wider matrix the full row rank probability is at least one half. -/
theorem full_count (h : m < n) : 2 ^ (m*n) ≤ 2 * #(full K m n) := by
  have hh : 2 ^ m * 2 ≤ (2 : ℕ) ^ n := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2 : ℕ) ^ n by positivity)
  nlinarith only [full_count_aux K m n, Nat.mul_le_mul_left (2 ^ (m*n)) hh]

private def copy (b : Bool) (v : Row n) : Row n := fun j => b ^^ v j

omit [CharZero K] in
private lemma copy_mem (x : Rows m n) (i : Fin m) (b : Bool) :
    row K (copy b (x i)) ∈ rowSpace K x := by
  have h : row K (x i) ∈ rowSpace K x := Submodule.subset_span (Set.mem_range_self i)
  cases b with
  | false =>
    have he : copy false (x i) = x i := by
      funext j
      simp [copy]
    rw [he]
    exact h
  | true =>
    have he : row K (copy true (x i)) = -row K (x i) := by
      funext j
      cases hj : x i j <;> simp [copy, row, SignRank.sign, hj]
    rw [he]
    exact (rowSpace K x).neg_mem h

omit [CharZero K] in
theorem copy_step (hm : 0 < m) (hn : 0 < n) (t : ℕ) :
    2 * #(words K m n (fun r => r = t)) ≤ #(words K (m+1) n (fun r => r = t)) := by
  let i : Fin m := ⟨0, hm⟩
  let f (p : Bool × Rows m n) := prepend (copy p.1 (p.2 i)) p.2
  have hi : Function.Injective f := by
    rintro ⟨b, x⟩ ⟨c, y⟩ he
    have eq : copy b (x i) = copy c (y i) ∧ x = y := prepend_inj.mp he
    obtain ⟨e, rfl⟩ := eq
    have hz := congrFun e ⟨0, hn⟩
    unfold copy at hz
    cases b <;> cases c <;> cases x i ⟨0, hn⟩ <;> simp_all
  rw [← show #(univ : Finset Bool) = 2 by simp, ← card_product,
    ← card_image_of_injective _ hi]
  apply card_le_card
  intro z hz
  obtain ⟨⟨b, x⟩, h, rfl⟩ := mem_image.mp hz
  apply (mem_words K).mpr
  change (matrix K (prepend (copy b (x i)) x)).rank = t
  rw [rank_prepend_eq K x _ (copy_mem K x i b)]
  exact (mem_words K).mp (mem_product.mp h).2

omit [CharZero K] in
theorem copy_count (ht : 0 < t) (hn : 0 < n) (k : ℕ) :
    2 ^ k * #(full K t n) ≤ #(words K (t+k) n (fun r => r = t)) := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (copy_step K (by omega) hn t)

theorem exact_count (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) :
    2 ^ ((m-k)*n) ≤ #(words K m n (fun r => r = m-k)) := by
  have h := copy_count K (t := m-k) (by omega) (n := n) (by omega) k
  rw [Nat.sub_add_cancel hkm.le] at h
  have h2 : 2 ≤ (2 : ℕ)^k := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  exact (full_count K (show m-k < n by omega)).trans ((Nat.mul_le_mul_right _ h2).trans h)

/-- Signed copies offset the possible loss of a factor two from the
initial full-rank block, even at corank one. -/
theorem exact_lower (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) :
    (2 : ℝ)^(-(n : ℝ)*k) ≤ exactProbability K m n k := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (exact_count K hk hkm hmn)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [exactProbability, fraction_words]
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by positivity))
  have he : m*n = (m-k)*n + n*k := by
    rw [mul_comm n k, ← Nat.add_mul, Nat.sub_add_cancel hkm.le]
  rw [he, pow_add, neg_mul, Real.rpow_neg (by norm_num), ← Nat.cast_mul, Real.rpow_natCast]
  exact le_of_eq (by field_simp)

end SignRectangle
