module

public import FiniteMath.Corank.Rectangle

@[expose] public section

/-!
# Rectangular arrays of fair bits

Appending rows of free bits gives the upper bound from the square case. For the lower bound at
exact rank, the first rows are independent for at least half the choices, and every further row
is a copy of the first row or zero.
-/

noncomputable section
namespace CorankExtra
open Finset Matrix
open scoped Classical

abbrev Rows (m n : ℕ) := Fin m → Fin n → Bool

variable {m n t k l : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else 0

def row (v : Fin n → Bool) : Fin n → ℝ := fun j => bit (v j)

def mat (x : Rows m n) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i => row (x i)

def words (m n : ℕ) (P : ℕ → Prop) : Finset (Rows m n) := univ.filter fun x => P (mat x).rank

lemma mem_words {x : Rows m n} {P : ℕ → Prop} : x ∈ words m n P ↔ P (mat x).rank :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma bit_injective : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> simp [bit]

lemma mat_injective : Function.Injective (mat (m := m) (n := n)) := by
  intro x y h
  exact funext fun i => funext fun j => bit_injective (congrFun (congrFun h i) j)

lemma card_rows (m n : ℕ) : #(univ : Finset (Rows m n)) = 2 ^ (m*n) := by
  rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm n m]

def space (x : Rows m n) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (mat x).row)

lemma rank_space (x : Rows m n) : (mat x).rank = Module.finrank ℝ (space x) :=
  (Matrix.finrank_span_range_row _).symm

lemma row_mem (x : Rows m n) (i : Fin m) : row (x i) ∈ space x :=
  Submodule.subset_span ⟨i, rfl⟩

lemma space_append (x : Rows m n) (y : Rows l n) :
    space (Fin.append x y) = space x ⊔ space y := by
  unfold space
  rw [← Submodule.span_union]
  congr 1
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by funext j; simp [mat, Matrix.row]⟩
    | right i => exact Or.inr ⟨i, by funext j; simp [mat, Matrix.row]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd l i, by funext j; simp [mat, Matrix.row]⟩
    · exact ⟨Fin.natAdd m i, by funext j; simp [mat, Matrix.row]⟩

lemma rank_append_le (x : Rows m n) (y : Rows l n) :
    (mat (Fin.append x y)).rank ≤ (mat x).rank + l := by
  have h := Submodule.finrank_add_le_finrank_add_finrank (space x) (space y)
  have hy : Module.finrank ℝ (space y) ≤ l := by
    rw [← rank_space]; exact (mat y).rank_le_height
  rw [rank_space, rank_space, space_append]
  omega

lemma append_injective :
    Function.Injective fun p : Rows m n × Rows l n => (Fin.append p.1 p.2 : Rows (m+l) n) := by
  rintro ⟨x, y⟩ ⟨z, w⟩ h
  have h' (i) := congrFun h i
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa using h' (Fin.castAdd l i)
  · simpa using h' (Fin.natAdd m i)

/-- Appending `l` free rows cannot decrease the share of the tail event. -/
theorem append_count (m l n k : ℕ) :
    #(words m n (fun r => r + k ≤ m)) * 2 ^ (l*n) ≤ #(words (m+l) n (fun r => r + k ≤ m+l)) := by
  rw [← card_rows l n, ← card_product]
  apply card_le_card_of_injOn (fun p => Fin.append p.1 p.2)
  · intro p hp
    have h := mem_words.mp (mem_product.mp hp).1
    exact mem_words.mpr ((Nat.add_le_add_right (rank_append_le p.1 p.2) k).trans (by omega))
  · exact fun p _ q _ h => append_injective h

/-- Projection to a basis of the columns of the list of cube points. -/
theorem cube_section (V : Submodule ℝ (Fin n → ℝ)) :
    #{v : Fin n → Bool | row v ∈ V} ≤ 2 ^ Module.finrank ℝ V := by
  let S := (univ : Finset (Fin n → Bool)).filter fun v => row v ∈ V
  let M : Matrix S (Fin n) ℝ := Matrix.of fun v => row v.val
  have hr : M.rank ≤ Module.finrank ℝ V := by
    rw [← Matrix.finrank_span_range_row]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact (mem_filter.mp v.property).2
  obtain ⟨b, hb, hspan, hlin⟩ := exists_linearIndependent ℝ (Set.range M.col)
  let : Fintype b := ((Set.finite_range M.col).subset hb).fintype
  have hbcard := finrank_span_eq_card hlin
  rw [Subtype.range_val, hspan, Matrix.finrank_span_range_col] at hbcard
  choose idx hidx using fun u : b => hb u.property
  let f (v : S) (u : b) := v.val (idx u)
  have hinj : Function.Injective f := by
    intro v w he
    have eq (z : S → ℝ) (hz : z ∈ Submodule.span ℝ b) : z v = z w := by
      induction hz using Submodule.span_induction with
      | mem y hy =>
        let u : b := ⟨y, hy⟩
        change u.val v = u.val w
        rw [← hidx u]
        exact congrArg bit (congrFun he u)
      | zero => rfl
      | add y z _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂]
      | smul a y _ h => simp only [Pi.smul_apply, h]
    apply Subtype.ext
    funext j
    apply bit_injective
    exact eq (M.col j) (by rw [hspan]; exact Submodule.subset_span (Set.mem_range_self _))
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, ← hbcard] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) hr)

def full (t n : ℕ) := words t n (fun r => r = t)

lemma rank_append_one {x : Rows t n} (hx : (mat x).rank = t) {y : Rows 1 n}
    (hy : row (y 0) ∉ space x) : (mat (Fin.append x y)).rank = t + 1 := by
  apply le_antisymm (mat _).rank_le_height
  have hlt : space x < space (Fin.append x y) := by
    rw [space_append]
    refine lt_of_le_not_ge le_sup_left fun h => hy (h ?_)
    exact Submodule.mem_sup_right (row_mem y 0)
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  rw [← rank_space, ← rank_space, hx] at h
  omega

theorem full_step (t n : ℕ) :
    #(full t n) * 2 ^ n ≤ #(full (t+1) n) + 2 ^ (t*n) * 2 ^ t := by
  let B (x : Rows t n) := univ.filter fun y : Rows 1 n => row (y 0) ∈ space x
  let f (p : Rows t n × Rows 1 n) : Rows (t+1) n := Fin.append p.1 p.2
  let bad := univ.biUnion fun x : Rows t n => (B x).image fun y => f (x, y)
  have hB (x : Rows t n) : #(B x) ≤ 2 ^ t := by
    have h : #(B x) ≤ #{v : Fin n → Bool | row v ∈ space x} := by
      apply card_le_card_of_injOn (fun y => y 0)
      · exact fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
      · intro y _ z _ h
        funext i
        rw [Subsingleton.elim i 0]
        exact h
    refine h.trans ((cube_section _).trans (Nat.pow_le_pow_right (by decide) ?_))
    rw [← rank_space]
    exact (mat x).rank_le_height
  have hbad : #bad ≤ 2 ^ (t*n) * 2 ^ t := by
    refine card_biUnion_le.trans ?_
    rw [← card_rows t n, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ => card_image_le.trans (hB x)
  have hc : #(univ : Finset (Rows 1 n)) = 2 ^ n := by rw [card_rows, one_mul]
  rw [← hc, ← card_product, ← card_image_of_injective _ (append_injective (l := 1))]
  refine le_trans (card_le_card ?_) ((card_union_le (full (t+1) n) bad).trans
    (Nat.add_le_add_left hbad _))
  intro z hz
  obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hz
  have hx : (mat x).rank = t := mem_words.mp (mem_product.mp h).1
  by_cases hy : row (y 0) ∈ space x
  · exact mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ _,
      mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩⟩)
  · exact mem_union_left _ (mem_words.mpr (rank_append_one hx hy))

theorem full_aux (t n : ℕ) :
    2 ^ (t*n) * 2 ^ n ≤ #(full t n) * 2 ^ n + 2 ^ (t*n) * 2 ^ t := by
  induction t with
  | zero =>
    have he : full 0 n = univ := by
      ext x
      rw [full, mem_words]
      exact iff_of_true (Nat.eq_zero_of_le_zero (mat x).rank_le_height) (mem_univ _)
    rw [he, card_rows]
    exact Nat.le_add_right _ _
  | succ t ih =>
    rw [Nat.succ_mul, pow_add, pow_succ]
    nlinarith only [Nat.mul_le_mul_right (2 ^ n) ih, Nat.mul_le_mul_right (2 ^ n) (full_step t n)]

/-- With fewer rows than columns, at least half of all arrays have independent rows. -/
theorem full_count (h : t < n) : 2 ^ (t*n) ≤ 2 * #(full t n) := by
  have hh : 2 ^ t * 2 ≤ (2 : ℕ) ^ n := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2 : ℕ) ^ n by positivity)
  nlinarith only [full_aux t n, Nat.mul_le_mul_left (2 ^ (t*n)) hh]

/-- Each further row is a copy of the first one or zero. -/
theorem copy_count (ht : 0 < t) (k : ℕ) :
    #(full t n) * 2 ^ k ≤ #(words (t+k) n (fun r => r = t)) := by
  let i : Fin t := ⟨0, ht⟩
  let c (x : Rows t n) (b : Fin k → Bool) : Rows k n := fun l j => b l && x i j
  have hb : #(univ : Finset (Fin k → Bool)) = 2 ^ k := by simp
  rw [← hb, ← card_product]
  apply card_le_card_of_injOn (fun p => Fin.append p.1 (c p.1 p.2))
  · rintro ⟨x, b⟩ hp
    have hx : (mat x).rank = t := mem_words.mp (mem_product.mp hp).1
    apply mem_words.mpr
    have hle : space (c x b) ≤ space x := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      cases h : b l with
      | false =>
        have e : (mat (c x b)).row l = 0 := by funext j; simp [mat, Matrix.row, row, c, h, bit]
        rw [e]
        exact zero_mem _
      | true =>
        have e : (mat (c x b)).row l = row (x i) := by
          funext j; simp [mat, Matrix.row, row, c, h]
        rw [e]
        exact row_mem x i
    rw [rank_space, space_append, sup_eq_left.mpr hle, ← rank_space, hx]
  · rintro ⟨x, b⟩ hp ⟨y, d⟩ _ h
    have hx : (mat x).rank = t := mem_words.mp (mem_product.mp hp).1
    obtain ⟨rfl, hc⟩ := Prod.ext_iff.mp
      (append_injective (a₁ := (x, c x b)) (a₂ := (y, c y d)) h)
    dsimp only at hc
    have hne : ∃ j, x i j = true := by
      by_contra! hz
      have hli : LinearIndependent ℝ (mat x).row := by
        rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
        exact hx.symm.trans (rank_space x)
      apply hli.ne_zero i
      funext j
      have := hz j
      simp only [Bool.not_eq_true] at this
      simp [mat, Matrix.row, row, bit, this]
    obtain ⟨j, hj⟩ := hne
    refine Prod.ext rfl (funext fun l => ?_)
    simpa [c, hj] using congrFun (congrFun hc l) j

/-- Rank exactly `m - k` is at least as frequent as `n k` prescribed bits. -/
theorem exact_count (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    2 ^ ((m-k)*n) ≤ #(words m n (fun r => r + k = m)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hkm
  rw [Nat.add_sub_cancel]
  have he : words (t+k) n (fun r => r + k = t + k) = words (t+k) n (fun r => r = t) := by
    simp only [Nat.add_right_cancel_iff]
  rw [he]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [zero_mul, pow_zero]
    apply card_pos.mpr
    refine ⟨fun _ _ => false, mem_words.mpr ?_⟩
    have e : mat (fun (_ : Fin (0+k)) (_ : Fin n) => false) = 0 := by
      ext i j; simp [mat, row, bit]
    rw [e, Matrix.rank_zero]
  · have h2 : 2 ≤ (2 : ℕ)^k := by simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    refine (full_count (show t < n by omega)).trans (le_trans ?_ (copy_count ht k))
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ h2

end CorankExtra
