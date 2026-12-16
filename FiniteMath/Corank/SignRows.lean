module

public import FiniteMath.Corank.Corank

@[expose] public section

/-!
# Rectangular sign counts and extension by independent rows

The definition of probability uses the same count of field-valued sign
matrices as Corank.signProbability. Boolean arrays are a finite model
for proving the counting identities.
-/

noncomputable section
namespace SignRectangle
open Finset Matrix
open scoped Classical

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Rows (m n : ℕ) := Fin m → Row n

variable (K : Type*) [Field K] {m n k : ℕ}

def row (v : Row n) : Fin n → K := fun j => SignRank.sign K (v j)

def matrix (x : Rows m n) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i => row K (x i)

theorem square_matrix (x : Rows n n) : matrix K x = SignRank.signs K x := rfl

def words (m n : ℕ) (P : ℕ → Prop) :=
  (univ : Finset (Rows m n)).filter fun x => P (matrix K x).rank

lemma mem_words {x : Rows m n} {P : ℕ → Prop} :
    x ∈ words K m n P ↔ P (matrix K x).rank :=
  mem_filter.trans (and_iff_right (mem_univ _))

abbrev Event (m n : ℕ) (P : ℕ → Prop) :=
  {A : Matrix (Fin m) (Fin n) K // (∀ i j, A i j = 1 ∨ A i j = -1) ∧ P A.rank}

def fraction (m n : ℕ) (P : ℕ → Prop) : ℝ :=
  (Nat.card (Event K m n P) : ℝ) / 2 ^ (m*n)

def probability (m n k : ℕ) : ℝ := fraction K m n (fun r => r ≤ m-k)

def exactProbability (m n k : ℕ) : ℝ := fraction K m n (fun r => r = m-k)

theorem square_probability : probability K n n k = Corank.signProbability K n k := rfl

theorem probability_nonneg : 0 ≤ probability K m n k := by
  unfold probability fraction
  positivity

def prepend (v : Row n) (x : Rows m n) : Rows (m+1) n :=
  Fin.cons (α := fun _ => Row n) v x

theorem prepend_inj {v w : Row n} {x y : Rows m n} :
    prepend v x = prepend w y ↔ v = w ∧ x = y :=
  Fin.cons_inj

def rowSpace (x : Rows m n) := Submodule.span K (Set.range (matrix K x).row)

theorem rank_rowSpace (x : Rows m n) :
    (matrix K x).rank = Module.finrank K (rowSpace K x) :=
  (Matrix.finrank_span_range_row _).symm

theorem rowSpace_prepend (v : Row n) (x : Rows m n) :
    rowSpace K (prepend v x) =
      Submodule.span K (insert (row K v) (Set.range (matrix K x).row)) := by
  have e : Set.range (matrix K (prepend v x)).row =
      insert (row K v) (Set.range (matrix K x).row) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
  rw [rowSpace, e]

theorem rank_prepend_le (v : Row n) (x : Rows m n) :
    (matrix K (prepend v x)).rank ≤ (matrix K x).rank + 1 := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K {row K v}) (rowSpace K x)
  have ht : Module.finrank K (Submodule.span K {row K v}) ≤ 1 := by
    simpa using (finrank_span_le_card (R := K) ({row K v} : Set (Fin n → K)))
  rw [rank_rowSpace, rank_rowSpace, rowSpace_prepend, Submodule.span_insert]
  unfold rowSpace at hs ⊢
  omega

variable [CharZero K]

lemma signs_distinct : (1 : K) ≠ -1 := by
  rw [Ne, eq_neg_iff_add_eq_zero, one_add_one_eq_two]
  norm_num

lemma sign_injective : Function.Injective (SignRank.sign K) := by
  intro a b
  cases a <;> cases b <;> simp [SignRank.sign, signs_distinct K, (signs_distinct K).symm]

theorem words_card (m n : ℕ) (P : ℕ → Prop) :
    #(words K m n P) = Nat.card (Event K m n P) := by
  let f (x : ↥(words K m n P)) : Event K m n P :=
    ⟨matrix K x.val, fun i j => by
      cases h : x.val i j <;> simp [matrix, row, SignRank.sign, h],
      (mem_words K).mp x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    have e : matrix K x.val = matrix K y.val := congrArg Subtype.val h
    exact Subtype.ext (funext fun i => funext fun j => sign_injective K
      (congrArg (fun M : Matrix (Fin m) (Fin n) K => M i j) e))
  have hs : Function.Surjective f := by
    intro M
    let x : Rows m n := fun i j => decide (M.val i j = -1)
    have e : matrix K x = M.val := by
      ext i j
      rcases M.property.1 i j with h | h <;> simp [matrix, row, SignRank.sign, x, h,
        signs_distinct K]
    refine ⟨⟨x, (mem_words K).mpr (by rw [e]; exact M.property.2)⟩, Subtype.ext e⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem fraction_words (m n : ℕ) (P : ℕ → Prop) :
    fraction K m n P = (#(words K m n P) : ℝ) / 2 ^ (m*n) := by
  rw [words_card, fraction]

theorem exact_le (m n k : ℕ) :
    exactProbability K m n k ≤ probability K m n k := by
  rw [exactProbability, probability, fraction_words, fraction_words]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact (mem_words K).mpr ((mem_words K).mp hx).le

omit [CharZero K] in
theorem prepend_count (hk : k ≤ m) :
    2 ^ n * #(words K m n (fun r => r ≤ m-k)) ≤
      #(words K (m+1) n (fun r => r ≤ m+1-k)) := by
  have hc : #(univ : Finset (Row n)) = 2 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← hc, ← card_product]
  apply card_le_card_of_injOn (fun p => prepend p.1 p.2)
  · intro p hp
    have h := (mem_words K).mp (mem_product.mp hp).2
    apply (mem_words K).mpr
    exact (rank_prepend_le K p.1 p.2).trans (by omega)
  · intro p _ q _ h
    exact Prod.ext (prepend_inj.mp h).1 (prepend_inj.mp h).2

/-- Increasing the number of rows raises the admissible rank by one,
so the probability of short-side corank at least k cannot decrease. -/
theorem extend_one (hk : k ≤ m) :
    probability K m n k ≤ probability K (m+1) n k := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (prepend_count K (n := n) hk)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [probability, probability, fraction_words, fraction_words,
    Nat.succ_mul, pow_add, mul_comm ((2 : ℝ) ^ (m*n))]
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by positivity))
  rw [mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]

theorem extend_rows {l : ℕ} (hk : k ≤ m) (h : m ≤ l) :
    probability K m n k ≤ probability K l n k := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih => exact ih.trans (extend_one K (hk.trans hl))

theorem square_upper (hk : k ≤ m) (hmn : m ≤ n) :
    probability K m n k ≤ Corank.signProbability K n k :=
  extend_rows K hk hmn

end SignRectangle
