module

public import Review.ExpansionProof.Model
public import Review.NearFair.Analytic.Marginal
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Product laws for column-indexed ternary arrays

The identities below use arbitrary real weights. Marginals require normalization
when coordinates are dropped. Inequalities explicitly require nonnegativity.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m l k d u v : ℕ} {r p b ρ δ : ℝ}

def transpose (x : Sample m l) : Sample l m := fun i j => x j i

def subSample (s : Fin k → Fin m) (t : Fin d → Fin l) (x : Sample m l) : Sample k d :=
  fun j i => x (t j) (s i)

def dropRow (i : Fin (m + 1)) (x : Sample (m + 1) l) : Sample m l :=
  fun j k => x j (i.succAbove k)

def dropCol (j : Fin (l + 1)) (x : Sample m (l + 1)) : Sample m l :=
  fun k => x (j.succAbove k)

@[simp] theorem transpose_transpose (x : Sample m l) : transpose (transpose x) = x := rfl

@[simp] theorem mat_transpose (x : Sample m l) : mat (transpose x) = (mat x).transpose := rfl

theorem mat_subSample (s : Fin k → Fin m) (t : Fin d → Fin l) (x : Sample m l) :
    mat (subSample s t x) = (mat x).submatrix s t := rfl

theorem mat_dropRow (i : Fin (m + 1)) (x : Sample (m + 1) l) :
    mat (dropRow i x) = (mat x).submatrix i.succAbove id := rfl

theorem mat_dropCol (j : Fin (l + 1)) (x : Sample m (l + 1)) :
    mat (dropCol j x) = (mat x).submatrix id j.succAbove := rfl

theorem pos_nonneg (hρ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2) : 0 ≤ pos ρ δ :=
  mul_nonneg (sub_nonneg.mpr hρ) (by linarith [(abs_le.mp hδ).1])

theorem neg_nonneg (hρ : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2) : 0 ≤ neg ρ δ :=
  mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr (abs_le.mp hδ).2)

theorem pos_neg_sum (ρ δ : ℝ) : ρ + pos ρ δ + neg ρ δ = 1 := by
  unfold pos neg
  ring

theorem entryMass_sum (h : r + p + b = 1) : ∑ a : Fin 3, ![r, p, b] a = 1 := by
  rw [Fin.sum_univ_three]
  exact h

theorem entryMass_nonneg (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (a : Fin 3) :
    0 ≤ ![r, p, b] a := by
  fin_cases a
  · exact hr
  · exact hp
  · exact hb

theorem colMass_nonneg (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (y : Word m) :
    0 ≤ colMass r p b y :=
  prod_nonneg fun _ _ => entryMass_nonneg hr hp hb _

theorem weight_nonneg (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (x : Sample m l) :
    0 ≤ weight r p b x :=
  prod_nonneg fun _ _ => colMass_nonneg hr hp hb _

theorem colMass_sum (h : r + p + b = 1) (m : ℕ) :
    ∑ y : Word m, colMass r p b y = 1 := by
  rw [show colMass r p b (m := m) = Tikhomirov.piW (fun _ : Fin m => ![r, p, b]) from rfl,
    Tikhomirov.sum_piW]
  simp only [entryMass_sum h, prod_const_one]

theorem weight_sum (h : r + p + b = 1) (m l : ℕ) :
    ∑ x : Sample m l, weight r p b x = 1 := by
  rw [show weight r p b (m := m) (l := l) =
      Tikhomirov.piW (fun _ : Fin l => colMass r p b (m := m)) from rfl, Tikhomirov.sum_piW]
  simp only [colMass_sum h, prod_const_one]

theorem prob_eq_sum (r p b : ℝ) (E : Sample m l → Prop) :
    prob r p b E = ∑ x, weight r p b x * if E x then 1 else 0 := by
  simp only [prob, mul_ite, mul_one, mul_zero]

theorem prob_eq_Tikhomirov (r p b : ℝ) (E : Sample m l → Prop) :
    prob r p b E = Tikhomirov.prob (weight r p b) E :=
  prob_eq_sum r p b E

theorem prob_congr {E F : Sample m l → Prop} (he : ∀ x, E x ↔ F x) :
    prob r p b E = prob r p b F := by
  rw [show E = F from funext fun x => propext (he x)]

theorem prob_nonneg (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (E : Sample m l → Prop) :
    0 ≤ prob r p b E := by
  rw [prob_eq_Tikhomirov]
  exact Tikhomirov.prob_nonneg (weight_nonneg hr hp hb) E

theorem prob_mono (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    {E F : Sample m l → Prop} (he : ∀ x, E x → F x) :
    prob r p b E ≤ prob r p b F := by
  rw [prob_eq_Tikhomirov, prob_eq_Tikhomirov]
  exact Tikhomirov.prob_mono (weight_nonneg hr hp hb) he

theorem prob_true (h : r + p + b = 1) (m l : ℕ) :
    prob r p b (fun _ : Sample m l => True) = 1 := by
  simp [prob, weight_sum h]

@[simp] theorem prob_false (r p b : ℝ) (m l : ℕ) :
    prob r p b (fun _ : Sample m l => False) = 0 := by
  simp [prob]

theorem prob_le_one (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (h : r + p + b = 1)
    (E : Sample m l → Prop) : prob r p b E ≤ 1 :=
  (prob_mono hr hp hb (fun _ _ => trivial)).trans_eq (prob_true h m l)

theorem prob_not (h : r + p + b = 1) (E : Sample m l → Prop) :
    prob r p b (fun x => ¬ E x) = 1 - prob r p b E := by
  rw [prob_eq_Tikhomirov, prob_eq_Tikhomirov, Tikhomirov.prob_not, weight_sum h]

theorem prob_or_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (E F : Sample m l → Prop) :
    prob r p b (fun x => E x ∨ F x) ≤ prob r p b E + prob r p b F := by
  simp only [prob_eq_Tikhomirov]
  exact Tikhomirov.prob_or_le (weight_nonneg hr hp hb) E F

theorem prob_exists_mem_le {ι : Type*} (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (s : Finset ι) (P : ι → Sample m l → Prop) :
    prob r p b (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prob r p b (P i) := by
  simp only [prob_eq_Tikhomirov]
  exact Tikhomirov.prob_exists_le (weight_nonneg hr hp hb) s P

theorem prob_exists_le {ι : Type*} [Fintype ι] (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (P : ι → Sample m l → Prop) :
    prob r p b (fun x => ∃ i, P i x) ≤ ∑ i, prob r p b (P i) := by
  simpa only [mem_univ, true_and] using prob_exists_mem_le hr hp hb univ P

theorem prob_forall_col (P : Fin l → Word m → Prop) :
    prob r p b (fun x => ∀ j, P j (x j)) =
      ∏ j, ∑ y, if P j y then colMass r p b y else 0 := by
  rw [Fintype.prod_sum]
  unfold prob weight
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_ite_zero]
  congr 1

theorem prob_all_col (l : ℕ) (P : Word m → Prop) :
    prob r p b (fun x : Sample m l => ∀ j, P (x j)) =
      (∑ y, if P y then colMass r p b y else 0) ^ l := by
  rw [prob_forall_col (fun _ => P), prod_const, card_univ, Fintype.card_fin]

theorem prob_kills (l q : ℕ) (w : Fin m → ℤ) :
    prob r p b (fun x : Sample m l => kills q w (mat x)) = atom r p b q w ^ l := by
  change prob r p b (fun x : Sample m l => ∀ j, (q : ℤ) ∣ ∑ i, w i * vector (x j) i) = _
  rw [prob_all_col l (fun y => (q : ℤ) ∣ ∑ i, w i * vector y i)]
  unfold atom
  congr 1
  refine sum_congr rfl fun y _ => ?_
  congr 1

def transposeEquiv (m l : ℕ) : Sample m l ≃ Sample l m where
  toFun := transpose
  invFun := transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose

theorem weight_transpose (x : Sample m l) :
    weight r p b (transpose x) = weight r p b x := by
  unfold weight colMass transpose
  exact prod_comm

theorem expect_transpose (P : Sample m l → ℝ) :
    (∑ x, weight r p b x * P (transpose x)) = ∑ y, weight r p b y * P y := by
  rw [← (transposeEquiv l m).sum_comp (fun y => weight r p b y * P y)]
  exact sum_congr rfl fun x _ => by
    change weight r p b x * P (transpose x) = weight r p b (transpose x) * P (transpose x)
    rw [weight_transpose]

theorem prob_transpose (P : Sample m l → Prop) :
    prob r p b (fun x => P (transpose x)) = prob r p b P := by
  rw [prob_eq_sum, prob_eq_sum]
  exact expect_transpose (fun y => if P y then 1 else 0)

/-! ## Exact conditioning on deleted columns and rows -/

theorem weight_dropCol (j : Fin (l + 1)) (x : Sample m (l + 1)) :
    weight r p b x = colMass r p b (x j) * weight r p b (dropCol j x) :=
  Fin.prod_univ_succAbove (fun k => colMass r p b (x k)) j

theorem weight_dropRow (i : Fin (m + 1)) (x : Sample (m + 1) l) :
    weight r p b x = colMass r p b (transpose x i) * weight r p b (dropRow i x) := by
  rw [← weight_transpose x, ← weight_transpose (dropRow i x)]
  exact weight_dropCol i (transpose x)

theorem expect_splitCol (j : Fin (l + 1)) (P : Sample m l → Word m → ℝ) :
    (∑ x, weight r p b x * P (dropCol j x) (x j)) =
      ∑ y, weight r p b y * ∑ z, colMass r p b z * P y z := by
  let e : Sample m (l + 1) ≃ Sample m l × Word m :=
    (Fin.insertNthEquiv (fun _ => Word m) j).symm.trans (Equiv.prodComm _ _)
  calc
    _ = ∑ yz : Sample m l × Word m,
          weight r p b yz.1 * (colMass r p b yz.2 * P yz.1 yz.2) := by
      rw [← e.sum_comp]
      refine sum_congr rfl fun x _ => ?_
      change weight r p b x * _ =
        weight r p b (dropCol j x) * (colMass r p b (x j) * P (dropCol j x) (x j))
      rw [weight_dropCol j x, mul_comm (colMass _ _ _ _), mul_assoc]
    _ = _ := by simp only [Fintype.sum_prod_type, mul_sum]

theorem prob_splitCol (j : Fin (l + 1)) (P : Sample m l → Word m → Prop) :
    prob r p b (fun x => P (dropCol j x) (x j)) =
      ∑ y, weight r p b y * ∑ z, if P y z then colMass r p b z else 0 := by
  rw [prob_eq_sum, expect_splitCol j (fun y z => if P y z then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]

theorem expect_splitRow (i : Fin (m + 1)) (P : Sample m l → Word l → ℝ) :
    (∑ x, weight r p b x * P (dropRow i x) (transpose x i)) =
      ∑ y, weight r p b y * ∑ z, colMass r p b z * P y z := by
  rw [← expect_transpose (fun x => P (dropRow i x) (transpose x i)),
    ← expect_transpose (fun y => ∑ z, colMass r p b z * P y z)]
  exact expect_splitCol i (fun y z => P (transpose y) z)

theorem prob_splitRow (i : Fin (m + 1)) (P : Sample m l → Word l → Prop) :
    prob r p b (fun x => P (dropRow i x) (transpose x i)) =
      ∑ y, weight r p b y * ∑ z, if P y z then colMass r p b z else 0 := by
  rw [prob_eq_sum, expect_splitRow i (fun y z => if P y z then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]

theorem expect_two_cols (P : Sample m 2 → ℝ) :
    (∑ y, weight r p b y * P y) =
      ∑ u, colMass r p b u * ∑ v, colMass r p b v * P ![u, v] := by
  let e : Sample m 2 ≃ Word m × Word m :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun uv => ![uv.1, uv.2]
      left_inv := fun y => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change weight r p b ![u, v] * P ![u, v] = _
  rw [weight, Fin.prod_univ_two, mul_assoc]
  rfl

theorem prob_splitCols (j : Fin (l + 2)) (k : Fin (l + 1))
    (P : Sample m l → Sample m 2 → Prop) :
    prob r p b (fun x => P (dropCol k (dropCol j x)) ![x j, dropCol j x k]) =
      ∑ y, weight r p b y * prob r p b (P y) := by
  rw [prob_eq_sum, expect_splitCol j (fun y z => if P (dropCol k y) ![z, y k] then 1 else 0),
    expect_splitCol k (fun y v => ∑ u, colMass r p b u * if P y ![u, v] then 1 else 0)]
  refine sum_congr rfl fun y _ => congrArg (weight r p b y * ·) ?_
  rw [prob_eq_sum, expect_two_cols]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_left_comm _ _ _

theorem prob_dropRow (h : r + p + b = 1) (i : Fin (m + 1)) (P : Sample m l → Prop) :
    prob r p b (fun x => P (dropRow i x)) = prob r p b P := by
  rw [prob_splitRow i (fun y _ => P y)]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : P y <;> simp [hy, colMass_sum h]

theorem prob_dropCol (h : r + p + b = 1) (j : Fin (l + 1)) (P : Sample m l → Prop) :
    prob r p b (fun x => P (dropCol j x)) = prob r p b P := by
  rw [prob_splitCol j (fun y _ => P y)]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : P y <;> simp [hy, colMass_sum h]

/-! ## Selection of entries without replacement -/

abbrev Entry (m l : ℕ) := Fin l × Fin m

/-- Coordinate order is (column, row), as for function application on a sample. -/
def readEntries {ι : Type*} (s : ι → Entry m l) (x : Sample m l) : ι → Fin 3 :=
  fun i => x (s i).1 (s i).2

theorem expect_as_entries (P : Sample m l → ℝ) :
    (∑ x, weight r p b x * P x) =
      ∑ y : Entry m l → Fin 3, (∏ a, ![r, p, b] (y a)) * P (Function.curry y) := by
  rw [← (Equiv.curry (Fin l) (Fin m) (Fin 3)).sum_comp]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

/-- Any fixed injective selection has the product distribution, even when
its image does not form a rectangle. -/
theorem expect_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (h : r + p + b = 1)
    {s : ι → Entry m l} (hs : Function.Injective s) (P : (ι → Fin 3) → ℝ) :
    (∑ x, weight r p b x * P (readEntries s x)) =
      ∑ y, (∏ i, ![r, p, b] (y i)) * P y := by
  rw [expect_as_entries]
  exact NearFair.Analytic.expect_piW_embedding
    (fun _ : Entry m l => ![r, p, b]) (fun _ => entryMass_sum h) ⟨s, hs⟩ P

theorem prob_entries {ι : Type*} [Fintype ι] [DecidableEq ι] (h : r + p + b = 1)
    {s : ι → Entry m l} (hs : Function.Injective s) (P : (ι → Fin 3) → Prop) :
    prob r p b (fun x => P (readEntries s x)) =
      ∑ y, if P y then ∏ i, ![r, p, b] (y i) else 0 := by
  rw [prob_eq_sum, expect_entries h hs (fun y => if P y then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]

theorem expect_subSample (h : r + p + b = 1)
    {s : Fin k → Fin m} {t : Fin d → Fin l}
    (hs : Function.Injective s) (ht : Function.Injective t) (P : Sample k d → ℝ) :
    (∑ x, weight r p b x * P (subSample s t x)) = ∑ y, weight r p b y * P y := by
  rw [expect_as_entries P]
  exact expect_entries h (ht.prodMap hs) (fun y => P (Function.curry y))

theorem prob_subSample (h : r + p + b = 1)
    {s : Fin k → Fin m} {t : Fin d → Fin l}
    (hs : Function.Injective s) (ht : Function.Injective t) (P : Sample k d → Prop) :
    prob r p b (fun x => P (subSample s t x)) = prob r p b P := by
  rw [prob_eq_sum, prob_eq_sum]
  exact expect_subSample h hs ht (fun y => if P y then 1 else 0)

theorem prob_subSample_col (h : r + p + b = 1)
    {s : Fin k → Fin m} {t : Fin d → Fin l}
    (hs : Function.Injective s) (ht : Function.Injective t) (j : Fin l) (hj : ∀ i, t i ≠ j)
    (P : Sample k d → Word k → Prop) :
    prob r p b (fun x => P (subSample s t x) (x j ∘ s)) =
      ∑ y, weight r p b y * ∑ z, if P y z then colMass r p b z else 0 := by
  have ht' : Function.Injective (Fin.cons j t : Fin (d + 1) → Fin l) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => hj i hi, ht⟩
  rw [← prob_splitCol (0 : Fin (d + 1)) P,
    ← prob_subSample h hs ht' (fun y => P (dropCol 0 y) (y 0))]
  apply prob_congr
  intro x
  unfold dropCol subSample
  simp [Function.comp_def]

theorem prob_subSample_row (h : r + p + b = 1)
    {s : Fin k → Fin m} {t : Fin d → Fin l}
    (hs : Function.Injective s) (ht : Function.Injective t) (i : Fin m) (hi : ∀ j, s j ≠ i)
    (P : Sample k d → Word d → Prop) :
    prob r p b (fun x => P (subSample s t x) (transpose x i ∘ t)) =
      ∑ y, weight r p b y * ∑ z, if P y z then colMass r p b z else 0 := by
  rw [← prob_transpose, ← expect_transpose (fun y =>
    ∑ z, if P y z then colMass r p b z else 0)]
  exact prob_subSample_col h ht hs i hi (fun y z => P (transpose y) z)

/-! ## Joint laws of disjoint fixed blocks -/

theorem expect_entries_split {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (h : r + p + b = 1)
    {s : ι → Entry m l} {t : κ → Entry m l} (hs : Function.Injective s)
    (ht : Function.Injective t) (hne : ∀ i j, s i ≠ t j) (P : (ι → Fin 3) → (κ → Fin 3) → ℝ) :
    (∑ x, weight r p b x * P (readEntries s x) (readEntries t x)) =
      ∑ y, (∏ i, ![r, p, b] (y i)) * ∑ z, (∏ j, ![r, p, b] (z j)) * P y z := by
  let e := Equiv.sumArrowEquivProdArrow ι κ (Fin 3)
  calc
    _ = ∑ w : ι ⊕ κ → Fin 3, (∏ a, ![r, p, b] (w a)) * P (e w).1 (e w).2 :=
      expect_entries h (hs.sumElim ht hne) (fun w => P (e w).1 (e w).2)
    _ = _ := by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      simp only [mul_sum, Fintype.prod_sum_type, mul_assoc, Equiv.apply_symm_apply]
      rfl

/-- Interpret a selection indexed by a smaller grid as a sample in the usual
column convention. No order preservation or geometric regularity is required. -/
def readBlock (s : Entry k d → Entry m l) (x : Sample m l) : Sample k d :=
  Function.curry (readEntries s x)

theorem prob_readBlock (h : r + p + b = 1)
    {s : Entry k d → Entry m l} (hs : Function.Injective s) (P : Sample k d → Prop) :
    prob r p b (fun x => P (readBlock s x)) = prob r p b P := by
  rw [prob_eq_sum, prob_eq_sum, expect_as_entries (fun y => if P y then 1 else 0)]
  exact expect_entries h hs (fun y => if P (Function.curry y) then 1 else 0)

theorem expect_blocks_split (h : r + p + b = 1)
    {s : Entry k d → Entry m l} {t : Entry u v → Entry m l}
    (hs : Function.Injective s) (ht : Function.Injective t) (hne : ∀ i j, s i ≠ t j)
    (P : Sample k d → Sample u v → ℝ) :
    (∑ x, weight r p b x * P (readBlock s x) (readBlock t x)) =
      ∑ y, weight r p b y * ∑ z, weight r p b z * P y z := by
  rw [expect_as_entries (fun y => ∑ z, weight r p b z * P y z)]
  simp_rw [expect_as_entries (P := P _)]
  exact expect_entries_split h hs ht hne (fun y z => P (Function.curry y) (Function.curry z))

/-- The second block has its full product law after exposure of the first.
This applies to arbitrary adaptive tests of the second block. -/
theorem prob_blocks_split (h : r + p + b = 1)
    {s : Entry k d → Entry m l} {t : Entry u v → Entry m l}
    (hs : Function.Injective s) (ht : Function.Injective t) (hne : ∀ i j, s i ≠ t j)
    (P : Sample k d → Sample u v → Prop) :
    prob r p b (fun x => P (readBlock s x) (readBlock t x)) =
      ∑ y, weight r p b y * prob r p b (P y) := by
  simp only [prob_eq_sum]
  exact expect_blocks_split h hs ht hne (fun y z => if P y z then 1 else 0)

theorem prob_rows_split (h : r + p + b = 1)
    {s : Fin k → Fin m} {t : Fin u → Fin m}
    (hs : Function.Injective s) (ht : Function.Injective t) (hne : ∀ i j, s i ≠ t j)
    (P : Sample k l → Sample u l → Prop) :
    prob r p b (fun x => P (subSample s id x) (subSample t id x)) =
      ∑ y, weight r p b y * prob r p b (P y) :=
  prob_blocks_split h (Function.injective_id.prodMap hs) (Function.injective_id.prodMap ht)
    (fun i j h' => hne i.2 j.2 (congrArg Prod.snd h')) P

theorem prob_cols_split (h : r + p + b = 1)
    {s : Fin d → Fin l} {t : Fin v → Fin l}
    (hs : Function.Injective s) (ht : Function.Injective t) (hne : ∀ i j, s i ≠ t j)
    (P : Sample m d → Sample m v → Prop) :
    prob r p b (fun x => P (subSample id s x) (subSample id t x)) =
      ∑ y, weight r p b y * prob r p b (P y) :=
  prob_blocks_split h (hs.prodMap Function.injective_id) (ht.prodMap Function.injective_id)
    (fun i j h' => hne i.1 j.1 (congrArg Prod.fst h')) P

theorem prob_blocks_and (h : r + p + b = 1)
    {s : Entry k d → Entry m l} {t : Entry u v → Entry m l}
    (hs : Function.Injective s) (ht : Function.Injective t) (hne : ∀ i j, s i ≠ t j)
    (P : Sample k d → Prop) (Q : Sample u v → Prop) :
    prob r p b (fun x => P (readBlock s x) ∧ Q (readBlock t x)) =
      prob r p b P * prob r p b Q := by
  rw [prob_blocks_split h hs ht hne (fun y z => P y ∧ Q z), prob, sum_mul]
  exact sum_congr rfl fun y _ => by by_cases hy : P y <;> simp [hy]

theorem prob_blocks_and_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h : r + p + b = 1) {s : Entry k d → Entry m l} {t : Entry u v → Entry m l}
    (hs : Function.Injective s) (ht : Function.Injective t) (hne : ∀ i j, s i ≠ t j)
    (P : Sample k d → Prop) (Q : Sample k d → Sample u v → Prop) {c : ℝ}
    (hc : ∀ y, P y → prob r p b (Q y) ≤ c) :
    prob r p b (fun x => P (readBlock s x) ∧ Q (readBlock s x) (readBlock t x)) ≤
      prob r p b P * c := by
  rw [prob_blocks_split h hs ht hne (fun y z => P y ∧ Q y z), prob, sum_mul]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : P y
  · simp only [hy, ite_true, true_and]
    exact mul_le_mul_of_nonneg_left (hc y hy) (weight_nonneg hr hp hb y)
  · simp [hy]

end FiniteMath.Boundary
end
