module

public import Review.BinaryProductProof.FrontOrigins

@[expose] public section

/-! # Reduced sign matrices and their binary tables

Normalize a pivot row and column, accounting for exactly one unit of rank.
The two sign orientations of a line count as only one type. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {X Y : Type}

def Distinct (u : X → Y → ℝ) : Prop :=
  (∀ i j, (∀ x, u i x = u j x) → i = j) ∧ (∀ i j, ¬ ∀ x, u i x = -u j x)

def Signed (v : X → ℝ) := ∀ i, v i = 1 ∨ v i = -1

def scalarRows (M : Matrix X Y ℝ) (s : X → ℝ) : Matrix X Y ℝ :=
  Matrix.of fun i j => s i * M i j

def twist (M : Matrix X Y ℝ) (s : X → ℝ) (t : Y → ℝ) : Matrix X Y ℝ :=
  scalarRows (scalarRows M.transpose t).transpose s

theorem twist_apply (M : Matrix X Y ℝ) (s : X → ℝ) (t : Y → ℝ) (i j) :
    twist M s t i j = s i * (t j * M i j) := rfl

theorem sign_ne {a : ℝ} (h : a = 1 ∨ a = -1) : a ≠ 0 := by
  rcases h with rfl | rfl <;> norm_num

theorem sign_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem sign_sq {a : ℝ} (ha : a = 1 ∨ a = -1) : a*a = 1 := by
  rcases ha with rfl | rfl <;> norm_num

theorem twist_transpose (M : Matrix X Y ℝ) (s : X → ℝ) (t : Y → ℝ) :
    (twist M s t).transpose = twist M.transpose t s := by
  ext i j
  rw [Matrix.transpose_apply, twist_apply, twist_apply, Matrix.transpose_apply, mul_left_comm]

theorem twist_injective {M : Matrix X Y ℝ} {s : X → ℝ} {t : Y → ℝ}
    (hs : Signed s) (ht : Signed t) (hr : Distinct M.row) :
    Function.Injective (twist M s t).row := by
  intro i j e
  have eq (y : Y) : s i * M i y = s j * M j y := by
    have h : s i * (t y * M i y) = s j * (t y * M j y) := congrFun e y
    rw [mul_left_comm, mul_left_comm (s j)] at h
    exact mul_left_cancel₀ (sign_ne (ht y)) h
  by_cases h : s i = s j
  · exact hr.1 i j fun y => mul_left_cancel₀ (sign_ne (hs j)) (h ▸ eq y)
  have opp : s i = -s j := by
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;> simp_all
  refine (hr.2 i j fun y => ?_).elim
  have a := eq y
  rw [opp, neg_mul] at a
  change M i y = -M j y
  apply mul_left_cancel₀ (sign_ne (hs j))
  rw [mul_neg, ← a, neg_neg]

/-- The binary table expressed with sign entries. -/
def signs (M : Matrix X Y ℝ) : Matrix X Y ℝ :=
  Matrix.of fun i j => 1 - 2 * M i j

theorem signs_reduced {M : Matrix X Y ℝ} (hr : Function.Injective M.row)
    (hz : ∃ j, M.col j = 0) : Distinct (signs M).row := by
  constructor
  · intro i j e
    apply hr
    funext k
    have h : 1 - 2 * M i k = 1 - 2 * M j k := e k
    change M i k = M j k
    linarith
  · obtain ⟨k,hk⟩ := hz
    intro i j e
    have h : 1 - 2 * M i k = -(1 - 2 * M j k) := e k
    have hi : M i k = 0 := congrFun hk i
    have hj : M j k = 0 := congrFun hk j
    linarith

variable [Fintype X] [Fintype Y]

theorem scalarRows_rank (M : Matrix X Y ℝ) {s : X → ℝ} (hs : Signed s) :
    (scalarRows M s).rank = M.rank := by
  have eq : Submodule.span ℝ (range (scalarRows M s).row) = Submodule.span ℝ (range M.row) := by
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro _ ⟨i,rfl⟩
      exact Submodule.smul_mem _ (s i) (Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.2
      rintro _ ⟨i,rfl⟩
      apply ((Submodule.span ℝ (range (scalarRows M s).row)).smul_mem_iff (sign_ne (hs i))).1
      exact Submodule.subset_span ⟨i,rfl⟩
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row M, eq]

theorem twist_rank (M : Matrix X Y ℝ) {s : X → ℝ} {t : Y → ℝ} (hs : Signed s) (ht : Signed t) :
    (twist M s t).rank = M.rank := by
  rw [twist, scalarRows_rank _ hs, Matrix.rank_transpose, scalarRows_rank _ ht,
    Matrix.rank_transpose]

omit [Fintype Y] in
theorem signs_rank (M : Matrix X Y ℝ) (hz : ∃ i, M.row i = 0) (hz' : ∃ j, M.col j = 0) :
    (signs M).rank = M.rank + 1 := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := hz'
  let V := Submodule.span ℝ (range M.col)
  let W := Submodule.span ℝ (range (signs M).col)
  have col (y : Y) : (signs M).col y = 1 - (2 : ℝ) • M.col y := rfl
  have one : (1 : X → ℝ) ∈ W := by
    have h : (signs M).col j ∈ W := Submodule.subset_span (Set.mem_range_self j)
    rwa [col, hj, smul_zero, sub_zero] at h
  have eq : W = V ⊔ Submodule.span ℝ {(1 : X → ℝ)} := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨y,rfl⟩
      rw [col]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (V.smul_mem _ (Submodule.subset_span (Set.mem_range_self y))))
    · refine sup_le (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 one)
      rintro _ ⟨y,rfl⟩
      have h := W.sub_mem one (show (signs M).col y ∈ W from
        Submodule.subset_span (Set.mem_range_self y))
      rwa [col, sub_sub_cancel, W.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)] at h
  have outside : (1 : X → ℝ) ∉ V := by
    have le : V ≤ LinearMap.ker (LinearMap.proj i) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y,rfl⟩
      exact congrFun hi y
    exact fun h => one_ne_zero (show (1:ℝ) = 0 from le h)
  have ne : (1 : X → ℝ) ≠ 0 := fun h => outside (h.symm ▸ V.zero_mem)
  have hdim := V.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {(1 : X → ℝ)})
  rw [← eq, (Submodule.disjoint_span_singleton_of_notMem outside).eq_bot,
    finrank_bot, add_zero, finrank_span_singleton ne] at hdim
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col M]
  exact hdim

theorem normalize (M : Matrix X Y ℝ) (hs : ∀ i j, M i j = 1 ∨ M i j = -1)
    (hr : Distinct M.row) (hc : Distinct M.col) (x : X) (y : Y) :
    ∃ (N : Matrix X Y ℝ) (s : X → ℝ) (t : Y → ℝ), Signed s ∧ Signed t ∧
      twist M s t = signs N ∧ M.rank = N.rank + 1 ∧
      (∀ i j, N i j = 0 ∨ N i j = 1) ∧ Function.Injective N.row ∧ Function.Injective N.col ∧
      N.row x = 0 ∧ N.col y = 0 := by
  let s := fun i => M i y
  let t := fun j => M x y * M x j
  have h1 : Signed s := fun i => hs i y
  have h2 : Signed t := fun j => sign_mul (hs x y) (hs x j)
  let U := twist M s t
  let N : Matrix X Y ℝ := Matrix.of fun i j => (1 - U i j) / 2
  have eq : U = signs N := by
    ext i j
    simp only [N, signs, Matrix.of_apply]
    ring
  have row : N.row x = 0 := by
    funext j
    change (1 - M x y * (M x y * M x j * M x j)) / 2 = 0
    rw [mul_assoc, sign_sq (hs x j), mul_one, sign_sq (hs x y)]
    norm_num
  have col : N.col y = 0 := by
    funext i
    change (1 - M i y * (M x y * M x y * M i y)) / 2 = 0
    rw [sign_sq (hs x y), one_mul, sign_sq (hs i y)]
    norm_num
  refine ⟨N,s,t,h1,h2,eq,?_,?_,?_,?_,row,col⟩
  · have rank : U.rank = M.rank := twist_rank M h1 h2
    rwa [eq, signs_rank N ⟨x,row⟩ ⟨y,col⟩, eq_comm] at rank
  · intro i j
    have u : U i j = 1 ∨ U i j = -1 := sign_mul (h1 i) (sign_mul (h2 j) (hs i j))
    rcases u with e | e <;> norm_num [N,e]
  · intro i j e
    apply twist_injective h1 h2 hr
    change U.row i = U.row j
    rw [eq]
    funext k
    have h : N i k = N j k := congrFun e k
    simp [Matrix.row, signs, h]
  · intro i j e
    apply twist_injective (M := M.transpose) h2 h1 hc
    rw [← twist_transpose, show twist M s t = signs N from eq]
    funext k
    have h : N k i = N k j := congrFun e k
    simp [Matrix.row, signs, h]

/-- Reduced signs of rank m+1 have exactly the binary sizes with both zero lines. -/
theorem sign_sizes {m a b : ℕ} :
    (∃ M : Matrix (Fin a) (Fin b) ℝ, M.rank = m+1 ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      Distinct M.row ∧ Distinct M.col) ↔
    m+1 ≤ a ∧ m+1 ≤ b ∧ Below m (a,b) := by
  constructor
  · rintro ⟨M,hM,hs,hr,hc⟩
    have ha : m+1 ≤ a := hM ▸ M.rank_le_card_height.trans_eq (Fintype.card_fin a)
    have hb : m+1 ≤ b := hM ▸ M.rank_le_card_width.trans_eq (Fintype.card_fin b)
    obtain ⟨N,_,_,_,_,_,eq,bin,rows,cols,_⟩ := normalize M hs hr hc ⟨0,by omega⟩ ⟨0,by omega⟩
    have eq' : N.rank = m := by omega
    exact ⟨ha, hb, by simpa [eq'] using sizes N bin rows cols⟩
  · rintro ⟨ha,hb,le⟩
    obtain ⟨M,hM,bin,rows,cols,hz,hw⟩ :=
      realize (z := 1) (w := 1) le_rfl le_rfl ha hb (by simpa)
    refine ⟨signs M, ?_, ?_, signs_reduced rows (hw.2 rfl),
      signs_reduced (M := M.transpose) cols (hz.2 rfl)⟩
    · rw [signs_rank M (hz.2 rfl) (hw.2 rfl), hM]
    · intro i j
      rcases bin i j with h | h <;> norm_num [signs, h]

end SignProjection.Front.Parity
