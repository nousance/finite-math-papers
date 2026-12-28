module

public import Review.BinaryProductProof.FrontSignRank
public import Review.ProductCompleteProof.Code

@[expose] public section

/-! # From tables of signs to zero-one tables -/

noncomputable section
namespace SignProjection.Complete

open Set Module
open SignProjection.Front.Parity (twist Signed signs normalize Distinct twist_apply sign_mul sign_sq
  sign_ne)

variable {d : ℕ} {I J I' J' : Type}

/-- Tables of signs that contain all lines of signs in the spans of the lines, once each up to
sign. -/
structure FullSigns (S : Matrix I J ℝ) : Prop where
  bits : ∀ i j, S i j = 1 ∨ S i j = -1
  rows : ∀ i j, S.row i = S.row j ∨ S.row i = -S.row j → i = j
  cols : ∀ i j, S.col i = S.col j ∨ S.col i = -S.col j → i = j
  row_mem : ∀ v, Signed v → v ∈ Submodule.span ℝ (range S.row) → ∃ i, S.row i = v ∨ S.row i = -v
  col_mem : ∀ v, Signed v → v ∈ Submodule.span ℝ (range S.col) → ∃ j, S.col j = v ∨ S.col j = -v

theorem distinct_of {S : Matrix I J ℝ} [Nonempty J] (bits : ∀ i j, S i j = 1 ∨ S i j = -1)
    (h : ∀ i j, S.row i = S.row j ∨ S.row i = -S.row j → i = j) : Distinct S.row := by
  refine ⟨fun i j e => h i j (Or.inl (funext e)), fun i j e => ?_⟩
  obtain rfl := h i j (Or.inr (funext e))
  obtain ⟨y⟩ := ‹Nonempty J›
  have := e y
  change S i y = -S i y at this
  rcases bits i y with a | a <;> rw [a] at this <;> norm_num at this

/-- The rows of the zero-one table are complete if those of the table of signs are. -/
theorem rows_full {S N : Matrix I J ℝ} {s : I → ℝ} {t : J → ℝ} (hs : Signed s) (ht : Signed t)
    (eq : twist S s t = signs N) {x : I} (hx : N.row x = 0) {y : J} (hy : N.col y = 0)
    (mem : ∀ v, Signed v → v ∈ Submodule.span ℝ (range S.row) → ∃ i, S.row i = v ∨ S.row i = -v)
    (v : J → ℝ) (bv : Bits v) (hv : v ∈ Submodule.span ℝ (range N.row)) : ∃ i, N.row i = v := by
  have entry (i j) : S i j = s i * (t j * (1 - 2 * N i j)) := by
    have h := congrFun (congrFun eq i) j
    rw [twist_apply] at h
    change _ = 1 - 2 * N i j at h
    rw [← h]
    linear_combination (-(s i * s i) * S i j) * sign_sq (ht j) - S i j * sign_sq (hs i)
  have key : ∀ w ∈ Submodule.span ℝ (range N.row),
      (fun j => t j * w j) ∈ Submodule.span ℝ (range S.row) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have : (fun j => t j * N.row i j) = (s x / 2) • S.row x - (s i / 2) • S.row i := by
        funext j
        change t j * N i j = s x / 2 * S x j - s i / 2 * S i j
        rw [entry x, entry i, show N x j = 0 from congrFun hx j]
        linear_combination (-(t j) / 2) * sign_sq (hs x) +
          (t j * (1 - 2 * N i j) / 2) * sign_sq (hs i)
      rw [this]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    | zero =>
      have : (fun j => t j * (0 : J → ℝ) j) = 0 := by funext j; simp
      rw [this]; exact Submodule.zero_mem _
    | add u w _ _ hu hw =>
      have : (fun j => t j * (u + w) j) = (fun j => t j * u j) + fun j => t j * w j := by
        funext j; simp [mul_add]
      rw [this]; exact Submodule.add_mem _ hu hw
    | smul c w _ hw =>
      have : (fun j => t j * (c • w) j) = c • fun j => t j * w j := by
        funext j; simp [mul_left_comm]
      rw [this]; exact Submodule.smul_mem _ _ hw
  have vy : v y = 0 := by
    have le : Submodule.span ℝ (range N.row) ≤ LinearMap.ker (LinearMap.proj (R := ℝ) y) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact congrFun hy i
    exact le hv
  have sv : Signed fun j => t j * (1 - 2 * v j) := fun j =>
    sign_mul (ht j) (by rcases bv j with h | h <;> norm_num [h])
  have mv : (fun j => t j * (1 - 2 * v j)) ∈ Submodule.span ℝ (range S.row) := by
    have : (fun j => t j * (1 - 2 * v j)) = s x • S.row x - (2 : ℝ) • fun j => t j * v j := by
      funext j
      change _ = s x * S x j - 2 * (t j * v j)
      rw [entry x, show N x j = 0 from congrFun hx j]
      linear_combination (-(t j)) * sign_sq (hs x)
    rw [this]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))
      (Submodule.smul_mem _ _ (key v hv))
  obtain ⟨i, hi⟩ := mem _ sv mv
  have ny : N i y = 0 := congrFun hy i
  have solve {c : ℝ} (h : ∀ j, s i * (1 - 2 * N i j) = c * (1 - 2 * v j)) : N.row i = v := by
    have hc := h y
    rw [ny, vy] at hc
    funext j
    change N i j = v j
    have e := h j
    rw [show c = s i by linarith] at e
    have := mul_left_cancel₀ (sign_ne (hs i)) e
    linarith
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · refine solve (c := 1) fun j => ?_
    have h : S i j = t j * (1 - 2 * v j) := congrFun hi j
    rw [entry] at h
    apply mul_left_cancel₀ (sign_ne (ht j))
    linarith
  · refine solve (c := -1) fun j => ?_
    have h : S i j = -(t j * (1 - 2 * v j)) := congrFun hi j
    rw [entry] at h
    apply mul_left_cancel₀ (sign_ne (ht j))
    linarith

/-- The zero-one table of a complete table of signs. -/
theorem to_binary [Fintype I] [Fintype J] {S : Matrix I J ℝ} (h : FullSigns S)
    (rank : S.rank = d + 1) :
    ∃ (N : Matrix I J ℝ) (s : I → ℝ) (t : J → ℝ), Signed s ∧ Signed t ∧ Full N ∧ N.rank = d ∧
      ∀ i j, S i j = s i * t j * (1 - 2 * N i j) := by
  have hi : 0 < Fintype.card I := by
    have := S.rank_le_card_height; omega
  have hj : 0 < Fintype.card J := by
    have := S.rank_le_card_width; omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.1 hi
  obtain ⟨y⟩ := Fintype.card_pos_iff.1 hj
  haveI : Nonempty I := ⟨x⟩
  haveI : Nonempty J := ⟨y⟩
  obtain ⟨N, s, t, hs, ht, eq, rk, bin, inj, inj', row, col⟩ := normalize S h.bits
    (distinct_of h.bits h.rows) (distinct_of (S := S.transpose) (fun i j => h.bits j i) h.cols) x y
  refine ⟨N, s, t, hs, ht, ⟨bin, inj, inj', ?_, ?_⟩, by omega, fun i j => ?_⟩
  · exact rows_full hs ht eq row col h.row_mem
  · refine rows_full (S := S.transpose) (N := N.transpose) ht hs ?_ col row h.col_mem
    rw [← SignProjection.Front.Parity.twist_transpose, eq]
    rfl
  · have h := congrFun (congrFun eq i) j
    rw [twist_apply] at h
    change _ = 1 - 2 * N i j at h
    rw [← h]
    linear_combination (-(s i * s i) * S i j) * sign_sq (ht j) - S i j * sign_sq (hs i)

end SignProjection.Complete
