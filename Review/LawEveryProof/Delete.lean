module

public import Review.LawEveryProof.Choice

@[expose] public section

/-!
# Small coranks: sparse kernel vectors

Lemma 20.1 and the count (47) before it. If a matrix of corank at least `k + 1` kills a nonzero vector `u` of weight at
most `τ n` modulo `q`, then one column with `u i ≠ 0` is determined by the others, and deleting it together with
the last row leaves a matrix of corank at least `k`.

The number of vectors of weight at most `τ n` is bounded by the weight enumerator `(1 + (q-1) y)^n` for a small `y`,
not by the entropy as in the paper. Only the consequence is needed: for a suitable `τ > 0` there are at most
`exp(ε n)` of them.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ} {p τ : ℝ} {n k : ℕ}

/-- The nonzero vectors over `F_q` of weight at most `τ n`. Their number is `N_τ(n)`. -/
def short (q n : ℕ) [NeZero q] (τ : ℝ) : Finset (Fin n → ZMod q) :=
  univ.filter fun u => u ≠ 0 ∧ (#{j | u j ≠ 0} : ℝ) ≤ τ * n

/-- The weight enumerator of `F_q^n`. -/
lemma enumerator (n : ℕ) (y : ℝ) :
    ∑ u : Fin n → ZMod q, y ^ #{j | u j ≠ 0} = (1 + (q - 1 : ℝ) * y) ^ n := by
  have h : (∑ a : ZMod q, if a ≠ 0 then y else 1) = 1 + (q - 1 : ℝ) * y := by
    rw [← add_sum_erase univ _ (mem_univ (0 : ZMod q)), sum_congr rfl (g := fun _ => y)
      fun a ha => ite_eq_left (ne_of_mem_erase ha), sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_sub (Fact.out : q.Prime).one_le]
    simp
  have hw (u : Fin n → ZMod q) : y ^ #{j | u j ≠ 0} = ∏ j, if u j ≠ 0 then y else 1 := by
    rw [← prod_filter, prod_const]
  simp_rw [hw]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod q) => if a ≠ 0 then y else 1)]
  simp only [h, prod_const, card_univ, Fintype.card_fin]

/-- The count of sparse vectors with a free parameter `y`. -/
lemma card_short_le (n : ℕ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (τ : ℝ) :
    (#(short q n τ) : ℝ) ≤ Real.exp ((q * y - τ * Real.log y) * n) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
  have h1 : (#(short q n τ) : ℝ) * y ^ (τ * n) ≤ Real.exp (q * y * n) := by
    calc
      (#(short q n τ) : ℝ) * y ^ (τ * n) = ∑ _u ∈ short q n τ, y ^ (τ * n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ short q n τ, y ^ #{j | u j ≠ 0} := by
        refine sum_le_sum fun u hu => ?_
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hy hy1 (mem_filter.mp hu).2.2
      _ ≤ ∑ u : Fin n → ZMod q, y ^ #{j | u j ≠ 0} :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pow_nonneg hy.le _
      _ = (1 + (q - 1 : ℝ) * y) ^ n := enumerator n y
      _ ≤ Real.exp (q * y) ^ n := by
        refine pow_le_pow_left₀ (by nlinarith) ?_ n
        have := Real.add_one_le_exp ((q : ℝ) * y)
        linarith
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h2 : y ^ (τ * n) = Real.exp (τ * Real.log y * n) := by
    rw [Real.rpow_def_of_pos hy]
    congr 1
    ring
  rw [h2, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h1
  refine h1.trans_eq ?_
  congr 1
  ring

/-- The use of (47): a cutoff `τ` for which there are at most `exp(ε n)` sparse vectors, for every `n`. -/
theorem exists_cutoff (q : ℕ) [Fact q.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ ∀ n : ℕ, (#(short q n τ) : ℝ) ≤ Real.exp (ε * n) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  set y : ℝ := min 1 (ε / (2 * q)) with hy
  have hy0 : 0 < y := lt_min one_pos (by positivity)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hqy : q * y ≤ ε / 2 := by
    calc (q : ℝ) * y ≤ q * (ε / (2 * q)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hq.le
      _ = ε / 2 := by field_simp
  have hlog : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy0.le hy1)
  set c : ℝ := -Real.log y + 1 with hc
  have hc0 : 0 < c := by linarith
  refine ⟨min (1 / 2) (ε / (2 * c)), lt_min (by norm_num) (by positivity), min_le_left _ _, fun n => ?_⟩
  refine (card_short_le n hy0 hy1 _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)))
  have h1 : min (1 / 2) (ε / (2 * c)) * -Real.log y ≤ ε / (2 * c) * c :=
    mul_le_mul (min_le_right _ _) (by linarith) hlog (by positivity)
  have h2 : ε / (2 * c) * c = ε / 2 := by field_simp
  linarith

omit [Fintype ι] in
/-- Deleting one column and the last row lowers the corank by at most one. -/
lemma lowRank_minor (x : ι → ℤ_[q]) (i : Fin (n + 1)) {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ι}
    (h : LowRank x (k + 1) X) : LowRank x k (X.submatrix Fin.castSucc i.succAbove) := by
  unfold LowRank at h ⊢
  have h1 : ((X.submatrix Fin.castSucc i.succAbove).map fun s => (x s : ℚ_[q])).rank ≤
      (X.map fun s => (x s : ℚ_[q])).rank :=
    Matrix.rank_submatrix_le (X.map fun s => (x s : ℚ_[q])) Fin.castSucc i.succAbove
  omega

/-- One prescribed column has probability at most `p^m`. -/
lemma column_le (hw : ∀ s, 0 < w s) (hp0 : 0 ≤ p) (hp : ∀ s, w s ≤ p) (m : ℕ)
    (B : Matrix (Fin m) Unit ι → Prop) (hB : ∀ Y Z, B Y → B Z → Y = Z) : JSS.Sparse.mass w B ≤ p ^ m := by
  by_cases h : ∃ Z, B Z
  · obtain ⟨Z, hZ⟩ := h
    have h1 : JSS.Sparse.mass w B = JSS.Sparse.weight w Z := by
      unfold JSS.Sparse.mass
      rw [Fintype.sum_eq_single Z fun Y hY => ite_eq_right fun h => hY (hB Y Z h hZ), ite_eq_left hZ]
    rw [h1]
    calc JSS.Sparse.weight w Z = ∏ r, w (Z r ()) := by simp [JSS.Sparse.weight]
      _ ≤ ∏ _r : Fin m, p := prod_le_prod₀ (fun r _ => (hw _).le) fun r _ => hp _
      _ = p ^ m := by simp
  · have h1 : JSS.Sparse.mass w B = 0 := Fintype.sum_eq_zero _ fun Y => ite_eq_right fun hY => h ⟨Y, hY⟩
    rw [h1]
    exact pow_nonneg hp0 m

/-- One vector `u`: the column at a position with `u i ≠ 0` is determined by the other columns, and the matrix without
this column and without the last row still has corank at least `k`. -/
theorem fixed_vector (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (hp0 : 0 ≤ p) (hp : ∀ s, w s ≤ p) (x : ι → ℤ_[q])
    (hx : Function.Injective fun s => PadicInt.toZMod (x s)) (n k : ℕ) {u : Fin (n + 1) → ZMod q} (hu : u ≠ 0) :
    JSS.Sparse.mass w (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) ι =>
        LowRank x (k + 1) X ∧ (X.map fun s => PadicInt.toZMod (x s)) *ᵥ u = 0) ≤
      JSS.Sparse.mass w (fun Y : Matrix (Fin n) (Fin n) ι => LowRank x k Y) * p ^ (n + 1) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  let f : Unit ↪ Fin (n + 1) := ⟨fun _ => i, fun _ _ _ => rfl⟩
  let e : Fin (n + 1) ↪ Fin (n + 1) := Function.Embedding.refl _
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ι → Prop := fun X => LowRank x k (X.submatrix Fin.castSucc i.succAbove)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ι → Matrix (Fin (n + 1)) Unit ι → Prop := fun X Z =>
    ∀ r, PadicInt.toZMod (x (Z r ())) * u i +
      ∑ j, PadicInt.toZMod (x (X r (i.succAbove j))) * u (i.succAbove j) = 0
  have hout (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ι) (Y : Matrix (Fin (n + 1)) Unit ι) (r j) :
      JSS.Sparse.replace e f X Y r (i.succAbove j) = X r (i.succAbove j) :=
    JSS.Sparse.replace_out e f X Y fun ⟨_, h⟩ => i.succAbove_ne j (congrArg Prod.snd h).symm
  have hE (X Y) : E (JSS.Sparse.replace e f X Y) ↔ E X := by
    have h : (JSS.Sparse.replace e f X Y).submatrix Fin.castSucc i.succAbove =
        X.submatrix Fin.castSucc i.succAbove := by
      ext r j
      exact hout X Y _ j
    simp only [E, h]
  have hB (X Y Z) : B (JSS.Sparse.replace e f X Y) Z ↔ B X Z := by simp only [B, hout]
  have hb (X) : JSS.Sparse.mass w (B X) ≤ p ^ (n + 1) := by
    refine column_le hw hp0 hp _ _ fun Y Z hY hZ => ?_
    ext r c
    have h := (hY r).trans (hZ r).symm
    exact hx (mul_right_cancel₀ hi (add_right_cancel h))
  have hsub : JSS.Sparse.mass w E = JSS.Sparse.mass w (fun Y : Matrix (Fin n) (Fin n) ι => LowRank x k Y) :=
    JSS.Sparse.mass_submatrix (⟨Fin.castSucc, Fin.castSucc_injective n⟩ : Fin n ↪ Fin (n + 1))
      (⟨i.succAbove, Fin.succAbove_right_injective⟩ : Fin n ↪ Fin (n + 1)) hw hs _
  rw [← hsub]
  refine (JSS.Sparse.mass_mono hw fun X hX => ?_).trans (JSS.Sparse.mass_rect_le e f hw hs E B hE hB hb)
  refine ⟨lowRank_minor x i hX.1, fun r => ?_⟩
  have h := congrFun hX.2 r
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h
  rw [Fin.sum_univ_succAbove _ i] at h
  exact h

/-- Lemma 20.1, for the size `n + 1` and the corank `k + 1`. -/
theorem delete (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (hp0 : 0 ≤ p) (hp : ∀ s, w s ≤ p) (x : ι → ℤ_[q])
    (hx : Function.Injective fun s => PadicInt.toZMod (x s)) (τ : ℝ) (n k : ℕ) :
    JSS.Sparse.mass w (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) ι => LowRank x (k + 1) X) ≤
      JSS.Sparse.mass w (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) ι => LowRank x (k + 1) X ∧ NoSparse x τ X) +
        #(short q (n + 1) τ) * p ^ (n + 1) *
          JSS.Sparse.mass w (fun Y : Matrix (Fin n) (Fin n) ι => LowRank x k Y) := by
  let K (u : Fin (n + 1) → ZMod q) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ι) : Prop :=
    LowRank x (k + 1) X ∧ (X.map fun s => PadicInt.toZMod (x s)) *ᵥ u = 0
  have h1 : JSS.Sparse.mass w (fun X => ∃ u : short q (n + 1) τ, K u X) ≤
      #(short q (n + 1) τ) * (JSS.Sparse.mass w (fun Y : Matrix (Fin n) (Fin n) ι => LowRank x k Y) * p ^ (n + 1)) := by
    have h := JSS.Sparse.mass_union_le hw (fun X => ∃ u : short q (n + 1) τ, K u X)
      (fun u : short q (n + 1) τ => K u) (fun X hX => hX)
      fun u => fixed_vector hw hs hp0 hp x hx n k (mem_filter.mp u.2).2.1
    simpa only [Fintype.card_coe] using h
  have h2 : JSS.Sparse.mass w (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) ι => LowRank x (k + 1) X) ≤
      JSS.Sparse.mass w (fun X => (LowRank x (k + 1) X ∧ NoSparse x τ X) ∨ ∃ u : short q (n + 1) τ, K u X) := by
    refine JSS.Sparse.mass_mono hw fun X hX => ?_
    by_cases h : NoSparse x τ X
    · exact Or.inl ⟨hX, h⟩
    · right
      unfold NoSparse at h
      push Not at h
      obtain ⟨u, hu, hk, hle⟩ := h
      exact ⟨⟨u, mem_filter.mpr ⟨mem_univ _, hu, hle⟩⟩, hX, hk⟩
  refine h2.trans ((JSS.Sparse.mass_or_le hw _ _).trans (add_le_add le_rfl (h1.trans_eq ?_)))
  ring

end FiniteMath.LawEvery.Small
