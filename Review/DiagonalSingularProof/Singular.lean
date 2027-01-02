module

public import Review.DiagonalSingularProof.Nets
public import Review.DiagonalMomentProof.Moment
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! # Singular values of a centered regular table -/

set_option autoImplicit false

noncomputable section
namespace DiagonalSingular
open Finset Module DiagonalMoment
open DiagonalIdentities (Regular w)
open scoped Classical Matrix.Norms.L2Operator

variable {m n d e r : ℕ}

/-- The value of U V against W. -/
def pairing (W : Fin m → Fin n → ℝ) (U : Matrix (Fin m) (Fin r) ℝ) (V : EuclideanSpace ℝ (Fin r × Fin n)) : ℝ :=
  ∑ i, ∑ l, (∑ k, U i k * V (k, l)) * W i l

lemma frob {U : Matrix (Fin m) (Fin r) ℝ} (hU : ‖U‖ ≤ 1) {V : EuclideanSpace ℝ (Fin r × Fin n)} (hV : ‖V‖ ≤ 1) :
    ∑ i, ∑ l, (∑ k, U i k * V (k, l)) ^ 2 ≤ 1 := by
  have col : ∀ l, ∑ i, (∑ k, U i k * V (k, l)) ^ 2 ≤ ∑ k, V (k, l) ^ 2 := by
    intro l
    have h := Matrix.l2_opNorm_mulVec U fun k => V (k, l)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
    have h3 : ‖U‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hU
    refine le_trans (b := ‖U‖ ^ 2 * ∑ k, V (k, l) ^ 2) h2 ?_
    exact mul_le_of_le_one_left (sum_nonneg fun k _ => sq_nonneg _) h3
  rw [sum_comm]
  refine (sum_le_sum fun l _ => col l).trans ?_
  rw [sum_comm, ← Fintype.sum_prod_type' (f := fun k l => V (k, l) ^ 2)]
  have := EuclideanSpace.real_norm_sq_eq V
  rw [← this]; exact pow_le_one₀ (norm_nonneg _) hV

/-- Markov's inequality for one linear form. -/
lemma tail (B : Fin m → Fin n → ℝ) (hB : ∑ i, ∑ l, B i l ^ 2 ≤ 1) {y : ℝ} (y0 : 0 ≤ y) :
    (#((tables m n d e).filter fun H => y < |∑ i, ∑ l, B i l * w (d / n) H i l|) : ℝ) ≤
      #(tables m n d e) * (2 * Real.exp (-y ^ 2 / 8)) := by
  have one : ∀ B : Fin m → Fin n → ℝ, ∑ i, ∑ l, B i l ^ 2 ≤ 1 →
      (#((tables m n d e).filter fun H => y < ∑ i, ∑ l, B i l * w (d / n) H i l) : ℝ) ≤ #(tables m n d e) * Real.exp (-y ^ 2 / 8) := by
    intro B hB
    have mo := moment (d := d) (e := e) (y / 4) B
    have E0 := Real.exp_pos (y ^ 2 / 4)
    have h1 : #((tables m n d e).filter fun H => y < ∑ i, ∑ l, B i l * w (d / n) H i l) * Real.exp (y ^ 2 / 4) ≤
        ∑ H ∈ tables m n d e, Real.exp (y / 4 * ∑ i, ∑ l, B i l * w (d / n) H i l) := by
      calc _ = ∑ H ∈ (tables m n d e).filter (fun H => y < ∑ i, ∑ l, B i l * w (d / n) H i l), Real.exp (y ^ 2 / 4) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ H ∈ (tables m n d e).filter (fun H => y < ∑ i, ∑ l, B i l * w (d / n) H i l),
            Real.exp (y / 4 * ∑ i, ∑ l, B i l * w (d / n) H i l) := by
            apply sum_le_sum; intro H hH
            apply Real.exp_le_exp.2
            nlinarith [(mem_filter.1 hH).2]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    have h2 : Real.exp (2 * (y / 4) ^ 2 * ∑ i, ∑ l, B i l ^ 2) ≤ Real.exp (-y ^ 2 / 8) * Real.exp (y ^ 2 / 4) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith [sq_nonneg y]
    apply le_of_mul_le_mul_right _ E0
    refine h1.trans (mo.trans ?_)
    rw [mul_assoc (#(tables m n d e) : ℝ)]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have p := one B hB
  have q := one (fun i l => -B i l) (by simpa using hB)
  have sub : (tables m n d e).filter (fun H => y < |∑ i, ∑ l, B i l * w (d / n) H i l|) ⊆
      (tables m n d e).filter (fun H => y < ∑ i, ∑ l, B i l * w (d / n) H i l) ∪
      (tables m n d e).filter (fun H => y < ∑ i, ∑ l, -B i l * w (d / n) H i l) := by
    intro H hH
    obtain ⟨h1, h2⟩ := mem_filter.1 hH
    rw [mem_union, mem_filter, mem_filter]
    rcases lt_abs.1 h2 with c | c
    · exact Or.inl ⟨h1, c⟩
    · refine Or.inr ⟨h1, ?_⟩
      simpa only [neg_mul, sum_neg_distrib] using c
  have := (Nat.cast_le (α := ℝ)).2 ((card_le_card sub).trans (card_union_le _ _))
  push_cast at this
  linarith

/-- All U in the operator ball and V in the Frobenius ball at once. -/
lemma uniform (m n d e r : ℕ) {y : ℝ} (y0 : 0 ≤ y) :
    ∃ X : Finset (Fin m → Fin n → Bool), (#X : ℝ) ≤ #(tables m n d e) * (2 * 5 ^ (m * r + r * n) * Real.exp (-y ^ 2 / 8)) ∧
      ∀ H ∈ tables m n d e, H ∉ X → ∀ U : Matrix (Fin m) (Fin r) ℝ, ‖U‖ ≤ 1 → ∀ V : EuclideanSpace ℝ (Fin r × Fin n), ‖V‖ ≤ 1 →
        |pairing (w (d / n) H) U V| ≤ 4 * y := by
  obtain ⟨N₁, a1, a2, a3⟩ := net (Matrix (Fin m) (Fin r) ℝ)
  obtain ⟨N₂, b1, b2, b3⟩ := net (EuclideanSpace ℝ (Fin r × Fin n))
  rw [show finrank ℝ (Matrix (Fin m) (Fin r) ℝ) = m * r by
    have := Module.finrank_matrix ℝ ℝ (Fin m) (Fin r); simpa using this] at a1
  rw [show finrank ℝ (EuclideanSpace ℝ (Fin r × Fin n)) = r * n by simp] at b1
  refine ⟨(N₁ ×ˢ N₂).biUnion fun p => (tables m n d e).filter fun H => y < |pairing (w (d / n) H) p.1 p.2|, ?_, ?_⟩
  · have c1 : (#((N₁ ×ˢ N₂).biUnion fun p => (tables m n d e).filter fun H => y < |pairing (w (d / n) H) p.1 p.2|) : ℝ) ≤
        ∑ p ∈ N₁ ×ˢ N₂, #(tables m n d e) * (2 * Real.exp (-y ^ 2 / 8)) := by
      refine (Nat.cast_le.2 card_biUnion_le).trans ?_
      push_cast
      apply sum_le_sum; intro p hp
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact tail (fun i l => ∑ k, p.1 i k * p.2 (k, l)) (frob (a2 _ h1) (b2 _ h2)) y0
    refine c1.trans ?_
    rw [sum_const, card_product, nsmul_eq_mul]
    have : ((#N₁ * #N₂ : ℕ) : ℝ) ≤ 5 ^ (m * r + r * n) := by
      rw [pow_add]; exact_mod_cast Nat.mul_le_mul a1 b1
    calc _ ≤ (5 : ℝ) ^ (m * r + r * n) * (#(tables m n d e) * (2 * Real.exp (-y ^ 2 / 8))) := by gcongr
      _ = _ := by ring
  · intro H hH hX U hU V hV
    have base : ∀ U ∈ N₁, ∀ V ∈ N₂, |pairing (w (d / n) H) U V| ≤ y := by
      intro U hU V hV
      by_contra c
      exact hX (mem_biUnion.2 ⟨(U, V), mem_product.2 ⟨hU, hV⟩, mem_filter.2 ⟨hH, not_le.1 c⟩⟩)
    set W := w (d / n) H
    let f₂ : Matrix (Fin m) (Fin r) ℝ → EuclideanSpace ℝ (Fin r × Fin n) →ₗ[ℝ] ℝ := fun U =>
      { toFun := fun V => pairing W U V
        map_add' := fun V V' => by
          simp only [pairing, PiLp.add_apply, mul_add, sum_add_distrib, add_mul]
        map_smul' := fun c V => by
          simp only [pairing, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, sum_mul]
          exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring }
    let f₁ : EuclideanSpace ℝ (Fin r × Fin n) → Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] ℝ := fun V =>
      { toFun := fun U => pairing W U V
        map_add' := fun U U' => by
          simp only [pairing, Matrix.add_apply, add_mul, sum_add_distrib]
        map_smul' := fun c U => by
          simp only [pairing, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, sum_mul]
          exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring }
    have s1 : ∀ U ∈ N₁, |pairing W U V| ≤ 2 * y := fun U hU => extend b3 (f₂ U) (fun V hV => base U hU V hV) V hV
    have s2 := extend a3 (f₁ V) s1 U hU
    calc |pairing W U V| ≤ 2 * (2 * y) := s2
      _ = 4 * y := by ring

/-- The i-th largest squared singular value of W, i = 0, 1, ... -/
def sq (W : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  (Matrix.isHermitian_mul_conjTranspose_self W).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)

/-- The first singular vectors as U, and V from W. -/
lemma top {W : Matrix (Fin m) (Fin n) ℝ} (i : Fin m) {y : ℝ}
    (h : ∀ U : Matrix (Fin m) (Fin (i + 1)) ℝ, ‖U‖ ≤ 1 → ∀ V : EuclideanSpace ℝ (Fin (i + 1) × Fin n), ‖V‖ ≤ 1 → |pairing W U V| ≤ y) :
    ((i : ℝ) + 1) * sq W i ≤ y ^ 2 := by
  have y0 : 0 ≤ y := (abs_nonneg _).trans (h 0 (by simp) 0 (by simp))
  rcases le_or_gt (sq W i) 0 with neg | pos
  · have : ((i : ℝ) + 1) * sq W i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) neg
    nlinarith [sq_nonneg y]
  set A := W * W.conjTranspose with hA
  have hH : A.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self W
  let g : Fin (i + 1) → Fin m := fun k => Fintype.equivOfCardEq (Fintype.card_fin _)
    (Fin.cast (Fintype.card_fin m).symm ⟨k, lt_of_lt_of_le k.2 i.2⟩)
  have gi : Function.Injective g := by
    intro k k' e
    have := (Equiv.injective _ e)
    rw [Fin.ext_iff] at this ⊢
    simpa using this
  have ev : ∀ k, sq W i ≤ hH.eigenvalues (g k) := by
    intro k
    unfold Matrix.IsHermitian.eigenvalues
    rw [Equiv.symm_apply_apply]
    apply hH.eigenvalues₀_antitone
    rw [Fin.le_iff_val_le_val]
    simpa using Nat.lt_succ_iff.1 k.2
  let U : Matrix (Fin m) (Fin (i + 1)) ℝ := Matrix.of fun a k => hH.eigenvectorBasis (g k) a
  have orth : ∀ k k', ∑ a, U a k * U a k' = if k = k' then 1 else 0 := by
    intro k k'
    have := orthonormal_iff_ite.1 hH.eigenvectorBasis.orthonormal (g k) (g k')
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simp only [gi.eq_iff] at this
    rw [← this]
    simp only [dotProduct, U, Matrix.of_apply, star_trivial]
    exact sum_congr rfl fun a _ => mul_comm _ _
  have UU : U.conjTranspose * U = 1 := by
    ext k k'
    rw [Matrix.mul_apply, Matrix.one_apply, ← orth k k']
    rfl
  have nU : ‖U‖ ≤ 1 := by
    have := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [UU, norm_one] at this
    nlinarith [norm_nonneg U]
  -- the matrix U^T W
  let G : Fin (i + 1) × Fin n → ℝ := fun p => ∑ a, U a p.1 * W a p.2
  set N := ∑ p, G p ^ 2 with hN
  have row : ∀ k, ∑ l, G (k, l) ^ 2 = hH.eigenvalues (g k) := by
    intro k
    have ei := hH.mulVec_eigenvectorBasis (g k)
    have ei' : ∀ a, ∑ b, A a b * U b k = hH.eigenvalues (g k) * U a k := fun a => congr_fun ei a
    have ab : ∀ a b, A a b = ∑ l, W a l * W b l := by
      intro a b; rw [hA, Matrix.mul_apply]; rfl
    calc _ = ∑ a, U a k * ∑ b, A a b * U b k := by
          simp only [G, ab, pow_two, sum_mul, mul_sum]
          rw [sum_comm]
          apply sum_congr rfl; intro a _
          rw [sum_comm]
          apply sum_congr rfl; intro b _
          exact sum_congr rfl fun l _ => by ring
      _ = hH.eigenvalues (g k) * ∑ a, U a k * U a k := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [ei']; ring
      _ = _ := by rw [orth, ite_eq_left rfl, mul_one]
  have big : ((i : ℝ) + 1) * sq W i ≤ N := by
    rw [hN, Fintype.sum_prod_type]
    calc _ = ∑ k : Fin (i + 1), sq W i := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := sum_le_sum fun k _ => by rw [row]; exact ev k
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) big
  have s0 : 0 < Real.sqrt N := Real.sqrt_pos.2 N0
  have ss := Real.sq_sqrt N0.le
  let V : EuclideanSpace ℝ (Fin (i + 1) × Fin n) := WithLp.toLp 2 fun p => (Real.sqrt N)⁻¹ * G p
  have nV : ‖V‖ ≤ 1 := by
    have : ‖V‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ p, ((Real.sqrt N)⁻¹ * G p) ^ 2 = 1
      simp only [mul_pow, ← mul_sum]
      rw [← hN, inv_pow, ss, inv_mul_cancel₀ N0.ne']
    nlinarith [norm_nonneg V]
  have val : pairing W U V = Real.sqrt N := by
    have gen : ∀ c : ℝ, ∑ a, ∑ l, (∑ k, U a k * (c * G (k, l))) * W a l = c * N := by
      intro c
      have e1 : ∀ a l, (∑ k, U a k * (c * G (k, l))) * W a l = ∑ k, c * (G (k, l) * (U a k * W a l)) := by
        intro a l; rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
      have e2 : ∀ k l, G (k, l) ^ 2 = ∑ a, G (k, l) * (U a k * W a l) := by intro k l; rw [← mul_sum, pow_two]
      calc _ = ∑ a, ∑ l, ∑ k, c * (G (k, l) * (U a k * W a l)) := sum_congr rfl fun a _ => sum_congr rfl fun l _ => e1 a l
        _ = ∑ a, ∑ k, ∑ l, c * (G (k, l) * (U a k * W a l)) := sum_congr rfl fun a _ => sum_comm
        _ = ∑ k, ∑ a, ∑ l, c * (G (k, l) * (U a k * W a l)) := sum_comm
        _ = ∑ k, ∑ l, ∑ a, c * (G (k, l) * (U a k * W a l)) := sum_congr rfl fun k _ => sum_comm
        _ = _ := by
            rw [hN, Fintype.sum_prod_type, mul_sum]; apply sum_congr rfl; intro k _
            rw [mul_sum]; apply sum_congr rfl; intro l _
            rw [e2, mul_sum]
    have : pairing W U V = (Real.sqrt N)⁻¹ * N := gen _
    rw [this]; nth_rewrite 2 [← ss]; field_simp
  have := h U nU V nV
  rw [val, abs_of_pos s0] at this
  calc _ ≤ N := big
    _ = Real.sqrt N ^ 2 := ss.symm
    _ ≤ _ := pow_le_pow_left₀ s0.le this 2

theorem singular (hmn : m ≤ n) {u : ℝ} (u0 : 0 ≤ u) :
    (#((tables m n d e).filter fun H => ∃ i : Fin m, 768 * (n + u / (i + 1)) < sq (Matrix.of (w (d / n) H)) i) : ℝ) ≤
      #(tables m n d e) * (2 * Real.exp (-u)) := by
  let y : ℕ → ℝ := fun r => Real.sqrt (8 * (2 * (m * r + r * n) + u + r))
  have ys : ∀ r, y r ^ 2 = 8 * (2 * (m * r + r * n) + u + r) := fun r => Real.sq_sqrt (by positivity)
  choose X X1 X2 using fun r : ℕ => uniform m n d e r (y := y r) (Real.sqrt_nonneg _)
  have sub : (tables m n d e).filter (fun H => ∃ i : Fin m, 768 * (n + u / (i + 1)) < sq (Matrix.of (w (d / n) H)) i) ⊆
      (range m).biUnion fun i => X (i + 1) := by
    intro H hH
    obtain ⟨h1, i, hi⟩ := mem_filter.1 hH
    by_contra c
    have c' : H ∉ X (i + 1) := fun h => c (mem_biUnion.2 ⟨i, mem_range.2 i.2, h⟩)
    have := top (W := Matrix.of (w (d / n) H)) i (X2 (i + 1) H h1 c')
    rw [mul_pow, ys] at this
    have i0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := i.2; omega)
    have h3 := mul_lt_mul_of_pos_left hi i0
    have h4 : ((i : ℝ) + 1) * (768 * (n + u / (i + 1))) = 768 * (((i : ℝ) + 1) * n + u) := by field_simp
    rw [h4] at h3
    push_cast at this
    nlinarith [mul_le_mul_of_nonneg_left mn i0.le, mul_le_mul_of_nonneg_left n1 i0.le]
  have l5 : (5 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    have h := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have each : ∀ i, (#(X (i + 1)) : ℝ) ≤ #(tables m n d e) * (2 * Real.exp (-u)) * (1 / 2) ^ (i + 1) := by
    intro i
    refine (X1 (i + 1)).trans ?_
    rw [mul_assoc (#(tables m n d e) : ℝ) (2 * Real.exp (-u))]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [ys]
    have p5 : (5 : ℝ) ^ (m * (i + 1) + (i + 1) * n) ≤ Real.exp (2 * (m * (i + 1) + (i + 1) * n)) := by
      calc _ ≤ Real.exp 2 ^ (m * (i + 1) + (i + 1) * n) := pow_le_pow_left₀ (by norm_num) l5 _
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have half : Real.exp (-((i : ℝ) + 1)) ≤ (1 / 2) ^ (i + 1) := by
      have : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      calc _ = Real.exp (-1) ^ (i + 1) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le this _
    calc _ ≤ 2 * Real.exp (2 * (m * (i + 1) + (i + 1) * n)) * Real.exp (-(8 * (2 * (m * ((i + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) * n) + u + ((i + 1 : ℕ) : ℝ))) / 8) := by gcongr
      _ = 2 * Real.exp (-u) * Real.exp (-((i : ℝ) + 1)) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; push_cast; ring
      _ ≤ _ := by gcongr
  have T0 : (0 : ℝ) ≤ #(tables m n d e) * (2 * Real.exp (-u)) := by positivity
  calc _ ≤ (#((range m).biUnion fun i => X (i + 1)) : ℝ) := Nat.cast_le.2 (card_le_card sub)
    _ ≤ ∑ i ∈ range m, (#(X (i + 1)) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ i ∈ range m, #(tables m n d e) * (2 * Real.exp (-u)) * (1 / 2) ^ (i + 1) := sum_le_sum fun i _ => each i
    _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_of_le_one_right T0
        have : ∀ N : ℕ, ∑ i ∈ range N, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ N := by
          intro N; induction N with
          | zero => simp
          | succ N ih => rw [sum_range_succ, ih]; ring
        rw [this]; linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) m]

end DiagonalSingular
