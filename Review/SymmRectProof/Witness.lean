module

public import Review.SymmCountPivotProof.Count
public import Review.SymmRectProof.Sets
public import Review.SymmRectProof.Border
public import Review.SymmRectProof.Naming
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # From a heavy set to two names -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmDeduct
open FiniteMath.SymmCount FiniteMath.SymmRect Finset Module Filter Matrix
open scoped Classical

/-- The list and the families satisfy the adaptive variant of Proposition D.3. -/
def IsCatalogue (τ Q₀ : ℝ) (P : Finset ℕ)
    (𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q))) (t₁ : ℕ) : Prop :=
  (∀ q ∈ P, q.Prime ∧ Q₀ < q) ∧ ∀ t : ℕ, t₁ ≤ t →
    (∀ q ∈ P, ((𝒮 q t).card : ℝ) ≤ (2:ℝ)^(τ*t^2)) ∧
    ∀ X Y : Finset (Fin t → ℤ), X.Nonempty → Y.Nonempty →
      (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) → (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
      ∃ q ∈ P, ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ S ∈ 𝒮 q t, ∃ S' ∈ 𝒮 q t, X'.Nonempty ∧ Y'.Nonempty ∧
        (2:ℝ)^(-(τ*t)) * X.card ≤ X'.card ∧ (2:ℝ)^(-(τ*t)) * Y.card ≤ Y'.card ∧
        dir q X' ≤ S ∧ dir q Y' ≤ S' ∧
        (finrank (ZMod q) S : ℝ) - finrank (ZMod q) (dir q X') ≤ τ*t/2 ∧
        (finrank (ZMod q) S' : ℝ) - finrank (ZMod q) (dir q Y') ≤ τ*t/2

variable {s : ℕ}

/-- The integer matrix of a table. -/
def ints (U : Board s) : Matrix (Fin s) (Fin s) ℤ := Matrix.of fun i j => if U i j then 1 else 0

/-- The integer vector of a word. -/
def vec (x : Cube s) : Fin s → ℤ := fun i => if x i then 1 else 0

theorem vec_inj : Function.Injective (vec (s := s)) := by
  intro x y h
  ext i
  have := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp_all [vec]

theorem vec_cube (x : Cube s) (i : Fin s) : vec x i = 0 ∨ vec x i = 1 := by
  unfold vec; split <;> simp

theorem ints_map (U : Board s) : (ints U).map (Int.cast : ℤ → ℚ) = rational U := by
  ext i j; simp only [ints, rational, Matrix.map_apply, Matrix.of_apply]; split <;> simp

theorem form_vec (U : Board s) (x y : Cube s) :
    form (ints U) (vec x) (vec y) = value x ⬝ᵥ (rational U)⁻¹.mulVec (value y) := by
  have h : ∀ x : Cube s, (fun i => ((vec x i : ℤ) : ℚ)) = value x := by
    intro x; ext i; simp only [vec, value]; split <;> simp
  unfold form sol
  rw [ints_map, h, h]

theorem ints_det (U : Board s) (hU : U ∈ pivots s) : (ints U).det ≠ 0 := by
  intro h
  have h1 := (Matrix.isUnit_iff_isUnit_det _).1 (mem_filter.1 hU).2.2
  rw [← ints_map, det_map, h] at h1
  simp at h1

theorem ints_det_bits (U : Board s) (hU : U ∈ pivots s) :
    Real.logb 2 |((ints U).det:ℝ)| ≤ 1*s*Real.logb 2 (s+2) := by
  have h := Matrix.det_le (A := ints U) (abv := AbsoluteValue.abs) (x := (1:ℤ)) (by
    intro i j; simp only [ints, Matrix.of_apply]; split <;> simp)
  have h0 := ints_det U hU
  have h2 : |(ints U).det| ≤ (s:ℤ)^s := by
    refine le_trans h ?_
    rw [one_pow, nsmul_one, Fintype.card_fin]
    exact_mod_cast Nat.factorial_le_pow s
  have h3 : |((ints U).det:ℝ)| ≤ ((s:ℝ)+2)^s := by
    have : |((ints U).det:ℝ)| ≤ (s:ℝ)^s := by exact_mod_cast h2
    exact this.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h4 : (0:ℝ) < |((ints U).det:ℝ)| := by
    rw [abs_pos]; exact_mod_cast h0
  rw [one_mul, ← Real.logb_pow]
  exact Real.logb_le_logb_of_le (by norm_num) h4 h3

/-- Borders whose columns lie in the span of other borders. -/
theorem border_subst {F : Type} [Field F] {a b c b' c' : Type} [Fintype a] [Fintype b] [Fintype c]
    [Fintype b'] [Fintype c'] [DecidableEq a] [DecidableEq b] [DecidableEq c] (U : Matrix a a F)
    (A : Matrix a b F) (A' : Matrix a c F) (G : Matrix b b' F) (G' : Matrix c c' F) :
    (fromBlocks U (A' * G') (A * G)ᵀ 0).rank ≤ (fromBlocks U A' Aᵀ 0).rank := by
  have e : fromBlocks U (A' * G') (A * G)ᵀ (0 : Matrix b' c' F) =
      fromBlocks 1 0 0 Gᵀ * (fromBlocks U A' Aᵀ 0 * fromBlocks 1 0 0 G') := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add,
      transpose_mul]
  rw [e]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

theorem span_coeffs {F : Type} [Field F] {a b c : Type} [Fintype b] (A : Matrix a b F)
    (L : Matrix a c F) (h : ∀ j, (fun i => L i j) ∈ Submodule.span F (Set.range fun j i => A i j)) :
    ∃ G : Matrix b c F, L = A * G := by
  choose g hg using fun j => (Submodule.mem_span_range_iff_exists_fun F).1 (h j)
  refine ⟨fun q j => g j q, ?_⟩
  ext i j
  have := congrFun (hg j) i
  rw [Finset.sum_apply] at this
  rw [← this]
  change _ = ∑ q, A i q * g j q
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- A subspace and a larger one: generators of both with the right numbers. -/
theorem extend_cols {F : Type} [Field F] (D S : Submodule F (Fin s → F)) (h : D ≤ S) :
    ∃ (A : Matrix (Fin s) (Fin (finrank F D)) F) (V : Matrix (Fin s) (Fin (finrank F S - finrank F D)) F),
      (∀ j, (fun i => A i j) ∈ D) ∧
      S ≤ Submodule.span F (Set.range fun j i => (fromCols A V) i j) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl D
  let E : Submodule F (Fin s → F) := C ⊓ S
  have sup : D ⊔ E = S := by
    have := sup_inf_assoc_of_le C h
    rw [← this, hC.sup_eq_top, top_inf_eq]
  have inf : D ⊓ E = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]; exact inf_le_inf_left _ inf_le_left
  have dims := Submodule.finrank_sup_add_finrank_inf_eq D E
  rw [sup, inf, finrank_bot, add_zero] at dims
  let b := finBasis F D
  let b' := finBasisOfFinrankEq F E (show finrank F E = finrank F S - finrank F D by omega)
  refine ⟨Matrix.of fun i j => (b j).1 i, Matrix.of fun i j => (b' j).1 i, fun j => (b j).2, ?_⟩
  have sp : ∀ (W : Submodule F (Fin s → F)) (n : ℕ) (b : Basis (Fin n) F W),
      W = Submodule.span F (Set.range fun j => (b j).1) := by
    intro W n b
    have := congrArg (Submodule.map W.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    exact this.symm
  refine sup.symm.le.trans (sup_le ?_ ?_)
  · refine (sp D _ b).le.trans (Submodule.span_mono ?_)
    rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩
  · refine (sp E _ b').le.trans (Submodule.span_mono ?_)
    rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩

/-- The bordered rank for two names. -/
theorem names_rank {q : ℕ} [Fact q.Prime] (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0) (c : ℤ)
    (X Y : Finset (Fin s → ℤ)) (h : ∀ x ∈ X, ∀ y ∈ Y, Divisible q (form U x y - c))
    (S S' : Submodule (ZMod q) (Fin s → ZMod q)) (hS : dir q X ≤ S) (hS' : dir q Y ≤ S')
    {m k : ℕ} (L : Matrix (Fin s) (Fin m) (ZMod q)) (L' : Matrix (Fin s) (Fin k) (ZMod q))
    (hL : ∀ j, (fun i => L i j) ∈ S) (hL' : ∀ j, (fun i => L' i j) ∈ S') :
    (fromBlocks (U.map (Int.cast : ℤ → ZMod q)) L' Lᵀ 0).rank ≤
      s + (finrank (ZMod q) S - finrank (ZMod q) (dir q X)) +
        (finrank (ZMod q) S' - finrank (ZMod q) (dir q Y)) := by
  obtain ⟨A, V, h1, h2⟩ := extend_cols _ _ hS
  obtain ⟨A', V', h1', h2'⟩ := extend_cols _ _ hS'
  obtain ⟨G, rfl⟩ := span_coeffs (fromCols A V) L fun j => h2 (hL j)
  obtain ⟨G', rfl⟩ := span_coeffs (fromCols A' V') L' fun j => h2' (hL' j)
  refine (border_subst _ _ _ _ _).trans ?_
  have := border_extend (U.map (Int.cast : ℤ → ZMod q)) A A' V V' s
    (border_rank U hU c X Y h _ _
      (fun j => by
        rcases j with j | j
        · exact h1 j
        · exact Submodule.zero_mem _)
      (fun j => by
        rcases j with j | j
        · exact h1' j
        · exact Submodule.zero_mem _))
  rwa [Fintype.card_fin, Fintype.card_fin] at this

/-- One of the two values is taken on at least half of the heavy pairs. -/
theorem heavy_pairs (U : Board s) (L : ℕ) : ∃ (X Y : Finset (Cube s)) (c : ℤ), X.Nonempty ∧
    (Y.card = heavyMax U L) ∧ Y ⊆ X ∧ (1 ≤ L → Y.Nonempty) ∧
    (2:ℝ)^(-((L:ℝ)+1)) * (X.card * Y.card) ≤
      ((X ×ˢ Y).filter fun q => form (ints U) (vec q.1) (vec q.2) = c).card := by
  obtain ⟨X, -, hX⟩ := exists_mem_eq_sup (univ : Finset (Finset (Cube s))) univ_nonempty
    (fun X => (heavy U L X).card)
  by_cases hY : (heavy U L X).Nonempty
  · set Y := heavy U L X with hYd
    have hsub : Y ⊆ X := filter_subset _ _
    let N : ℤ → ℕ := fun c => ((X ×ˢ Y).filter fun q => form (ints U) (vec q.1) (vec q.2) = c).card
    have key : (2:ℝ)⁻¹^L * (X.card * Y.card) ≤ N 0 + N 1 := by
      have h1 : ∑ y ∈ Y, (2:ℝ)⁻¹^L * X.card ≤ ∑ y ∈ Y, ((X.filter fun x => Compatible U x y).card : ℝ) :=
        sum_le_sum fun y hy => (mem_filter.1 hy).2.le
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : ∑ y ∈ Y, (X.filter fun x => Compatible U x y).card ≤ N 0 + N 1 := by
        have e : ∑ y ∈ Y, (X.filter fun x => Compatible U x y).card =
            ((X ×ˢ Y).filter fun q => Compatible U q.1 q.2).card := by
          rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y)
            (fun q hq => (mem_product.1 (mem_filter.1 hq).1).2)]
          refine sum_congr rfl fun y hy => ?_
          refine card_bij (fun x _ => (x, y)) ?_ ?_ ?_
          · intro x hx
            obtain ⟨a1, a2⟩ := mem_filter.1 hx
            exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨a1, hy⟩, a2⟩, rfl⟩
          · intro a _ b _ h; exact (Prod.mk.inj h).1
          · rintro ⟨x, z⟩ hq
            obtain ⟨a1, a2⟩ := mem_filter.1 hq
            obtain ⟨a3, a4⟩ := mem_filter.1 a1
            obtain rfl : z = y := a2
            exact ⟨x, mem_filter.2 ⟨(mem_product.1 a3).1, a4⟩, rfl⟩
        rw [e]
        refine le_trans (card_le_card fun q hq => ?_) (card_union_le _ _)
        obtain ⟨a1, a2⟩ := mem_filter.1 hq
        rcases a2 with a2 | a2
        · exact mem_union_left _ (mem_filter.2 ⟨a1, by rw [form_vec, a2]; simp⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨a1, by rw [form_vec, a2]; simp⟩)
      have h3 : ∑ y ∈ Y, ((X.filter fun x => Compatible U x y).card : ℝ) ≤ N 0 + N 1 := by
        exact_mod_cast h2
      calc (2:ℝ)⁻¹^L * (X.card * Y.card) = Y.card * ((2:ℝ)⁻¹^L * X.card) := by ring
        _ ≤ _ := h1.trans h3
    have ed : (2:ℝ)^(-((L:ℝ)+1)) = (2:ℝ)⁻¹^L/2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one,
        inv_pow, mul_inv]; ring
    have hXn : X.Nonempty := hY.mono hsub
    rcases le_total (N 0) (N 1) with hle | hle
    · refine ⟨X, Y, 1, hXn, hX.symm, hsub, fun _ => hY, ?_⟩
      have : (N 0:ℝ) ≤ N 1 := by exact_mod_cast hle
      rw [ed]; change _ ≤ (N 1:ℝ); linarith
    · refine ⟨X, Y, 0, hXn, hX.symm, hsub, fun _ => hY, ?_⟩
      have : (N 1:ℝ) ≤ N 0 := by exact_mod_cast hle
      rw [ed]; change _ ≤ (N 0:ℝ); linarith
  · have h0 : heavyMax U L = 0 := hX.trans (card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hY))
    refine ⟨univ, ∅, 0, univ_nonempty, h0.symm, empty_subset _, fun hL => ?_, by simp⟩
    exact absurd (one_le_heavyMax U L hL) (by omega)

/-- Adaptive variant of Lemma E.1 for borders with columns in the two names. -/
theorem witness (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ Q₀ : ℝ) (τ0 : 0 < τ) (L : ℕ)
    (hL : 1 ≤ L) (hQ : 4/(2:ℝ)^(-((L:ℝ)+1)) < Q₀) (P : Finset ℕ)
    (𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q))) (t₁ : ℕ)
    (hcat : IsCatalogue τ Q₀ P 𝒮 t₁) :
    ∃ s₀ : ℕ, t₁ ≤ s₀ ∧ ∀ s : ℕ, s₀ ≤ s → ∀ U ∈ pivots s,
      Real.logb 2 (heavyMax U L) ≤ s/2 + τ*s ∧
      ∃ q ∈ P, ∃ S ∈ 𝒮 q s, ∃ S' ∈ 𝒮 q s,
        Real.logb 2 (heavyMax U L) - 2*τ*s ≤ finrank (ZMod q) S ∧
        Real.logb 2 (heavyMax U L) - 2*τ*s ≤ finrank (ZMod q) S' ∧
        ∀ (m k : ℕ) (Λ : Matrix (Fin s) (Fin m) (ZMod q)) (Λ' : Matrix (Fin s) (Fin k) (ZMod q)),
          (∀ j, (fun i => Λ i j) ∈ S) → (∀ j, (fun i => Λ' i j) ∈ S') →
          (fromBlocks ((ints U).map (Int.cast : ℤ → ZMod q)) Λ' Λᵀ 0).rank ≤ s + ⌊τ*s⌋₊ := by
  have hP : P.Nonempty := by
    obtain ⟨q, hq, -⟩ := (hcat.2 t₁ le_rfl).2 {0} {0} (singleton_nonempty _) (singleton_nonempty _)
      (by simp) (by simp)
    exact ⟨q, hq⟩
  set δ := (2:ℝ)^(-((L:ℝ)+1)) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have : (0:ℝ) ≤ L := Nat.cast_nonneg _
    linarith)
  obtain ⟨W, hW, H⟩ := common δ 1 δ0 δ1 one_pos P hP fun p hp =>
    ⟨(hcat.1 p hp).1, hQ.trans (hcat.1 p hp).2, hFR p (hcat.1 p hp).1⟩
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hW.eventually_le_const τ0)
  refine ⟨max t₁ (max s₁ 1), le_max_left _ _, fun s hs U hU => ?_⟩
  have g1 := (le_max_left _ _).trans hs
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have g3 := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have s0 : (0:ℝ) < s := by exact_mod_cast g3
  have hWs : W s ≤ τ*s := by have := hs₁ s g2; rwa [div_le_iff₀ s0] at this
  obtain ⟨X, Y, c, nX, cY, hYX, nY, hd⟩ := heavy_pairs U L
  have nY := nY hL
  let X₁ := X.map ⟨vec, vec_inj⟩
  let Y₁ := Y.map ⟨vec, vec_inj⟩
  have cX₁ : X₁.card = X.card := card_map _
  have cY₁ : Y₁.card = Y.card := card_map _
  have cube : ∀ Z : Finset (Cube s), ∀ x ∈ Z.map ⟨vec, vec_inj⟩, ∀ i, x i = 0 ∨ x i = 1 := by
    intro Z x hx
    obtain ⟨x, -, rfl⟩ := mem_map.1 hx; exact vec_cube x
  obtain ⟨X', x1, Y', y1, x2, y2, x3, y3, -, hcong⟩ := H s (ints U) (ints_det U hU)
    (ints_det_bits U hU) c X₁ Y₁ nX.map nY.map (by
      rw [cX₁, cY₁]
      refine hd.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun q => (vec q.1, vec q.2)) ?_ ?_))
      · intro q hq
        obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 hq)
        obtain ⟨a3, a4⟩ := mem_product.1 a1
        exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_map_of_mem _ a3, mem_map_of_mem _ a4⟩, a2⟩)
      · intro a _ b _ h
        exact Prod.ext (vec_inj (Prod.mk.inj h).1) (vec_inj (Prod.mk.inj h).2))
  set h := Real.logb 2 (heavyMax U L) with hh
  have shrink : ∀ Z Z' : Finset (Fin s → ℤ), Z.Nonempty → (2:ℝ)^(-(W s)) * Z.card ≤ Z'.card →
      (2:ℝ)^(-(τ*s)) * Z.card ≤ Z'.card := by
    intro Z Z' _ hz
    refine le_trans ?_ hz
    have : (2:ℝ)^(-(τ*s)) ≤ (2:ℝ)^(-(W s)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    gcongr
  have bY : h - τ*s ≤ Real.logb 2 Y'.card := by
    have := SymmAdapt.bits_sub (τ := τ) nY.map (shrink _ _ nY.map y3)
    rwa [card_map, cY] at this
  have bX : h - τ*s ≤ Real.logb 2 X'.card := by
    have h1 := SymmAdapt.bits_sub (τ := τ) nX.map (shrink _ _ nX.map x3)
    rw [card_map] at h1
    have h2 : h ≤ Real.logb 2 X.card := by
      rw [hh, ← cY]
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast nY.card_pos)
        (by exact_mod_cast card_le_card hYX)
    linarith
  have c1 : ∀ x ∈ X', ∀ i, x i = 0 ∨ x i = 1 := fun x hx => cube X x (x1 hx)
  have c2 : ∀ x ∈ Y', ∀ i, x i = 0 ∨ x i = 1 := fun x hx => cube Y x (y1 hx)
  constructor
  · obtain ⟨p, hp⟩ := hP
    have : Fact p.Prime := ⟨(hcat.1 p hp).1⟩
    have k1 := SymmAdapt.cube_bits (q := p) X' x2 c1
    have k2 := SymmAdapt.cube_bits (q := p) Y' y2 c2
    have k3 : (finrank (ZMod p) (dir p X') : ℝ) + finrank (ZMod p) (dir p Y') ≤ s := by
      exact_mod_cast dir_sum (ints U) (ints_det U hU) c X' Y' (hcong p hp)
    change _ ≤ (finrank (ZMod p) (dir p X') : ℝ) at k1
    change _ ≤ (finrank (ZMod p) (dir p Y') : ℝ) at k2
    linarith
  · obtain ⟨q, hq, X₂, u1, Y₂, v1, S, hS, S', hS', u2, v2, u3, v3, u4, v4, u5, v5⟩ :=
      (hcat.2 s g1).2 X' Y' x2 y2 c1 c2
    have : Fact q.Prime := ⟨(hcat.1 q hq).1⟩
    have k1 := SymmAdapt.cube_bits (q := q) X₂ u2 (fun x hx => c1 x (u1 hx))
    have k2 := SymmAdapt.cube_bits (q := q) Y₂ v2 (fun x hx => c2 x (v1 hx))
    change _ ≤ (finrank (ZMod q) (dir q X₂) : ℝ) at k1
    change _ ≤ (finrank (ZMod q) (dir q Y₂) : ℝ) at k2
    have k3 := SymmAdapt.bits_sub x2 u3
    have k4 := SymmAdapt.bits_sub y2 v3
    have k5 := Submodule.finrank_mono u4
    have k6 := Submodule.finrank_mono v4
    have k5' : (finrank (ZMod q) (dir q X₂) : ℝ) ≤ finrank (ZMod q) S := by exact_mod_cast k5
    have k6' : (finrank (ZMod q) (dir q Y₂) : ℝ) ≤ finrank (ZMod q) S' := by exact_mod_cast k6
    refine ⟨q, hq, S, hS, S', hS', by linarith, by linarith, fun m k Λ Λ' hΛ hΛ' => ?_⟩
    refine (names_rank (ints U) (ints_det U hU) c X₂ Y₂
      (fun x hx y hy => hcong q hq x (u1 hx) y (v1 hy)) S S' u4 v4 Λ Λ' hΛ hΛ').trans ?_
    rw [add_assoc]
    refine Nat.add_le_add_left (Nat.le_floor ?_) _
    rw [Nat.cast_add, Nat.cast_sub k5, Nat.cast_sub k6]
    linarith

end FiniteMath.SymmDeduct
