module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SymmCountPivotProof.Greedy
public import Review.SymmCountPivotProof.Factor

@[expose] public section

/-! # Counting symmetric binary matrices by pivot and columns -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- Symmetric 0/1 matrices of order `n` and rank `t`, or at most `t`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

abbrev Cube (s : ℕ) := Fin s → Bool

def value {s : ℕ} (x : Cube s) : Fin s → ℚ := fun i => if x i then 1 else 0

/-- Two columns are compatible if the entry they determine is 0 or 1. -/
def Compatible {s : ℕ} (U : Board s) (x y : Cube s) : Prop :=
  value x ⬝ᵥ (rational U)⁻¹.mulVec (value y) = 0 ∨
    value x ⬝ᵥ (rational U)⁻¹.mulVec (value y) = 1

/-- Symmetric 0/1 matrices invertible over the rationals, free diagonal. -/
def pivots (s : ℕ) : Finset (Board s) :=
  univ.filter fun U => Good U false ∧ IsUnit (rational U)

/-- The number `T(U,R)` of ordered lists compatible in every pair. -/
def lists {s : ℕ} (U : Board s) (R : ℕ) : ℕ :=
  Fintype.card {z : Fin R → Cube s // ∀ i j, i < j → Compatible U (z i) (z j)}

/-- The points of `X` compatible with more than `2^(-L) |X|` points of `X`. -/
def heavy {s : ℕ} (U : Board s) (L : ℕ) (X : Finset (Cube s)) : Finset (Cube s) :=
  X.filter fun y => (2:ℝ)⁻¹ ^ L * X.card < ((X.filter fun x => Compatible U x y).card : ℝ)

/-- The largest size of a heavy set. -/
def heavyMax {s : ℕ} (U : Board s) (L : ℕ) : ℕ :=
  (univ : Finset (Finset (Cube s))).sup fun X => (heavy U L X).card


variable {n s : ℕ}

theorem value_mem (x : Cube s) (i : Fin s) : value x i = 0 ∨ value x i = 1 := by
  unfold value; split <;> simp

theorem rational_inj {X Y : Board n} (h : rational X = rational Y) : X = Y := by
  funext i j
  have := congrFun (congrFun h i) j
  simp only [rational, Matrix.of_apply] at this
  cases hx : X i j <;> cases hy : Y i j <;> simp_all

/-- The pivot index set, listed in increasing order, and the matrix data at it. -/
theorem exists_pivot (X : Board n) (hX : ∀ i j, X i j = X j i) (hr : (rational X).rank = s) :
    ∃ I : Finset (Fin n), ∃ c : I.card = s,
      IsUnit ((rational X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c)) ∧
      rational X = (rational X).submatrix id (I.orderEmbOfFin c) *
        ((rational X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c))⁻¹ *
          (rational X).submatrix (I.orderEmbOfFin c) id := by
  have ht : (rational X).transpose = rational X := by
    ext i j; simp [rational, hX i j]
  obtain ⟨I, hc, hu, hf⟩ := principal (rational X) ht
  have c : I.card = s := hc.trans hr
  refine ⟨I, c, ?_⟩
  let e : Fin s ≃ I := (I.orderIsoOfFin c).toEquiv
  have he : (I.orderEmbOfFin c : Fin s → Fin n) = (fun i : I => i.1) ∘ e := by
    funext k; simp [e]
  set A := (rational X).submatrix (fun i : I => i.1) (fun i : I => i.1) with hA
  have h1 : (rational X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c) = A.submatrix e e := by
    rw [he, hA, Matrix.submatrix_submatrix]
  rw [h1]
  refine ⟨(Matrix.isUnit_submatrix_equiv e e).2 hu, ?_⟩
  rw [Matrix.inv_submatrix_equiv, he]
  conv_lhs => rw [hf]
  have h2 : (rational X).submatrix id ((fun i : I => i.1) ∘ e) =
      ((rational X).submatrix id (fun i : I => i.1)).submatrix id e := rfl
  have h3 : (rational X).submatrix ((fun i : I => i.1) ∘ e) id =
      ((rational X).submatrix (fun i : I => i.1) id).submatrix e id := rfl
  rw [h2, h3, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- The entry fixed by two columns at the pivot indices. -/
theorem entry_eq (X : Board n) (hX : ∀ i j, X i j = X j i) (f : Fin s → Fin n)
    (h : rational X = (rational X).submatrix id f * ((rational X).submatrix f f)⁻¹ *
          (rational X).submatrix f id) (i j : Fin n) :
    rational X i j = value (fun k => X (f k) i) ⬝ᵥ
      (rational (fun a b => X (f a) (f b)))⁻¹.mulVec (value fun k => X (f k) j) := by
  conv_lhs => rw [h]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  have : (rational X).submatrix id f i k = value (fun k => X (f k) i) k := by
    simp [rational, value, hX i]
  rw [this]
  rfl

theorem determined (X Y : Board n) (sX : ∀ i j, X i j = X j i) (sY : ∀ i j, Y i j = Y j i)
    (I J : Finset (Fin n)) (h : I = J) (cI : I.card = s) (cJ : J.card = s)
    (dI : Iᶜ.card = n - s) (dJ : Jᶜ.card = n - s)
    (fX : rational X = (rational X).submatrix id (I.orderEmbOfFin cI) *
        ((rational X).submatrix (I.orderEmbOfFin cI) (I.orderEmbOfFin cI))⁻¹ *
          (rational X).submatrix (I.orderEmbOfFin cI) id)
    (fY : rational Y = (rational Y).submatrix id (J.orderEmbOfFin cJ) *
        ((rational Y).submatrix (J.orderEmbOfFin cJ) (J.orderEmbOfFin cJ))⁻¹ *
          (rational Y).submatrix (J.orderEmbOfFin cJ) id)
    (h2 : (fun a b => X (I.orderEmbOfFin cI a) (I.orderEmbOfFin cI b)) =
      fun a b => Y (J.orderEmbOfFin cJ a) (J.orderEmbOfFin cJ b))
    (h3 : (fun j k => X (I.orderEmbOfFin cI k) (Iᶜ.orderEmbOfFin dI j)) =
      fun j k => Y (J.orderEmbOfFin cJ k) (Jᶜ.orderEmbOfFin dJ j)) : X = Y := by
  subst h
  have col : ∀ k i, X (I.orderEmbOfFin cI k) i = Y (I.orderEmbOfFin cI k) i := by
    intro k i
    by_cases hi : i ∈ I
    · have : i ∈ Set.range (I.orderEmbOfFin cI) := by
        rw [range_orderEmbOfFin]; exact hi
      obtain ⟨l, rfl⟩ := this
      exact congrFun (congrFun h2 k) l
    · have : i ∈ Set.range (Iᶜ.orderEmbOfFin dI) := by
        rw [range_orderEmbOfFin]; simpa using hi
      obtain ⟨l, rfl⟩ := this
      exact congrFun (congrFun h3 l) k
  apply rational_inj
  ext i j
  rw [entry_eq X sX _ fX, entry_eq Y sY _ fY]
  simp only [col]

theorem pivot_sum (n s : ℕ) (hollow : Bool) :
    (family n s hollow true).card ≤ n.choose s * ∑ U ∈ pivots s, lists U (n-s) := by
  have hc : n.choose s * ∑ U ∈ pivots s, lists U (n-s) =
      ((powersetCard s (univ : Finset (Fin n))) ×ˢ
        (pivots s).sigma fun U => (univ : Finset (Fin (n-s) → Cube s)).filter fun z =>
          ∀ i j, i < j → Compatible U (z i) (z j)).card := by
    rw [card_product, card_powersetCard, card_univ, Fintype.card_fin, card_sigma]
    congr 1
    refine sum_congr rfl fun U _ => ?_
    rw [lists, Fintype.card_subtype]
  rw [hc]
  have key : ∀ X : Board n, X ∈ family n s hollow true →
      ∃ I : Finset (Fin n), ∃ c : I.card = s,
      IsUnit ((rational X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c)) ∧
      rational X = (rational X).submatrix id (I.orderEmbOfFin c) *
        ((rational X).submatrix (I.orderEmbOfFin c) (I.orderEmbOfFin c))⁻¹ *
          (rational X).submatrix (I.orderEmbOfFin c) id := by
    intro X hX
    simp only [family, mem_filter, mem_univ, true_and, ite_true] at hX
    exact exists_pivot X hX.1.1 hX.2
  choose I c hu hf using key
  have cc : ∀ X hX, (I X hX)ᶜ.card = n - s := fun X hX => by
    rw [card_compl, c X hX, Fintype.card_fin]
  rw [← card_attach]
  refine card_le_card_of_injOn (fun X =>
    ((I X.1 X.2 : Finset (Fin n)),
      (⟨fun a b => X.1 ((I X.1 X.2).orderEmbOfFin (c X.1 X.2) a)
          ((I X.1 X.2).orderEmbOfFin (c X.1 X.2) b),
        fun j k => X.1 ((I X.1 X.2).orderEmbOfFin (c X.1 X.2) k)
          ((I X.1 X.2)ᶜ.orderEmbOfFin (cc X.1 X.2) j)⟩ :
        (_ : Board s) × (Fin (n-s) → Cube s)))) ?_ ?_
  · rintro ⟨X, hX⟩ -
    have hs : ∀ i j, X i j = X j i := (mem_filter.1 hX).2.1.1
    simp only [coe_product, coe_sigma, Set.mem_prod, mem_coe, mem_powersetCard, subset_univ,
      true_and, Set.mem_sigma_iff, mem_filter, mem_univ, pivots]
    refine ⟨c X hX, ⟨⟨fun i j => hs _ _, by simp⟩, hu X hX⟩, fun i j _ => ?_⟩
    have := entry_eq X hs _ (hf X hX) ((I X hX)ᶜ.orderEmbOfFin (cc X hX) i)
      ((I X hX)ᶜ.orderEmbOfFin (cc X hX) j)
    unfold Compatible
    rw [← this]
    simp only [rational, Matrix.of_apply]
    split <;> simp
  · rintro ⟨X, hX⟩ - ⟨Y, hY⟩ - h
    have sX : ∀ i j, X i j = X j i := (mem_filter.1 hX).2.1.1
    have sY : ∀ i j, Y i j = Y j i := (mem_filter.1 hY).2.1.1
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Subtype.ext (determined X Y sX sY _ _ h1 (c X hX) (c Y hY) (cc X hX) (cc Y hY)
      (hf X hX) (hf Y hY) h2 h3)

theorem compatible_symm {U : Board s} (hU : ∀ i j, U i j = U j i) (x y : Cube s) :
    Compatible U x y ↔ Compatible U y x := by
  have ht : (rational U).transpose = rational U := by
    ext i j; simp [rational, hU i j]
  have : value x ⬝ᵥ (rational U)⁻¹.mulVec (value y) = value y ⬝ᵥ (rational U)⁻¹.mulVec (value x) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      Matrix.transpose_nonsing_inv, ht]
  unfold Compatible
  rw [this]

theorem one_le_heavyMax (U : Board s) (L : ℕ) (hL : 1 ≤ L) : 1 ≤ heavyMax U L := by
  have h0 : value (fun _ : Fin s => false) = 0 := by ext i; simp [value]
  have hc : Compatible U (fun _ => false) (fun _ => false) := by
    left; rw [h0]; simp
  have : heavy U L {fun _ => false} = {fun _ => false} := by
    ext y
    simp only [heavy, mem_filter, mem_singleton, card_singleton, Nat.cast_one, mul_one,
      and_iff_left_iff_imp]
    rintro rfl
    rw [filter_true_of_mem (by simpa using hc)]
    simpa using pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) (by omega)
  calc 1 = (heavy U L {fun _ => false}).card := by rw [this]; simp
    _ ≤ _ := le_sup (f := fun X => (heavy U L X).card) (mem_univ _)

theorem greedy (U : Board s) (hU : U ∈ pivots s) (L : ℕ) (hL : 1 ≤ L) (R : ℕ) :
    (lists U R : ℝ) ≤
      (2:ℝ) ^ ((R:ℝ) + s * ((s:ℝ) / L + 1)) * (heavyMax U L : ℝ) ^ R := by
  have hs : ∀ i j, U i j = U j i := (mem_filter.1 hU).2.1.1
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hc : Fintype.card (Cube s) = 2 ^ s := by simp
  have h := chains_card_le (Compatible U) ((2:ℝ)⁻¹ ^ L) (by positivity) (2^s) (heavyMax U L)
    Nat.one_le_two_pow (one_le_heavyMax U L hL) R (fun _ => univ)
    (fun _ => by rw [card_univ, hc]) (fun _ X => by
      refine le_trans (le_of_eq ?_) (le_sup (f := fun X => (heavy U L X).card) (mem_univ X))
      congr 1
      ext y
      have hy : X.filter (Compatible U y) = X.filter fun x => Compatible U x y :=
        filter_congr fun x _ => compatible_symm hs y x
      simp only [heavy, mem_filter, mem_inter, mem_univ, and_true, hy]) univ (s / L + 1) (by
      rw [card_univ, hc, ← pow_mul, inv_pow]
      push_cast
      rw [mul_inv_lt_iff₀ (by positivity), one_mul]
      refine pow_lt_pow_right₀ (by norm_num) ?_
      have := Nat.lt_div_mul_add (a := s) (b := L) (by omega)
      rw [Nat.mul_add, Nat.mul_comm L (s/L)]; omega)
  have e : lists U R = (chains (Compatible U) R (fun _ => univ) univ).card := by
    rw [lists, Fintype.card_subtype]
    congr 1
    ext z; simp [chains]
  rw [e]
  calc ((chains (Compatible U) R (fun _ => univ) univ).card : ℝ)
      ≤ 2 ^ R * (heavyMax U L : ℝ) ^ R * (2 ^ s) ^ (s / L + 1) := by exact_mod_cast h
    _ = (2:ℝ) ^ ((R:ℝ) + s * (((s / L : ℕ):ℝ) + 1)) * (heavyMax U L : ℝ) ^ R := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, ← pow_mul,
        ← Real.rpow_natCast 2 (s * (s / L + 1))]
      push_cast; ring
    _ ≤ _ := by
      gcongr
      · norm_num
      · exact Nat.cast_div_le

end FiniteMath.SymmCount
