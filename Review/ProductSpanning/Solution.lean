module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.SpanningFormula
public import Review.BinaryProductProof.SpanningInformation

@[expose] public section

/-! # Basic matrices counted through spanning sets of sign vectors

The last part is separate. It says how much of a table the square counts determine.

`r` is the rank after bordering, so the zero-one matrices have rank `r - 1`. A projective
vector or form is a pair `±f`. We take one member of each pair: a sign vector has last
coordinate one, and the first nonzero coefficient of a form is positive. -/

noncomputable section
namespace FiniteMath.Verification.ProductSpanning

open Finset Polynomial
open scoped Classical Nat Polynomial.Bivariate

/-- A zero-one matrix with distinct nonzero rows and distinct nonzero columns. -/
def Basic {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : Prop :=
  (∀ x y, M x y = 0 ∨ M x y = 1) ∧ Function.Injective M.row ∧ Function.Injective M.col ∧
    (∀ x, M.row x ≠ 0) ∧ ∀ y, M.col y ≠ 0

/-- The number of zero-one vectors in the column span, zero included. -/
def capacity {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : ℕ :=
  {v : Fin i → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ Submodule.span ℝ (Set.range M.col)}.ncard

/-- `J_d(a,b,q)` for `a, b ≥ 1`: the basic matrices with `a - 1` rows, `b - 1` columns,
rank `d` and capacity `q`. -/
def J (d a b q : ℕ) : ℕ :=
  {M : Matrix (Fin (a-1)) (Fin (b-1)) ℝ | Basic M ∧ M.rank = d ∧ capacity M = q}.ncard

abbrev Space (r : ℕ) := Fin r → ℝ

variable {r : ℕ}

def IsSign (x : ℝ) : Prop := x = 1 ∨ x = -1

def Spans (S : Finset (Space r)) : Prop := Submodule.span ℝ (S : Set (Space r)) = ⊤

/-- The projective cube: the sign vectors with last coordinate one. -/
def cube (r : ℕ) : Finset (Space r) :=
  Fintype.piFinset fun i => if i.val+1 = r then {1} else {1, -1}

/-- The first nonzero coefficient is positive. -/
def Normal (f : Space r) : Prop := ∃ i, 0 < f i ∧ ∀ j < i, f j = 0

/-- `Q(P)`: the projective forms with sign values throughout `P`. -/
def tests (P : Finset (Space r)) : Set (Space r) := {f | Normal f ∧ ∀ x ∈ P, IsSign (f ⬝ᵥ x)}

/-- `N_j(T)`: the spanning subsets of `T` with `j` elements. -/
def number (j : ℕ) (T : Set (Space r)) : ℕ :=
  {S : Finset (Space r) | (S : Set (Space r)) ⊆ T ∧ S.card = j ∧ Spans S}.ncard

/-- The denominators in `bases` are positive and all numbers there are finite. -/
theorem tests_finite (P : Finset (Space r)) (sub : P ⊆ cube r) (sp : Spans P) :
    (tests P).Finite ∧ 0 < number r (tests P) := by
  exact SignProjection.Spanning.tests_finite_pos sub sp

#print axioms tests_finite

/-- The count of basic matrices by marking any basis of the column span. -/
theorem bases {a b q : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (J (r-1) a b q : ℚ) = (a ! * b ! : ℚ) / (2^(r-1) * r !) *
      ∑ P ∈ (cube r).powersetCard a with Spans P ∧ (tests P).ncard = q,
        (number b (tests P) : ℚ) / number r (tests P) := by
  exact SignProjection.Spanning.bases hr ha hb

#print axioms bases

/-- The coordinate forms. -/
def axes (r : ℕ) : Finset (Space r) := univ.image fun i => Pi.single i 1

/-- `D_F`: the points of the projective cube where every form in `F` is a sign. -/
def domain (F : Finset (Space r)) : Finset (Space r) :=
  (cube r).filter fun x => ∀ f ∈ F, IsSign (f ⬝ᵥ x)

/-- The sets of projective forms, other than coordinates, whose common domain spans. -/
def families (r : ℕ) : Set (Finset (Space r)) :=
  {F | (∀ f ∈ F, Normal f ∧ f ∉ axes r) ∧ Spans (domain F)}

/-- `h_F`: the equalities `x_i = ±x_j`, `i < j`, whose entire half-cube lies in `D_F`. -/
def halves (F : Finset (Space r)) : ℕ :=
  #{p : Fin r × Fin r × Bool | p.1 < p.2.1 ∧
    ∀ x ∈ cube r, x p.1 = (if p.2.2 then 1 else -1) * x p.2.1 → x ∈ domain F}

/-- `P_T(z)`: the spanning subsets of the axes and `T`, by their size beyond `r`. -/
def spanning (T : Finset (Space r)) : ℚ[X] :=
  ∑ u ∈ range (T.card+1), monomial u (number (r+u) (axes r ∪ T : Set (Space r)) : ℚ)

/-- `Δ(F)`, a polynomial in `z` (inner variable) and `y` (outer variable). -/
def Delta (F : Finset (Space r)) : ℚ[X][Y] :=
  ∑ T ∈ F.powerset, (-1)^(F.card-T.card) *
    (Y^T.card * C (C ((spanning T).eval 0)⁻¹ * spanning T))

/-- There are finitely many families, also when infinite sets of forms are admitted. -/
theorem families_finite (r : ℕ) :
    (families r).Finite ∧
    ∀ F : Set (Space r), (∀ f ∈ F, Normal f) →
      Submodule.span ℝ {x | x ∈ cube r ∧ ∀ f ∈ F, IsSign (f ⬝ᵥ x)} = ⊤ → F.Finite := by
  exact ⟨SignProjection.Spanning.families_finite r, SignProjection.Spanning.sets_finite⟩

#print axioms families_finite

/-- The spanning sets of `a` points in one domain, for any set of forms. A set of this size
that does not span lies in exactly one of the counted half-cubes. -/
theorem spanning_subsets {a : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a)
    (F : Finset (Space r)) :
    #{P ∈ (domain F).powersetCard a | Spans P} + halves F * (2^(r-1)/2).choose a =
      (domain F).card.choose a := by
  exact SignProjection.Spanning.spanning_subsets hr ha F

#print axioms spanning_subsets

/-- The coefficient of `y^t z^u`, with every family. -/
theorem formula {a t u : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (hu : u ≤ t) :
    (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      ((∑ᶠ F ∈ families r,
        (((domain F).card.choose a : ℚ) - halves F * (2^(r-1)/2).choose a) • Delta F).coeff t).coeff u := by
  exact SignProjection.Spanning.formula hr ha hu

#print axioms formula

/-- Only domains of size at least `15N/32` need be included. -/
theorem formula_large {a t u : ℕ} (hr : 2 ≤ r) (ha : 15*2^(r-1) ≤ 32*a) (hu : u ≤ t) :
    (2^(r-1) * r ! * J (r-1) a (r+u) (r+t) : ℚ) / (a ! * (r+u)!) =
      ((∑ᶠ F ∈ {F ∈ families r | 15*2^(r-1) ≤ 32*(domain F).card},
        (((domain F).card.choose a : ℚ) - halves F * (2^(r-1)/2).choose a) • Delta F).coeff t).coeff u := by
  exact SignProjection.Spanning.formula_large hr ha hu

#print axioms formula_large

/-! ## What square counts determine

The occupied cells of the count `C_d` are known and its values vary over all symmetric rational
tables on these cells. The occupied cells for `d = 5` and `d = 6` come from the computer
enumeration outside Lean. -/

/-- The cells whose smaller index is `d + s` and whose larger index is at most `W[s]`. -/
def stairs (d : ℕ) (W : List ℕ) : Set (ℕ × ℕ) :=
  {c | ∃ s < W.length, min c.1 c.2 = d+s ∧ max c.1 c.2 ≤ W.getD s 0}

/-- The occupied cells of `C₅`: 157 cells, 82 up to transposition. -/
def cells5 : Set (ℕ × ℕ) := stairs 5 [31, 23, 19, 17, 16, 13, 12]

/-- The occupied cells of `C₆`: 490 cells, 251 up to transposition. -/
def cells6 : Set (ℕ × ℕ) := stairs 6 [63, 47, 39, 35, 33, 32, 25, 24, 21, 20, 19, 19]

/-- The symmetric rational tables that vanish outside `E`. -/
def tables (E : Set (ℕ × ℕ)) : Submodule ℚ (ℕ → ℕ → ℚ) where
  carrier := {f | (∀ i j, f i j = f j i) ∧ ∀ i j, (i, j) ∉ E → f i j = 0}
  add_mem' h k := ⟨fun i j => by simp only [Pi.add_apply]; rw [h.1, k.1],
    fun i j z => by simp only [Pi.add_apply]; rw [h.2 i j z, k.2 i j z, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' c f h := ⟨fun i j => by simp only [Pi.smul_apply]; rw [h.1],
    fun i j z => by simp only [Pi.smul_apply]; rw [h.2 i j z, smul_zero]⟩

/-- `D_g`: the numbers of zero-one matrices with `n` rows and `n + g` columns, for all `n`. -/
def diagonal (g : ℕ) : (ℕ → ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f n := ∑ i ∈ range (n+1), ∑ j ∈ range (n+g+1),
    f i j * Nat.stirlingSecond (n+1) (i+1) * Nat.stirlingSecond (n+g+1) (j+1)
  map_add' f h := by funext n; simp [add_mul, sum_add_distrib]
  map_smul' c f := by funext n; simp [mul_sum, mul_assoc]

/-- `W`: the total absolute Möbius weights `w_d(n)`, for all `n`. -/
def whitney (d : ℕ) : (ℕ → ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f n := ∑ i ∈ range (n+1), ∑ j ∈ range (2^n),
    Nat.stirlingSecond (n+1) (i+1) * ((-1)^(j+d) * f i j / (j ! : ℚ))
  map_add' f h := by funext n; simp [mul_add, add_div, sum_add_distrib]
  map_smul' c f := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- `C_d(i,j)`. -/
def count (d i j : ℕ) : ℕ := {M : Matrix (Fin i) (Fin j) ℝ | Basic M ∧ M.rank = d}.ncard

/-- `D_g` sends the table `C_d` to the counts `B_d(n,n+g)`. -/
theorem diagonal_counts (d g n : ℕ) : diagonal g (fun i j => (count d i j : ℚ)) n =
    ({M : Matrix (Fin n) (Fin (n+g)) ℝ |
      (∀ x y, M x y = 0 ∨ M x y = 1) ∧ M.rank = d}.ncard : ℚ) := by
  exact SignProjection.Spanning.Tables.gap_counts d g n

#print axioms diagonal_counts

variable {n : ℕ}

/-- The normals of the resonance arrangement: all nonzero zero-one vectors. -/
def normals (n : ℕ) : Set (Fin n → ℝ) := {v | (∀ x, v x = 0 ∨ v x = 1) ∧ v ≠ 0}

/-- A flat, given by the span of the normals of its hyperplanes. -/
def Flat (V : Submodule ℝ (Fin n → ℝ)) : Prop := ∃ A ⊆ normals n, V = Submodule.span ℝ A

/-- The Möbius function of the lattice of flats, from the bottom element. -/
def Mobius (μ : Submodule ℝ (Fin n → ℝ) → ℤ) : Prop :=
  μ ⊥ = 1 ∧ ∀ V, Flat V → V ≠ ⊥ → ∑ᶠ W ∈ {W | Flat W ∧ W ≤ V}, μ W = 0

/-- `W` sends the table `C_d` to `w_d(n)`. -/
theorem whitney_counts (d : ℕ) {μ : Submodule ℝ (Fin n → ℝ) → ℤ} (hμ : Mobius μ) :
    whitney d (fun i j => (count d i j : ℚ)) n =
      ((∑ᶠ V ∈ {V | Flat V ∧ Module.finrank ℝ V = d}, |μ V| : ℤ) : ℚ) := by
  exact SignProjection.Spanning.Tables.weight_counts d hμ

#print axioms whitney_counts

/-- `d = 5`: the dimension, then the ranks of `D₀`, of `(D₀, W)` and of `(D₀, D₁)`. -/
theorem information_five :
    Module.finrank ℚ (tables cells5) = 82 ∧
    Module.finrank ℚ ((tables cells5).map (diagonal 0)) = 65 ∧
    Module.finrank ℚ ((tables cells5).map ((diagonal 0).prod (whitney 5))) = 76 ∧
    Module.finrank ℚ ((tables cells5).map ((diagonal 0).prod (diagonal 1))) = 82 := by
  exact SignProjection.Spanning.Tables.ranks_five

#print axioms information_five

/-- `d = 6`: the dimension, then the ranks of `D₀`, `(D₀, W)`, `(D₀, D₁)`, `(D₀, D₁, W)`,
`(D₁, D₂)` and `(D₀, D₂)`. -/
theorem information_six :
    Module.finrank ℚ (tables cells6) = 251 ∧
    Module.finrank ℚ ((tables cells6).map (diagonal 0)) = 169 ∧
    Module.finrank ℚ ((tables cells6).map ((diagonal 0).prod (whitney 6))) = 196 ∧
    Module.finrank ℚ ((tables cells6).map ((diagonal 0).prod (diagonal 1))) = 247 ∧
    Module.finrank ℚ ((tables cells6).map
      ((diagonal 0).prod ((diagonal 1).prod (whitney 6)))) = 250 ∧
    Module.finrank ℚ ((tables cells6).map ((diagonal 1).prod (diagonal 2))) = 251 ∧
    Module.finrank ℚ ((tables cells6).map ((diagonal 0).prod (diagonal 2))) = 249 := by
  set_option maxRecDepth 20000 in
  exact SignProjection.Spanning.Tables.ranks_six

#print axioms information_six

/-- With all cells of index five fixed, `(D₀, W)` still leaves two degrees of freedom. -/
theorem five_fixed :
    Module.finrank ℚ (tables {c ∈ cells5 | c.1 ≠ 5 ∧ c.2 ≠ 5} ⊓
      LinearMap.ker ((diagonal 0).prod (whitney 5)) : Submodule ℚ (ℕ → ℕ → ℚ)) = 2 := by
  exact SignProjection.Spanning.Tables.fixed_five

#print axioms five_fixed

/-- The unordered factor pairs `u ≤ v` of `p` that can occur for the cells `E`. -/
def factorPairs (E : Set (ℕ × ℕ)) (p : ℕ) : Set (ℕ × ℕ) :=
  {c | 1 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.1*c.2 = p ∧
    ∃ e ∈ E, (c.1 ≤ e.1+1 ∧ c.2 ≤ e.2+1) ∨ (c.2 ≤ e.1+1 ∧ c.1 ≤ e.2+1)}

/-- On any finite set of cells the gaps `0, …, M-1` determine the table if no product has more
than `M` possible factor pairs. -/
theorem gaps_suffice {E : Set (ℕ × ℕ)} (hE : E.Finite) {M : ℕ}
    (hM : ∀ p, (factorPairs E p).ncard ≤ M) {f : ℕ → ℕ → ℚ} (hf : f ∈ tables E)
    (h : ∀ g < M, diagonal g f = 0) : f = 0 := by
  exact SignProjection.Spanning.Tables.gaps_enough hE hM hf.1 hf.2 h

#print axioms gaps_suffice

end FiniteMath.Verification.ProductSpanning
