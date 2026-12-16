module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting binary matrices from a bilinear incidence bound

First count ordered complete bipartite configurations in a finite relation.
Repetitions on both sides are allowed. Exposing a row and summing a power
of the number of remaining columns avoids classifying the final column set
by size. Then apply the count to a pivot minor and its Schur complement.
-/

noncomputable section
namespace Corner
open Finset
open scoped Classical

section Relation

variable {A B : Type*} (E : A → B → Prop)

def neighbors (X : Finset B) (y : A) := X.filter (E y)

/-- A bound on the product of set sizes when the density exceeds η. -/
def Incidence (η K : ℝ) : Prop :=
  ∀ (X : Finset B) (Y : Finset A), X.Nonempty → Y.Nonempty →
    η * X.card * Y.card < ∑ y ∈ Y, ((neighbors E X y).card : ℝ) →
    (X.card : ℝ) * Y.card ≤ K

def common {p : ℕ} (X : Finset B) (y : Fin p → A) :=
  X.filter fun x => ∀ i, E (y i) x

variable [Fintype A]

/-- Number of choices of p rows followed by R compatible columns in X. -/
def mass (R p : ℕ) (X : Finset B) : ℝ :=
  ∑ y : Fin p → A, ((common E X y).card : ℝ) ^ R

lemma mass_succ (R p : ℕ) (X : Finset B) :
    mass E R (p + 1) X = ∑ y : A, mass E R p (neighbors E X y) := by
  unfold mass
  rw [← (Fin.consEquiv (fun _ : Fin (p+1) => A)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => sum_congr rfl fun ys _ => ?_
  have he : common E X ((Fin.consEquiv (fun _ : Fin (p+1) => A)) (y, ys)) =
      common E (neighbors E X y) ys := by
    ext x
    simp [common, neighbors, Fin.consEquiv, Fin.forall_fin_succ, and_assoc]
  rw [he]

variable {E} {η K : ℝ}

/-- Rows retaining more than an η fraction form a dense rectangle with X. -/
lemma retaining_le (hK : 0 ≤ K) (h : Incidence E η K) (X : Finset B) :
    (X.card : ℝ) *
      (univ.filter fun y => η * X.card < ((neighbors E X y).card : ℝ)).card ≤ K := by
  let Y := univ.filter fun y => η * X.card < ((neighbors E X y).card : ℝ)
  change (X.card : ℝ) * Y.card ≤ K
  rcases X.eq_empty_or_nonempty with hX | hX
  · rw [hX, card_empty, Nat.cast_zero, zero_mul]
    exact hK
  rcases Y.eq_empty_or_nonempty with hY | hY
  · rw [hY, card_empty, Nat.cast_zero, mul_zero]
    exact hK
  apply h X Y hX hY
  calc
    _ = ∑ _y ∈ Y, η * X.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ < _ := sum_lt_sum_of_nonempty hY fun _ hy => (mem_filter.mp hy).2

variable [Fintype B]

/-- The price of one row when the remaining column count has exponent n+1. -/
theorem moment_step (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Incidence E η K)
    (X : Finset B) (n : ℕ) :
    ∑ y, ((neighbors E X y).card : ℝ) ^ (n+1) ≤
      (X.card : ℝ) ^ n * (K + Fintype.card A * (Fintype.card B : ℝ) * η ^ (n+1)) := by
  let H := fun y => η * X.card < ((neighbors E X y).card : ℝ)
  rw [← sum_filter_add_sum_filter_not univ H, mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (univ.filter H).card • ((X.card : ℝ) ^ (n+1)) := by
        apply sum_le_card_nsmul
        intro y _
        gcongr
        exact filter_subset (E y) X
      _ = (X.card : ℝ) ^ n * (X.card * ((univ.filter H).card : ℝ)) := by
        rw [nsmul_eq_mul, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (retaining_le hK h X) (by positivity)
  · let L := univ.filter fun y => ¬ H y
    calc
      _ ≤ L.card • ((η * X.card) ^ (n+1)) := by
        apply sum_le_card_nsmul
        intro y hy
        exact pow_le_pow_left₀ (by positivity) (le_of_not_gt (mem_filter.mp hy).2) _
      _ = (X.card : ℝ) ^ n * (L.card * (X.card : ℝ) * η ^ (n+1)) := by
        rw [nsmul_eq_mul, mul_pow, pow_succ (X.card : ℝ)]
        ring
      _ ≤ _ := by
        gcongr
        · exact card_le_univ _
        · exact card_le_univ _

theorem mass_le (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Incidence E η K)
    {R p : ℕ} (hp : p ≤ R) (X : Finset B) :
    mass E R p X ≤ (X.card : ℝ) ^ (R-p) *
      ∏ i ∈ range p, (K + Fintype.card A * (Fintype.card B : ℝ) * η ^ (R-i)) := by
  induction p generalizing X with
  | zero => simp [mass, common]
  | succ p ih =>
    let D := ∏ i ∈ range p, (K + Fintype.card A * (Fintype.card B : ℝ) * η ^ (R-i))
    have hD : 0 ≤ D := prod_nonneg fun _ _ => by positivity
    have he : R - p = R - (p+1) + 1 := by omega
    rw [mass_succ, prod_range_succ]
    calc
      _ ≤ ∑ y, ((neighbors E X y).card : ℝ) ^ (R-p) * D :=
        sum_le_sum fun y _ => ih (by omega) (neighbors E X y)
      _ = (∑ y, ((neighbors E X y).card : ℝ) ^ (R-p)) * D := (sum_mul ..).symm
      _ ≤ ((X.card : ℝ) ^ (R-(p+1)) *
          (K + Fintype.card A * (Fintype.card B : ℝ) * η ^ (R-p))) * D := by
        rw [he]
        exact mul_le_mul_of_nonneg_right (moment_step hη hK h X _) hD
      _ = _ := by rw [mul_assoc, mul_comm _ D]

/-- Ordered rows and columns, with every crossing in E. -/
abbrev Pairs (E : A → B → Prop) (p R : ℕ) :=
  {z : (Fin p → A) × (Fin R → B) // ∀ i j, E (z.1 i) (z.2 j)}

theorem count_pairs (E : A → B → Prop) (p R : ℕ) :
    (Nat.card (Pairs E p R) : ℝ) = mass E R p univ := by
  let e : Pairs E p R ≃ Σ y : Fin p → A, (Fin R → ↥(common E univ y)) := {
    toFun z := ⟨z.val.1, fun j => ⟨z.val.2 j,
      mem_filter.mpr ⟨mem_univ _, fun i => z.property i j⟩⟩⟩
    invFun z := ⟨(z.1, fun j => (z.2 j).val),
      fun i j => (mem_filter.mp (z.2 j).property).2 i⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, mass]

theorem pairs_le (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Incidence E η K) (R : ℕ) :
    (Nat.card (Pairs E R R) : ℝ) ≤
      ∏ i ∈ range R, (K + Fintype.card A * (Fintype.card B : ℝ) * η ^ (R-i)) := by
  rw [count_pairs]
  simpa only [Nat.sub_self, pow_zero, one_mul] using mass_le hη hK h (le_refl R) univ

end Relation

section Pivots
open Matrix
variable {F : Type*} [Field F] {m t : ℕ}

/-- A rank-t completion using the indicated rows and columns. -/
def completion (M : Matrix (Fin m) (Fin m) F) (r c : Fin t → Fin m) :=
  M.submatrix id c * (M.submatrix r c)⁻¹ * M.submatrix r id

def extend (r : Fin t → Fin m) (i : Fin m) : Fin t ⊕ Unit → Fin m :=
  Sum.elim r (fun _ => i)

/-- The determinant of a pivot extended by one row and one column. -/
lemma det_extend (M : Matrix (Fin m) (Fin m) F) (r c : Fin t → Fin m)
    (hu : (M.submatrix r c).det ≠ 0) (i j : Fin m) :
    (M.submatrix (extend r i) (extend c j)).det =
      (M.submatrix r c).det * (M i j - completion M r c i j) := by
  let u := fun _ : Unit => i
  let v := fun _ : Unit => j
  have he : M.submatrix (extend r i) (extend c j) =
      fromBlocks (M.submatrix r c) (M.submatrix r v) (M.submatrix u c) (M.submatrix u v) := by
    ext a b
    cases a <;> cases b <;> rfl
  let := invertibleOfIsUnitDet (M.submatrix r c) (isUnit_iff_ne_zero.mpr hu)
  rw [he, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (n := Unit)]
  rfl

/-- A full-rank pivot determines every remaining entry. -/
theorem schur (M : Matrix (Fin m) (Fin m) F) (r c : Fin t → Fin m)
    (hu : (M.submatrix r c).det ≠ 0) (hr : M.rank ≤ t) : M = completion M r c := by
  ext i j
  by_contra hne
  have hd : (M.submatrix (extend r i) (extend c j)).det ≠ 0 := by
    rw [det_extend M r c hu]
    exact mul_ne_zero hu (sub_ne_zero.mpr hne)
  have hle := (M.rank_submatrix_le (extend r i) (extend c j)).trans hr
  rw [rank_of_det_ne_zero hd, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hle
  omega

/-- No maximal-minor assumption is needed. If the current pivot is too
small, some entry differs from its rank-t completion and extends it. -/
theorem exists_minor (M : Matrix (Fin m) (Fin m) F) (ht : t ≤ M.rank) :
    ∃ r c : Fin t → Fin m, (M.submatrix r c).det ≠ 0 := by
  induction t with
  | zero => exact ⟨Fin.elim0, Fin.elim0, by rw [det_fin_zero]; exact one_ne_zero⟩
  | succ t ih =>
    obtain ⟨r, c, hu⟩ := ih (by omega)
    have h : ∃ i j, M i j ≠ completion M r c i j := by
      by_contra! he
      have he' : M = completion M r c := by ext i j; exact he i j
      have hle : M.rank ≤ t := calc
        _ = (completion M r c).rank := congrArg Matrix.rank he'
        _ ≤ (M.submatrix id c * (M.submatrix r c)⁻¹).rank := rank_mul_le_left _ _
        _ ≤ t := rank_le_width _
      omega
    obtain ⟨i, j, hne⟩ := h
    let e : Fin (t+1) ≃ Fin t ⊕ Unit := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨extend r i ∘ e, extend c j ∘ e, ?_⟩
    rw [← submatrix_submatrix, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      isUnit_submatrix_equiv, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_extend M r c hu]
    exact mul_ne_zero hu (sub_ne_zero.mpr hne)

/-- Use the increasing order on both pivot index sets. -/
abbrev Positions (m t : ℕ) := {s : Finset (Fin m) // s.card = t}

def pick (s : Positions m t) : Fin t → Fin m := s.val.orderEmbOfFin s.property

def rest (s : Positions m t) : Fin (m-t) → Fin m :=
  s.valᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, s.property])

lemma cover (s : Positions m t) (i : Fin m) :
    (∃ k, pick s k = i) ∨ (∃ k, rest s k = i) := by
  change i ∈ Set.range (pick s) ∨ i ∈ Set.range (rest s)
  simp only [pick, rest, range_orderEmbOfFin, mem_coe, mem_compl]
  exact em _

private lemma sort_indices {r : Fin t → Fin m} (hr : Function.Injective r) :
    ∃ (s : Positions m t) (e : Fin t ≃ Fin t), pick s = r ∘ e := by
  let s : Positions m t := ⟨univ.image r, by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]⟩
  have h : ∀ i, ∃ j, r j = pick s i := by
    intro i
    have hi : pick s i ∈ univ.image r := orderEmbOfFin_mem s.val s.property i
    simpa using hi
  choose g hg using h
  have hinj : Function.Injective g := by
    intro i j hij
    apply (s.val.orderEmbOfFin s.property).injective
    change pick s i = pick s j
    rw [← hg, ← hg, hij]
  exact ⟨s, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj),
    funext fun i => (hg i).symm⟩

theorem exists_pivot (M : Matrix (Fin m) (Fin m) F) (ht : t ≤ M.rank) :
    ∃ r c : Positions m t, (M.submatrix (pick r) (pick c)).det ≠ 0 := by
  obtain ⟨r, c, hu⟩ := exists_minor M ht
  have hr : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact hu (det_zero_of_row_eq hne (by ext; simp [hij]))
  have hc : Function.Injective c := by
    intro i j hij
    by_contra hne
    exact hu (det_zero_of_column_eq hne (by intro; simp [hij]))
  obtain ⟨s, e, he⟩ := sort_indices hr
  obtain ⟨w, f, hf⟩ := sort_indices hc
  refine ⟨s, w, ?_⟩
  rw [he, hf, ← submatrix_submatrix, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    isUnit_submatrix_equiv, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact hu

end Pivots

section Binary
open Matrix
variable {F : Type*} [Field F] {m t : ℕ}

abbrev Cube (t : ℕ) := Fin t → Bool
abbrev Square (m : ℕ) := Fin m → Cube m

def bits (F : Type*) [Field F] (W : Square m) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j => if W i j then 1 else 0

def pair (V : Matrix (Fin t) (Fin t) F) (y x : Cube t) :=
  ∑ j, (∑ i, (if y i then 1 else 0) * V i j) * (if x j then 1 else 0)

def binary (V : Matrix (Fin t) (Fin t) F) (y x : Cube t) : Prop :=
  pair V y x = 0 ∨ pair V y x = 1

def pivot (r c : Positions m t) (W : Square m) : Square t :=
  fun i j => W (pick r i) (pick c j)

/-- The two blocks adjacent to the pivot, stored as row and column lists. -/
def adjacent (r c : Positions m t) (W : Square m) :
    (Fin (m-t) → Cube t) × (Fin (m-t) → Cube t) :=
  (fun i k => W (rest r i) (pick c k), fun j k => W (pick r k) (rest c j))

def Matches (F : Type*) [Field F] (r c : Positions m t) (U : Square t) (W : Square m) :=
  pivot r c W = U ∧ (bits F U).det ≠ 0 ∧ (bits F W).rank ≤ t

variable {r c : Positions m t} {U : Square t} {W Z : Square m}

lemma crossing (h : Matches F r c U W) (i j : Fin (m-t)) :
    bits F W (rest r i) (rest c j) =
      pair (bits F U)⁻¹ ((adjacent r c W).1 i) ((adjacent r c W).2 j) := by
  obtain ⟨rfl, hu, hr⟩ := h
  have he := schur (bits F W) (pick r) (pick c) hu hr
  exact congrArg (fun M : Matrix (Fin m) (Fin m) F => M (rest r i) (rest c j)) he

lemma compatible (h : Matches F r c U W) (i j : Fin (m-t)) :
    binary (bits F U)⁻¹ ((adjacent r c W).1 i) ((adjacent r c W).2 j) := by
  unfold binary
  rw [← crossing h]
  cases he : W (rest r i) (rest c j) <;> simp [bits, he]

lemma determined (hw : Matches F r c U W) (hz : Matches F r c U Z)
    (ha : adjacent r c W = adjacent r c Z) : W = Z := by
  have hp := hw.1.trans hz.1.symm
  have hy := congrArg Prod.fst ha
  have hx := congrArg Prod.snd ha
  funext i j
  rcases cover r i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases cover c j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact congrFun (congrFun hp a) b
  · exact congrFun (congrFun hx b) a
  · exact congrFun (congrFun hy a) b
  · have he : bits F W (rest r a) (rest c b) = bits F Z (rest r a) (rest c b) := by
      rw [crossing hw, crossing hz, ha]
    cases hew : W (rest r a) (rest c b) <;> cases hez : Z (rest r a) (rest c b) <;>
      simp [bits, hew, hez] at he ⊢

/-- With the pivot and its locations fixed, the completions inject into
ordered complete bipartite configurations for its inverse. -/
theorem fixed_pivot (F : Type*) [Field F] (r c : Positions m t) (U : Square t) :
    Nat.card {W // Matches F r c U W} ≤ Nat.card (Pairs (binary (bits F U)⁻¹) (m-t) (m-t)) := by
  let f : {W // Matches F r c U W} → Pairs (binary (bits F U)⁻¹) (m-t) (m-t) :=
    fun W => ⟨adjacent r c W.val, compatible W.property⟩
  apply Nat.card_le_card_of_injective f
  intro W Z he
  exact Subtype.ext (determined W.property Z.property (congrArg Subtype.val he))

end Binary

section Count

private lemma count_cover {I W : Type*} [Fintype I] [Finite W] (P : I → W → Prop) (Q : W → Prop)
    (hc : ∀ w, Q w → ∃ i, P i w) :
    (Nat.card {w // Q w} : ℝ) ≤ ∑ i, (Nat.card {w // P i w} : ℝ) := by
  have h : ∀ w : {w // Q w}, ∃ i, P i w.val := fun w => hc _ w.property
  choose f hf using h
  let g : {w // Q w} → Σ i, {w // P i w} := fun w => ⟨f w, w.val, hf w⟩
  have hg : Function.Injective g := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : Σ i, {w // P i w} => z.2.val) he)
  rw [← Nat.cast_sum, ← Nat.card_sigma]
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective g hg)

lemma card_positions (m t : ℕ) : Fintype.card (Positions m t) = m.choose t := by
  have he : univ.filter (fun s : Finset (Fin m) => s.card = t) =
      powersetCard t (univ : Finset (Fin m)) := by
    ext s
    simp
  unfold Positions
  rw [Fintype.card_subtype, he, card_powersetCard, card_univ, Fintype.card_fin]

lemma card_cube (t : ℕ) : Fintype.card (Cube t) = 2 ^ t := by
  unfold Cube
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma card_square (t : ℕ) : Fintype.card (Square t) = 2 ^ (t*t) := by
  unfold Square
  rw [Fintype.card_fun, card_cube, Fintype.card_fin, ← pow_mul]

/-- The incidence hypothesis is required only in dimension t. -/
def Bilinear (F : Type*) [Field F] (t : ℕ) (η K : ℝ) : Prop :=
  ∀ V : Matrix (Fin t) (Fin t) F, IsUnit V.det → Incidence (binary V) η K

def factors (t R : ℕ) (η K : ℝ) : ℝ :=
  ∏ i ∈ range R, (K + (2:ℝ)^(2*t) * η^(i+1))

def bound (m t : ℕ) (η K : ℝ) : ℝ :=
  (m.choose t : ℝ)^2 * (2:ℝ)^(t*t) * factors t (m-t) η K

variable {F : Type*} [Field F] {m t : ℕ} {η K : ℝ}

lemma matches_le (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Bilinear F t η K)
    (r c : Positions m t) (U : Square t) :
    (Nat.card {W // Matches F r c U W} : ℝ) ≤ factors t (m-t) η K := by
  by_cases hu : (bits F U).det = 0
  · have he : IsEmpty {W // Matches F r c U W} := ⟨fun W => W.property.2.1 hu⟩
    rw [Nat.card_eq_zero.mpr (.inl he), Nat.cast_zero]
    exact prod_nonneg fun _ _ => by positivity
  have hv := (bits F U).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hu)
  refine (Nat.cast_le.mpr (fixed_pivot F r c U)).trans ((pairs_le hη hK (h _ hv) (m-t)).trans ?_)
  unfold factors
  rw [← prod_range_reflect (fun i => K + (2:ℝ)^(2*t) * η^(i+1))]
  apply le_of_eq
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [card_cube, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul,
    show m-t-1-i+1 = m-t-i by omega]

/-- Exact rank, including t=0. The positions cost only two binomial factors. -/
theorem rank_eq_le (hη : 0 ≤ η) (hK : 0 ≤ K) (h : Bilinear F t η K) (m : ℕ) :
    (Nat.card {W : Square m // (bits F W).rank = t} : ℝ) ≤ bound m t η K := by
  let I := Positions m t × Positions m t × Square t
  let P : I → Square m → Prop := fun i => Matches F i.1 i.2.1 i.2.2
  have hc (W : Square m) (hw : (bits F W).rank = t) : ∃ i, P i W := by
    obtain ⟨r, c, hu⟩ := exists_pivot (bits F W) hw.ge
    exact ⟨(r, c, pivot r c W), rfl, hu, hw.le⟩
  calc
    _ ≤ ∑ i, (Nat.card {W // P i W} : ℝ) :=
      count_cover P (fun W => (bits F W).rank = t) hc
    _ ≤ ∑ _i : I, factors t (m-t) η K := sum_le_sum fun i _ =>
      matches_le hη hK h i.1 i.2.1 i.2.2
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, I, Fintype.card_prod, card_positions,
        card_square, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, bound]
      ring

/-- Sum over the possible ranks. The incidence constants can depend on dimension. -/
theorem rank_le_sum {K : ℕ → ℝ} (hη : 0 ≤ η) (hK : ∀ s ≤ t, 0 ≤ K s)
    (h : ∀ s ≤ t, Bilinear F s η (K s)) (m : ℕ) :
    (Nat.card {W : Square m // (bits F W).rank ≤ t} : ℝ) ≤
      ∑ s ∈ range (t+1), bound m s η (K s) := by
  let P := fun (s : Fin (t+1)) (W : Square m) => (bits F W).rank = s.val
  have hc (W : Square m) (hw : (bits F W).rank ≤ t) : ∃ s, P s W :=
    ⟨⟨_, Nat.lt_succ_of_le hw⟩, rfl⟩
  rw [← Fin.sum_univ_eq_sum_range (fun s => bound m s η (K s))]
  refine (count_cover P (fun W => (bits F W).rank ≤ t) hc).trans (sum_le_sum fun s _ => ?_)
  exact rank_eq_le hη (hK _ (Nat.le_of_lt_succ s.isLt)) (h _ (Nat.le_of_lt_succ s.isLt)) m

end Count

section Reduction
variable {F L : Type*} [Field F] [Field L] [CharZero L] {m t : ℕ}

private def integral (W : Square m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => if W i j then 1 else 0

private lemma det_cast (F : Type*) [Field F] (W : Square m) :
    (bits F W).det = ((integral W).det : F) := by
  have he : bits F W = (Int.castRingHom F).mapMatrix (integral W) := by
    ext i j
    cases hw : W i j <;> simp [bits, integral, hw, RingHom.mapMatrix_apply]
  rw [he, ← RingHom.map_det]
  rfl

/-- Reduction of an integral binary matrix to any field cannot increase
its rank relative to a field of characteristic zero. -/
theorem reduction_le (F L : Type*) [Field F] [Field L] [CharZero L] (W : Square m) :
    (bits F W).rank ≤ (bits L W).rank := by
  obtain ⟨r, c, hu⟩ := exists_minor (bits F W) (le_refl _)
  let U : Square (bits F W).rank := fun i j => W (r i) (c j)
  have hF : (bits F U).det ≠ 0 := hu
  rw [det_cast] at hF
  have hL : (bits L U).det ≠ 0 := by
    rw [det_cast, Int.cast_ne_zero]
    intro h
    exact hF (by rw [h, Int.cast_zero])
  have hle := (bits L W).rank_submatrix_le r c
  change (bits L U).rank ≤ _ at hle
  rwa [Matrix.rank_of_det_ne_zero hL, Fintype.card_fin] at hle

theorem charZero_rank_le_sum (L : Type*) [Field L] [CharZero L] {K : ℕ → ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hK : ∀ s ≤ t, 0 ≤ K s) (h : ∀ s ≤ t, Bilinear F s η (K s)) (m : ℕ) :
    (Nat.card {W : Square m // (bits L W).rank ≤ t} : ℝ) ≤
      ∑ s ∈ range (t+1), bound m s η (K s) := by
  let f : {W : Square m // (bits L W).rank ≤ t} → {W : Square m // (bits F W).rank ≤ t} :=
    fun W => ⟨W.val, (reduction_le F L W.val).trans W.property⟩
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun W : {W : Square m // (bits F W).rank ≤ t} => W.val) he)
  exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans (rank_le_sum hη hK h m)

end Reduction

section Exponent
variable {m t d l : ℕ} {η K : ℝ}

/-- Only the first l factors need the full extra t bits. -/
theorem factors_le (hη : 0 ≤ η) (hη' : η ≤ 1) (hK : 0 ≤ K)
    (hc : K ≤ (2:ℝ)^(t+d)) (hl : (2:ℝ)^t * η^(l+1) ≤ 1) (R : ℕ) :
    factors t R η K ≤ (2:ℝ)^((t+d+1)*R + t*l) := by
  have hterm (i : ℕ) : K + (2:ℝ)^(2*t) * η^(i+1) ≤
      (2:ℝ)^(t+d+1) * (if i < l then 2^t else 1) := by
    have hbase : (1:ℝ) ≤ (if i < l then 2^t else 1) := by
      split_ifs
      · exact one_le_pow₀ (by norm_num)
      · exact le_rfl
    have hi : (2:ℝ)^t * η^(i+1) ≤ (if i < l then 2^t else 1) := by
      split_ifs with h
      · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hη hη')
      · exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη hη' (by omega : l+1 ≤ i+1))
          (by positivity)).trans hl
    rw [pow_succ (2:ℝ) (t+d), mul_assoc,
      two_mul (if i < l then (2:ℝ)^t else 1), mul_add]
    refine add_le_add (hc.trans (le_mul_of_one_le_right (by positivity) hbase)) ?_
    rw [two_mul t, pow_add, mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right t d)) hi
      (by positivity) (by positivity)
  have hsize : #((range R).filter (fun i => i < l)) ≤ l := by
    apply le_trans _ (card_range l).le
    exact card_le_card fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  calc
    _ ≤ ∏ i ∈ range R, ((2:ℝ)^(t+d+1) * (if i < l then 2^t else 1)) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hterm i)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter, prod_const, card_range, prod_const,
        ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsize) _)

theorem bound_le (ht : t ≤ m) (hη : 0 ≤ η) (hη' : η ≤ 1) (hK : 0 ≤ K)
    (hc : K ≤ (2:ℝ)^(t+d)) (hl : (2:ℝ)^m * η^(l+1) ≤ 1) :
    bound m t η K ≤ (2:ℝ)^(m*t + (d+l+3)*m) := by
  have hl' : (2:ℝ)^t * η^(l+1) ≤ 1 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) ht) (by positivity)).trans hl
  have hchoose : (m.choose t : ℝ) ≤ (2:ℝ)^m := by exact_mod_cast Nat.choose_le_two_pow m t
  have hexp : m*2 + t*t + ((t+d+1)*(m-t) + t*l) ≤ m*t + (d+l+3)*m := calc
    _ = m*2 + t*(t+(m-t)) + (d+1)*(m-t) + t*l := by ring
    _ ≤ m*2 + t*m + (d+1)*m + m*l := by
      rw [Nat.add_sub_of_le ht]
      gcongr
      exact Nat.sub_le m t
    _ = _ := by ring
  calc
    _ ≤ ((2:ℝ)^m)^2 * 2^(t*t) * 2^((t+d+1)*(m-t) + t*l) := by
      apply mul_le_mul _ (factors_le hη hη' hK hc hl' (m-t)) _ (by positivity)
      · gcongr
      · exact prod_nonneg fun _ _ => by positivity
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hexp

/-- A finite leading exponent with explicit costs. A uniform d-bit overhead
in the incidence estimate and l initial factors cost at most (d+l+4)m
bits including both pivot locations and summation over the ranks. -/
theorem sum_bound_le
    {K : ℕ → ℝ} (ht : t ≤ m) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hK : ∀ s ≤ t, 0 ≤ K s) (hc : ∀ s ≤ t, K s ≤ (2:ℝ)^(s+d))
    (hl : (2:ℝ)^m * η^(l+1) ≤ 1) :
    (∑ s ∈ range (t+1), bound m s η (K s)) ≤ (2:ℝ)^(m*t + (d+l+4)*m) := by
  have hs : ((t+1 : ℕ) : ℝ) ≤ (2:ℝ)^m := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := t))).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  calc
    _ ≤ ∑ _s ∈ range (t+1), (2:ℝ)^(m*t + (d+l+3)*m) := by
      refine sum_le_sum fun s hs => ?_
      have hst := Nat.le_of_lt_succ (mem_range.mp hs)
      exact (bound_le (hst.trans ht) hη hη' (hK _ hst) (hc _ hst) hl).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hst) _))
    _ ≤ (2:ℝ)^m * (2:ℝ)^(m*t + (d+l+3)*m) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; ring

end Exponent

section Uniform
variable {γ C : ℝ} {m s D : ℕ}

private lemma overhead (hγ : 0 < γ) (hC : C ≤ (2:ℝ)^D) (hs : s ≤ m) :
    C * (2:ℝ)^((1+γ)*s) ≤ (2:ℝ)^(s+(D+⌈γ*m⌉₊)) := by
  calc
    _ ≤ (2:ℝ)^D * (2:ℝ)^((1+γ)*s) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_add, Nat.cast_add]
      have hle : γ * s ≤ (⌈γ*m⌉₊ : ℝ) :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hγ.le).trans (Nat.le_ceil _)
      linarith

private lemma decay (hγ : 0 < γ) (m : ℕ) :
    (2:ℝ)^m * ((2:ℝ)^(-γ⁻¹))^(⌈γ*m⌉₊+1) ≤ 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  rw [neg_mul, ← sub_eq_add_neg, sub_nonpos, le_inv_mul_iff₀ hγ]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

/-- The constants are chosen before the matrix size. This estimate is
uniform over the target rank t, including both endpoints. -/
theorem uniform_count (L : Type*) [Field L]
    (h : ∀ {γ η : ℝ}, 0 < γ → 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m t : ℕ,
      (Nat.card {W : Square m // (bits L W).rank ≤ t} : ℝ) ≤
        ∑ s ∈ range (t+1), bound m s η (C * (2:ℝ)^((1+γ)*s))) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ t ≤ m,
      (Nat.card {W : Square m // (bits L W).rank ≤ t} : ℝ) ≤
        (2:ℝ)^((m:ℝ)*t + ε*m^2) := by
  intro ε hε
  let γ := ε/4
  let η := (2:ℝ)^(-γ⁻¹)
  have hγ : 0 < γ := by unfold γ; positivity
  have hη : 0 < η := Real.rpow_pos_of_pos (by norm_num) _
  have hη' : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
  obtain ⟨C, hC, hcount⟩ := h hγ hη
  obtain ⟨D, hD⟩ := exists_nat_gt C
  have hD' : C ≤ (2:ℝ)^D := hD.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := D)).le)
  obtain ⟨M, hM⟩ := exists_nat_gt (((D:ℝ)+6)/(ε/2))
  refine ⟨M, fun m hm t ht => ?_⟩
  let k := ⌈γ*m⌉₊
  have hlarge : (D:ℝ) + 6 ≤ m * (ε/2) :=
    (div_le_iff₀ (by positivity : 0 < ε/2)).mp (hM.le.trans (Nat.cast_le.mpr hm))
  have hbits : ((D+k+k+4 : ℕ) : ℝ) ≤ ε*m := by
    have hk : (k:ℝ) < γ*m + 1 := Nat.ceil_lt_add_one (by positivity)
    unfold γ at hk
    push_cast
    linarith
  refine (hcount m t).trans ?_
  calc
    _ ≤ (2:ℝ)^(m*t+(D+k+k+4)*m) := sum_bound_le ht hη.le hη' (fun _ _ => by positivity)
      (fun _ hs => overhead hγ hD' (hs.trans ht)) (decay hγ m)
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, sq, ← mul_assoc ε]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hbits (Nat.cast_nonneg _)) _

end Uniform
end Corner
