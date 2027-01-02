module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Review.LawProperProof.Sampling

@[expose] public section

/-! Paper 2, Section 21.3: an experiment that samples a table with a prescribed loss of rank up to an exponentially
small distance in total variation. The proof is in the modules of `LawProperProof`. This file does not import the
statement file. -/

noncomputable section
namespace FiniteMath.Verification.LawSampling
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- The probability vectors on the letters with largest weight at most `1 - η`. Weights may vanish. -/
def laws (ι : Type) [Fintype ι] (η : ℝ) : Set (ι → ℝ) :=
  {w | ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ∧ ∀ i, w i ≤ 1 - η}

/-- The probability of a table of independent letters of law `w`. -/
def weight {m n : ℕ} (w : ι → ℝ) (X : Matrix (Fin m) (Fin n) ι) : ℝ := ∏ i, ∏ j, w (X i j)

/-- The probability of an event under this product law. -/
def prob {m n : ℕ} (w : ι → ℝ) (E : Matrix (Fin m) (Fin n) ι → Prop) : ℝ :=
  ∑ X, if E X then weight w X else 0

/-- The product law given an event. -/
def given {m n : ℕ} (w : ι → ℝ) (E : Matrix (Fin m) (Fin n) ι → Prop) (X : Matrix (Fin m) (Fin n) ι) : ℝ :=
  (if E X then weight w X else 0) / prob w E

/-- The distance in total variation. -/
def distance {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ) : ℝ := (∑ x, |P x - Q x|) / 2

variable {F : Type*} [Field F]

/-- The law extended by zero to the whole field. -/
def mass (a : ι → F) (w : ι → ℝ) (y : F) : ℝ := ∑ i, if a i = y then w i else 0

/-- The set of all ratios of two nonzero letters. -/
def ratios (a : ι → F) : Finset F :=
  ((univ : Finset (ι × ι)).filter (fun p => a p.1 ≠ 0 ∧ a p.2 ≠ 0)).image (fun p => a p.1 / a p.2)

/-- What a labelled pattern says about one row. -/
inductive Role (a : ι → F) (m : ℕ)
  /-- The row is an anchor or belongs to no block. -/
  | free
  /-- The row vanishes. -/
  | zero
  /-- The row is the multiple by `g` of the row `r`, the anchor of its block. -/
  | copy (r : Fin m) (g : ratios a)

/-- The labelled patterns of total loss `k` on `m` rows. The anchor of a block is its first row. So a block of size
`j+1` has `j` copies, and the loss is the number of rows that are not free. -/
structure Pattern (a : ι → F) (m k : ℕ) where
  role : Fin m → Role a m
  anchor : ∀ i r g, role i = .copy r g → r < i ∧ role r = .free
  loss : #{i | role i ≠ .free} = k

variable {a : ι → F} {m n k : ℕ}

/-- A table satisfies a pattern on its rows. -/
def Pattern.Holds (p : Pattern a m k) (X : Matrix (Fin m) (Fin n) ι) : Prop :=
  ∀ i j, match p.role i with
    | .free => True
    | .zero => a (X i j) = 0
    | .copy r g => a (X i j) = (g : F) * a (X r j)

/-- The product of `μ(g x)` over the multipliers `g` of the copies of the row `i`. -/
def Pattern.partners (w : ι → ℝ) (p : Pattern a m k) (i : Fin m) (x : F) : ℝ :=
  ∏ l, match p.role l with
    | .copy r g => if r = i then mass a w ((g : F) * x) else 1
    | _ => 1

/-- The probability of one entry in the second and third step, given the earlier rows. An anchor letter `x` has
probability `μ(x) ∏ μ(g x) / D(g)`. For a row in no block both products are empty and `D = 1`, so the letter has law
`μ`. -/
def Pattern.entry (w : ι → ℝ) (p : Pattern a m k) (X : Matrix (Fin m) (Fin n) ι) (i : Fin m) (j : Fin n) : ℝ :=
  match p.role i with
  | .free => w (X i j) * p.partners w i (a (X i j)) / ∑ x, w x * p.partners w i (a x)
  | .zero => if a (X i j) = 0 then 1 else 0
  | .copy r g => if a (X i j) = (g : F) * a (X r j) then 1 else 0

/-- The law of the table that the second and third steps fill in for a pattern on the rows. -/
def Pattern.fill (w : ι → ℝ) (p : Pattern a m k) (X : Matrix (Fin m) (Fin n) ι) : ℝ :=
  ∏ i, ∏ j, p.entry w X i j

/-- There are finitely many patterns. -/
instance : Finite (Pattern a m k) := by
  have : Finite (Role a m) := Finite.of_injective
    (fun r : Role a m => (match r with
      | .free => none
      | .zero => some none
      | .copy r g => some (some (r, g)) : Option (Option (Fin m × ratios a))))
    (by rintro (_|_|_) (_|_|_) h <;> simp_all)
  exact Finite.of_injective Pattern.role (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)

instance : Fintype (Pattern a m k) := Fintype.ofFinite _

/-- The experiment on the rows. A pattern is chosen with probability proportional to its probability under the
product law. -/
def rowSample (a : ι → F) (w : ι → ℝ) (k : ℕ) (X : Matrix (Fin m) (Fin n) ι) : ℝ :=
  ∑ p : Pattern a m k, prob w (fun Y : Matrix (Fin m) (Fin n) ι => p.Holds Y) /
    (∑ p' : Pattern a m k, prob w (fun Y : Matrix (Fin m) (Fin n) ι => p'.Holds Y)) * p.fill w X

/-- The experiment on a square. A fair coin chooses rows or columns. -/
def squareSample (a : ι → F) (w : ι → ℝ) (k : ℕ) (X : Matrix (Fin n) (Fin n) ι) : ℝ :=
  1/2 * rowSample a w k X + 1/2 * rowSample a w k Xᵀ

/-- The event `F_k`: some minor of order `n-k` vanishes. -/
def VanishingMinor {n : ℕ} (k : ℕ) (Y : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ r c : Fin (n-k) ↪o Fin n, (Y.submatrix r c).det = 0

/-- A role as a mark in the proof modules. -/
def Role.toMark : Role a m → JSS.Proper.Mark (Fin m) (JSS.Moving.ratios a)
  | .free => none
  | .zero => some none
  | .copy r g => some (some (r, g))

def Role.ofMark : JSS.Proper.Mark (Fin m) (JSS.Moving.ratios a) → Role a m
  | none => .free
  | some none => .zero
  | some (some (r, g)) => .copy r g

theorem toMark_ofMark (x : JSS.Proper.Mark (Fin m) (JSS.Moving.ratios a)) :
    (Role.ofMark x : Role a m).toMark = x := by rcases x with _ | _ | ⟨_,_⟩ <;> rfl
theorem ofMark_toMark (x : Role a m) : Role.ofMark x.toMark = x := by cases x <;> rfl

/-- The patterns of the statement are those of the proof modules. -/
def patternEquiv (a : ι → F) (m k : ℕ) : Pattern a m k ≃ JSS.Proper.PatternSet a m k where
  toFun p := ⟨fun i => (p.role i).toMark, JSS.Proper.mem_patterns.mpr ⟨⟨fun i h => (h (mem_univ i)).elim,
    fun i r g h => by
      have h1 : p.role i = .copy r g := (ofMark_toMark (p.role i)).symm.trans (congrArg Role.ofMark h)
      obtain ⟨h2,h3⟩ := p.anchor i r g h1
      exact ⟨mem_univ _,h2,congrArg Role.toMark h3⟩⟩, by
      refine Eq.trans ?_ p.loss
      congr 1
      ext i
      rw [JSS.Proper.mem_marked]
      simp only [mem_filter,mem_univ,true_and]
      cases p.role i <;> simp [Role.toMark]⟩⟩
  invFun f := ⟨fun i => Role.ofMark (f.val i), fun i r g h => by
      have h1 : f.val i = some (some (r,g)) := (toMark_ofMark (f.val i)).symm.trans (congrArg Role.toMark h)
      obtain ⟨_,h2,h3⟩ := (JSS.Proper.mem_patterns.mp f.property).1.2 i r g h1
      exact ⟨h2,congrArg Role.ofMark h3⟩, by
      refine Eq.trans ?_ (JSS.Proper.mem_patterns.mp f.property).2
      congr 1
      ext i
      rw [JSS.Proper.mem_marked]
      simp only [mem_filter,mem_univ,true_and]
      rcases f.val i with _ | _ | ⟨_,_⟩ <;> simp [Role.ofMark]⟩
  left_inv p := by
    rcases p with ⟨r,_,_⟩
    simp only [ofMark_toMark]
  right_inv f := Subtype.ext (funext fun i => toMark_ofMark (f.val i))

theorem holds_iff (p : Pattern a m k) (X : Matrix (Fin m) (Fin n) ι) :
    p.Holds X ↔ JSS.Proper.Hit (patternEquiv a m k p).val X := by
  unfold Pattern.Holds JSS.Proper.Hit JSS.Proper.Sat
  rw [forall_comm]
  refine forall_congr' fun j => forall_congr' fun i => ?_
  change _ ↔ ((p.role i).toMark = some none → _) ∧ ∀ r g, (p.role i).toMark = some (some (r,g)) → _
  cases p.role i with
  | free => simp [Role.toMark]
  | zero => simp [Role.toMark]
  | copy r g =>
    simp only [Role.toMark,Option.some.injEq,reduceCtorEq,false_implies,true_and,Prod.mk.injEq]
    constructor
    · intro h _ _ e; cases e; exact h
    · intro h; exact h r g rfl

theorem partners_eq (w : ι → ℝ) (p : Pattern a m k) (i : Fin m) (x : F) :
    p.partners w i x = JSS.Proper.partners a w (JSS.Proper.copies (patternEquiv a m k p).val i) x := by
  unfold Pattern.partners JSS.Proper.partners
  apply prod_congr rfl
  intro l _
  have h0 : (patternEquiv a m k p).val l = (p.role l).toMark := rfl
  unfold JSS.Proper.copies
  rw [h0]
  cases p.role l with
  | free => rfl
  | zero => rfl
  | copy r g =>
    simp only [Role.toMark]
    split <;> rfl

theorem fill_eq (w : ι → ℝ) (p : Pattern a m k) (X : Matrix (Fin m) (Fin n) ι) :
    p.fill w X = JSS.Proper.fill a w (patternEquiv a m k p).val X := by
  unfold Pattern.fill JSS.Proper.fill
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have h0 : (patternEquiv a m k p).val i = (p.role i).toMark := rfl
  unfold Pattern.entry JSS.Proper.entry
  rw [h0]
  cases p.role i with
  | free =>
    simp only [Role.toMark,partners_eq]
    rfl
  | zero => rfl
  | copy r g => rfl

theorem rowSample_eq (w : ι → ℝ) (X : Matrix (Fin m) (Fin n) ι) :
    rowSample a w k X = JSS.Proper.sampleRows a w k X := by
  have h (p : Pattern a m k) : prob w (fun Y : Matrix (Fin m) (Fin n) ι => p.Holds Y) =
      JSS.Sparse.mass w (fun Y : Matrix (Fin m) (Fin n) ι =>
        JSS.Proper.Hit (patternEquiv a m k p).val Y) := by
    unfold prob
    simp_rw [holds_iff]
    rfl
  unfold rowSample JSS.Proper.sampleRows
  rw [← (patternEquiv a m k).sum_comp (fun f => JSS.Sparse.mass w (fun Y : Matrix (Fin m) (Fin n) ι =>
        JSS.Proper.Hit f.val Y))]
  apply Fintype.sum_equiv (patternEquiv a m k)
  intro p
  simp_rw [h]
  rw [fill_eq]

/-- The experiment samples the law given each of the four events up to an exponentially small distance. The
constants are the same for all laws with largest weight at most `1 - η`, and for all numbers of rows between `k` and
`n`. -/
theorem sampling [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (k : ℕ) (hk : 1 ≤ k)
    (η : ℝ) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ laws ι η,
      (∀ m : ℕ, k < m → m < n →
        distance (given w fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank ≤ m - k) (rowSample a w k) ≤
          C * Real.exp (-γ * n) ∧
        distance (given w fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank = m - k) (rowSample a w k) ≤
          C * Real.exp (-γ * n)) ∧
      distance (given w fun X : Matrix (Fin n) (Fin n) ι =>
        (X.map a).rank ≤ n - k ∧ VanishingMinor k (X.map a)) (squareSample a w k) ≤ C * Real.exp (-γ * n) ∧
      distance (given w fun X : Matrix (Fin n) (Fin n) ι =>
        (X.map a).rank = n - k ∧ VanishingMinor k (X.map a)) (squareSample a w k) ≤ C * Real.exp (-γ * n) := by
  obtain ⟨γ,hγ,h⟩ := JSS.Proper.uniform_good (k := k) a ha hk hη
  obtain ⟨n₀,h⟩ := Filter.eventually_atTop.mp h
  refine ⟨γ,hγ,1,max n₀ (k+1),fun n hn w hw => ?_⟩
  have g := h n ((le_max_left _ _).trans hn) w hw
  have hkn : k < n := (le_max_right _ _).trans hn
  have hM : 0 < JSS.Exact.base a w k ^ n := pow_pos (JSS.Moving.Law.base_pos hw.1 a k) n
  have lower (m : ℕ) (hm : k < m) : JSS.Exact.base a w k ^ n ≤ JSS.Proper.expected a w k m n :=
    JSS.Proper.expected_lower ha hw.1.1 hw.1.2 hk hm n
  have fin {s B : ℝ} (hs : s ≤ JSS.Exact.base a w k ^ n * Real.exp (-γ * n))
      (hB : JSS.Exact.base a w k ^ n ≤ B) : s / B ≤ 1 * Real.exp (-γ * n) := by
    rw [one_mul,div_le_iff₀ (hM.trans_le hB),mul_comm (Real.exp _)]
    exact hs.trans (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)
  have row {m : ℕ} (hm : k < m) (E E' : Matrix (Fin m) (Fin n) ι → Prop) (hE : ∀ X, E X ↔ E' X)
      (hs : JSS.Proper.spread (JSS.Sparse.weight w) (JSS.Proper.rowTally a k) E' ≤
        JSS.Exact.base a w k ^ n * Real.exp (-γ * n)) :
      distance (given w E) (rowSample a w k) ≤ 1 * Real.exp (-γ * n) := by
    have e : E = E' := funext fun X => propext (hE X)
    subst e
    refine le_trans ?_ (fin hs (lower m hm))
    refine le_trans (le_of_eq ?_) (JSS.Proper.distance_le (JSS.Proper.weight_nonneg hw.1.1)
      (hM.trans_le (lower m hm)) (JSS.Proper.rowTally_mean hw.1.2 a k m n))
    unfold distance given
    simp_rw [rowSample_eq,JSS.Proper.sampleRows_eq hw.1.1 hw.1.2 ha]
    rfl
  have square (E E' : Matrix (Fin n) (Fin n) ι → Prop) (hE : ∀ X, E X ↔ E' X)
      (hs : JSS.Proper.spread (JSS.Sparse.weight w) (JSS.Proper.bothTally a k) E' ≤
        JSS.Exact.base a w k ^ n * Real.exp (-γ * n)) :
      distance (given w E) (squareSample a w k) ≤ 1 * Real.exp (-γ * n) := by
    have e : E = E' := funext fun X => propext (hE X)
    subst e
    have h2 : JSS.Exact.base a w k ^ n ≤ 2 * JSS.Proper.expected a w k n n := by
      have := lower n hkn
      linarith
    refine le_trans ?_ (fin hs h2)
    refine le_trans (le_of_eq ?_) (JSS.Proper.distance_le (JSS.Proper.weight_nonneg hw.1.1)
      (hM.trans_le h2) (JSS.Proper.bothTally_mean hw.1.2 a k n))
    unfold distance given squareSample
    simp_rw [rowSample_eq,JSS.Proper.sampleSquare_eq hw.1.1 hw.1.2 ha]
    rfl
  refine ⟨fun m hkm hmn => ⟨row hkm _ _ (fun X => by omega) (g.rect_tail m hmn),
    row hkm _ _ (fun X => by omega) (g.rect_exact m hmn)⟩,
    square _ _ (fun X => and_congr (by omega) Iff.rfl) g.square_tail,
    square _ _ (fun X => and_congr (by omega) Iff.rfl) g.square_exact⟩

end FiniteMath.Verification.LawSampling
