module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Review.LawSquareProof.Uniform

@[expose] public section

/-! Paper 2, §22. Unrestricted squares at every fixed corank at least two.
The sum and experiment use the same definitions as LawProper and LawSampling. -/

noncomputable section
namespace FiniteMath.Verification.LawSquare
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

/-- The number `D_j(g)`, the probability that `j` letters are the multiples by `g` of one further letter. -/
def D (a : ι → F) (w : ι → ℝ) {j : ℕ} (g : Fin j → ratios a) : ℝ :=
  ∑ x, w x * ∏ i, mass a w ((g i : F) * a x)

/-- The number `W_j` for rows of length `n`. -/
def W (a : ι → F) (w : ι → ℝ) (n j : ℕ) : ℝ := ∑ g : Fin j → ratios a, D a w g ^ n

/-- The number `Z`, the probability that a row of length `n` vanishes. -/
def Z (a : ι → F) (w : ι → ℝ) (n : ℕ) : ℝ := mass a w 0 ^ n

/-- The number `B_k(m,n)`. The sum runs over the numbers `z` of zero rows and `l j` of blocks of size `j+2`, where
`j` runs from `0` to `k-1`, with total loss `k`. The size of a block is one more than its loss, which is `j+1`
here. -/
def B (a : ι → F) (w : ι → ℝ) (k m n : ℕ) : ℝ :=
  ∑ z ∈ range (k+1), ∑ l ∈ Fintype.piFinset (fun _ : Fin k => range (k+1)),
    if z + ∑ j, (j.val+1) * l j = k then
      (m.descFactorial (z + ∑ j, (j.val+2) * l j) : ℝ) /
        (z.factorial * ∏ j, (((j.val+2).factorial : ℝ) ^ l j * (l j).factorial)) *
        Z a w n ^ z * ∏ j, W a w n (j.val+1) ^ l j
    else 0

/-- The number `M_k`. -/
def M (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ := max (mass a w 0 ^ k) (∑ i, w i ^ (k+1))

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
    simp only [Role.toMark,Option.some.injEq,reduceCtorEq,false_implies,true_and]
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


open JSS.Proper.SquareProof

theorem prob_of_both (a : ι → F) (k n : ℕ) (hkn : k < n) (w : ι → ℝ)
    (hw : JSS.Moving.Law w) {e : ℝ} (g : Both a w k n e) :
    |prob w (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank ≤ n - k) - 2 * B a w k n n| ≤ e ∧
    |prob w (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank = n - k) - 2 * B a w k n n| ≤ e := by
  have hB : B a w k n n = JSS.Proper.expected a w k n n :=
    (JSS.Proper.expected_explicit a w k n n).symm
  have key (E E' : Matrix (Fin n) (Fin n) ι → Prop) (h : ∀ X, E X ↔ E' X)
      (hs : JSS.Proper.spread (JSS.Sparse.weight w) (JSS.Proper.bothTally a k) E' ≤ e) :
      |prob w E - 2 * B a w k n n| ≤ e := by
    rw [hB,show E = E' from funext fun X => propext (h X)]
    exact (JSS.Proper.square_abs hw.1 hw.2 _).trans hs
  exact ⟨key _ _ (fun X => by omega) g.1,key _ _ (fun X => by omega) g.2⟩

theorem sample_of_both (a : ι → F) (ha : Function.Injective a) (k n : ℕ) (hk : 1 ≤ k)
    (hkn : k < n) (w : ι → ℝ) (hw : JSS.Moving.Law w) {e : ℝ} (he : 0 ≤ e)
    (g : Both a w k n (2 * (JSS.Exact.base a w k ^ n * e))) :
    distance (given w fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank ≤ n - k)
      (squareSample a w k) ≤ e ∧
    distance (given w fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank = n - k)
      (squareSample a w k) ≤ e := by
  have hM : 0 < JSS.Exact.base a w k ^ n := pow_pos (hw.base_pos a k) n
  have lower : JSS.Exact.base a w k ^ n ≤ JSS.Proper.expected a w k n n := JSS.Proper.expected_lower ha hw.1 hw.2 hk hkn n
  have hB : 0 < 2 * JSS.Proper.expected a w k n n := by linarith
  have key (E E' : Matrix (Fin n) (Fin n) ι → Prop) (h : ∀ X, E X ↔ E' X)
      (hs : JSS.Proper.spread (JSS.Sparse.weight w) (JSS.Proper.bothTally a k) E' ≤
          2 * (JSS.Exact.base a w k ^ n * e)) :
      distance (given w E) (squareSample a w k) ≤ e := by
    rw [show E = E' from funext fun X => propext (h X)]
    refine le_trans (le_trans (le_of_eq ?_) (JSS.Proper.distance_le (E := E')
      (JSS.Proper.weight_nonneg hw.1) hB (JSS.Proper.bothTally_mean hw.2 a k n))) ?_
    · unfold distance given squareSample
      simp_rw [rowSample_eq,JSS.Proper.sampleSquare_eq hw.1 hw.2 ha]
      rfl
    · rw [div_le_iff₀ hB,mul_comm e,mul_assoc]
      exact hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lower he) (by norm_num))
  exact ⟨key _ _ (fun X => by omega) g.1,key _ _ (fun X => by omega) g.2⟩

/-- Both rank probabilities on unrestricted squares, uniformly in the weights. -/
theorem leading_squares [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (k : ℕ) (hk : 2 ≤ k)
    (η : ℝ) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ laws ι η,
      |prob w (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank ≤ n - k) - 2 * B a w k n n| ≤
        C * (M a w k ^ n * Real.exp (-γ * n)) ∧
      |prob w (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank = n - k) - 2 * B a w k n n| ≤
        C * (M a w k ^ n * Real.exp (-γ * n)) := by
  obtain ⟨γ,hγ,h⟩ := uniform_many ha hk hη
  obtain ⟨N,h⟩ := Filter.eventually_atTop.mp h
  refine ⟨γ,hγ,2,max N (k+1),fun n hn w hw => ?_⟩
  exact prob_of_both a k n (by omega) w hw.1 (h n (by omega) w hw)

/-- Total variation error of the fair row/column mixture on unrestricted squares. -/
theorem sampling_squares [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a) (k : ℕ) (hk : 2 ≤ k)
    (η : ℝ) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w ∈ laws ι η,
      distance (given w fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank ≤ n - k)
        (squareSample a w k) ≤ C * Real.exp (-γ * n) ∧
      distance (given w fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank = n - k)
        (squareSample a w k) ≤ C * Real.exp (-γ * n) := by
  obtain ⟨γ,hγ,h⟩ := uniform_many ha hk hη
  obtain ⟨N,h⟩ := Filter.eventually_atTop.mp h
  refine ⟨γ,hγ,1,max N (k+1),fun n hn w hw => ?_⟩
  rw [one_mul]
  exact sample_of_both a ha k n (by omega) (by omega) w hw.1 (Real.exp_pos _).le (h n (by omega) w hw)

end FiniteMath.Verification.LawSquare
