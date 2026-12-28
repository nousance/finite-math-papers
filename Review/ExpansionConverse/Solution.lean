module

public import Review.ExpansionProof.ConverseSequence
public import Review.ExpansionProof.ConverseConditional
public import Review.ExpansionProof.ConverseSign

@[expose] public section

/-!
# Section 15, two-way transfer and a conditional estimate at the cutoff

The first two targets are unconditional equivalences. The last two use
the stated parts of the HSW covering lemma and Xie's random-span bound.
All probabilities, ranks, coefficients and external inputs are defined below.
-/

noncomputable section
namespace FiniteMath.Boundary.Verification

open Filter Module Finset Asymptotics Topology
open scoped Classical

namespace Transfer

/-- An allowed column space V is the orthogonal complement of the
relation space H. Thus the defect is the codimension of V. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

/-- Set D to true for the ternary grid and false for the sign grid.
Closure requires the accepted grid points to span V. The mass cutoff
uses fair signs, including when D is true. -/
def Admissible (D : Bool) (B : ℝ) (k : ℕ) (V : Space m) : Prop :=
  Submodule.span ℝ {x : Fin m → ℝ | x ∈ V ∧
    ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} = V ∧
  finrank ℝ V + k ≤ m ∧
  B ≤ (((univ : Finset (Fin m → Bool)).filter fun y =>
    (fun i => if y i then (1:ℝ) else -1) ∈ V).card : ℝ) / 2^m

/-- Every admissible space occurs once. Summing the weights over all
superspaces, including V itself, is the recursion for its coefficient. -/
def WeightedList (D : Bool) (B : ℝ) (k : ℕ) (L : Finset (Space m)) (w : Space m → ℝ) : Prop :=
  (∀ V, V ∈ L ↔ Admissible D B k V) ∧
  ∀ V ∈ L, (∑ U ∈ L with V ≤ U, w U) = 1

/-- Index the three letters by 0, 1 and 2 in the order 0, +1 and −1. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3,
    if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V then ∏ i, entry ρ δ (y i) else 0

/-- Z takes the ambient size, defect, number of trials and entry law.
The enumerations exist independently of the law and every valid choice
gives the same finite sum. -/
def Represents (D : Bool) (B : ℝ) (Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ m k : ℕ,
    (∃ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w) ∧
    ∀ (L : Finset (Space m)) (w : Space m → ℝ), WeightedList D B k L w →
      ∀ (l : ℕ) (ρ δ : ℝ), Z m k l ρ δ = ∑ V ∈ L, w V * mass ρ δ V ^ l

def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => ![(0:ℝ),1,-1] (x j i)
    if P A.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

def separated {n : ℕ} (v : Fin n → Fin n → ℤ) : Prop :=
  (∀ i, v i ≠ 0) ∧ ∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j

/-- Singularity with no zero, equal or opposite lines on either side. -/
def square (n : ℕ) (ρ δ : ℝ) : ℝ :=
  ∑ x : Fin n → Fin n → Fin 3,
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ![(0:ℤ),1,-1] (x j i)
    if (A.map (Int.castRingHom ℝ)).rank < n ∧ separated A.col ∧ separated A.row
    then ∏ j, ∏ i, entry ρ δ (x j i) else 0

def upperBase (f : ℕ → ℝ) : ℝ :=
  limsup (fun n : ℕ => (f n)^((n:ℝ)⁻¹)) atTop

/-- Boolean counting version of the pair-free singular square probability.
A pair that is neither equal nor opposite must agree in some coordinate
and disagree in another. -/
def signSquare (n : ℕ) : ℝ :=
  (((univ : Finset (Fin n → Fin n → Bool)).filter fun y =>
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if y i j then 1 else -1
    A.rank < n ∧
      (∀ j k : Fin n, j ≠ k → (∃ i, y i j ≠ y i k) ∧ (∃ i, y i j = y i k)) ∧
      (∀ i k : Fin n, i ≠ k → (∃ j, y i j ≠ y k j) ∧ (∃ j, y i j = y k j))).card : ℝ) /
      2^(n*n)

/-- Every Boolean array is one equally likely sign matrix. All ranks are real. -/
def signProbability (n : ℕ) (P : ℕ → Prop) : ℝ :=
  (((univ : Finset (Fin n → Fin n → Bool)).filter fun x =>
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
    P A.rank).card : ℝ) / 2^(n*n)

def largerTerms (n : ℕ) : ℝ :=
  (24 * (n.choose 4 : ℝ) + 8 * n.choose 3) * (1/4)^n +
  (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * (3/16)^n +
  (3584 * (n.choose 8 : ℝ) + 2688 * n.choose 7 + 960 * n.choose 6) * (5/32)^n +
  (4480 * (n.choose 8 : ℝ) + 8960 * n.choose 7) * (9/64)^n +
  (23040 * (n.choose 10 : ℝ) + 18432 * n.choose 9) * (35/256)^n

def tailCoefficient (n : ℕ) : ℝ :=
  53760 * (n.choose 8 : ℝ) + 6720 * n.choose 7 + 4800 * n.choose 6 -
    1440 * n.choose 5 - 96 * n.choose 4

def pointCoefficient (n : ℕ) : ℝ :=
  53760 * (n.choose 8 : ℝ) + 6720 * n.choose 7 + 4560 * n.choose 6 -
    1600 * n.choose 5 - 112 * n.choose 4

def tailRemainder (n : ℕ) : ℝ :=
  signProbability n (fun r => r+2 ≤ n) - (largerTerms n + tailCoefficient n * (1/8)^n)

def pointRemainder (n : ℕ) : ℝ :=
  signProbability n (fun r => r+2 = n) - (largerTerms n + pointCoefficient n * (1/8)^n)

/-! ## External inputs for the polynomial remainder only -/

def incompressible {n : ℕ} (α ν : ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ i, x i ^ 2) = 1 ∧ ∀ y : Fin n → ℝ,
    ((univ.filter (fun i => y i ≠ 0)).card : ℝ) ≤ α * n →
      ν < Real.sqrt (∑ i, (x i - y i)^2)

/-- Maximum interval probability under n independent fair signs. -/
def concentration {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ⨆ z : ℝ, (((univ : Finset (Fin n → Bool)).filter fun b =>
    |(∑ i, (if b i then (1:ℝ) else -1) * x i) - z| ≤ t).card : ℝ) / 2^n

def threshold {n : ℕ} (x : Fin n → ℝ) (L : ℝ) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ t ≤ 1 ∧ L * t < concentration x t}

/-- External input from Hu, Song and Wu, Lemma 5.3, specialized to
degree two. Only the threshold cap, center count and coordinate
approximation are used. L and C must be fixed before the saving M. -/
def HSWCover : Prop :=
  ∀ α ν : ℝ, 0 < α → α ≤ 1/4 → 0 < ν → ν ≤ 1/2 →
  ∃ L C : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ M : ℝ, 1 ≤ M →
    ∀ᶠ n : ℕ in atTop,
      (∀ x : Fin n → ℝ, incompressible α ν x → threshold x L ≤ ν / Real.sqrt n) ∧
      ∀ T : ℝ, 0 < T → T ≤ ν/4 →
        ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ) ≤ 2^n / ((n:ℝ)+1)^2 →
        ∃ Y : Finset (Fin n → ℤ),
          (Y.card : ℝ) ≤ Real.exp (-(M * n)) * (C * ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ)) ^ n ∧
          ∀ x : Fin n → ℝ, incompressible α ν x →
            T/2 < threshold x L → threshold x L ≤ T →
            ∃ y ∈ Y, ∀ i, |(y i : ℝ) - Real.sqrt n / threshold x L * x i| ≤ 1

/-- External input from Xie, Theorem 3 and Remark 4. For n−1 independent
uniform sign rows, the probability of any additional sign vector in the
real row span is bounded at every prescribed inverse-power order. -/
def XieSpan : Prop :=
  ∀ H : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^H *
      ((((univ : Finset (Fin (n-1) → Fin n → Bool)).filter fun x =>
        let A : Matrix (Fin (n-1)) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
        ∃ v : Fin n → ℝ, (∀ j, v j = 1 ∨ v j = -1) ∧
          v ∈ Submodule.span ℝ (Set.range A.row) ∧
          ∀ i, v ≠ A.row i ∧ v ≠ -A.row i).card : ℝ) / 2^((n-1)*n)) ≤ C

end Transfer

open Transfer

namespace Transfer

open Expansion

variable {D : Bool} {B : ℝ} {m k : ℕ} {L : Finset (Space m)} {α : Space m → ℝ}

private theorem letter_eq (i : Fin 3) : ![(0:ℝ),1,-1] i = (letter i : ℝ) := by
  fin_cases i <;> norm_num [letter]

private theorem admissible_iff (V : Space m) : Admissible D B k V ↔ listed D B k V := by
  have he : {x : Fin m → ℝ | x ∈ V ∧ ∀ i, x i = 1 ∨ x i = -1 ∨ (D = true ∧ x i = 0)} =
      wordVec '' {y : Word m | grid D y ∧ wordVec y ∈ V} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have hh (i : Fin m) : ∃ a : Fin 3, (D = true ∨ a ≠ 0) ∧ (letter a : ℝ) = x i := by
        rcases h i with hi | hi | ⟨hd, hi⟩
        · exact ⟨1, Or.inr (by decide), by norm_num [letter, hi]⟩
        · exact ⟨2, Or.inr (by decide), by norm_num [letter, hi]⟩
        · exact ⟨0, Or.inl hd, by norm_num [letter, hi]⟩
      choose y hy hy' using hh
      have he' : wordVec y = x := funext hy'
      refine ⟨y, ⟨?_, he'.symm ▸ hx⟩, he'⟩
      exact or_iff_not_imp_left.mpr fun hd i => (hy i).resolve_left hd
    · rintro ⟨y, ⟨hy, hx⟩, rfl⟩
      refine ⟨hx, fun i => ?_⟩
      have hi : D = true ∨ y i ≠ 0 := hy.imp_right fun h => h i
      unfold wordVec vector
      generalize y i = a at hi ⊢
      fin_cases a <;> norm_num [letter] at hi ⊢
      exact hi
  unfold Admissible
  rw [he]
  rfl

private theorem mass_eq (ρ δ : ℝ) (V : Space m) :
    mass ρ δ V = actual ρ (pos ρ δ) (neg ρ δ) V := by
  refine sum_congr rfl fun y _ => ?_
  have he : (fun i => ![(0:ℝ),1,-1] (y i)) = wordVec y := funext fun i => letter_eq (y i)
  exact ite_congr (congrArg (· ∈ V) he) (fun _ => rfl) (fun _ => rfl)

private theorem probability_eq (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) :
    rankProbability m n ρ δ P =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => P (realMat x).rank) := by
  refine sum_congr rfl fun x _ => ?_
  have he : Matrix.of (fun i j => ![(0:ℝ),1,-1] (x j i)) = realMat x := by
    ext i j
    exact letter_eq (x j i)
  exact ite_congr (congrArg (fun A => P (Matrix.rank A)) he) (fun _ => rfl) (fun _ => rfl)

private theorem mem_image_space (V : Space m) :
    V ∈ (univ : Finset (Witness D B m k)).image space ↔ Admissible D B k V := by
  rw [admissible_iff, mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact space_listed i
  · exact fun h => ⟨OrderDual.toDual ⟨V, h⟩, mem_univ _, rfl⟩

private theorem reindex (hL : ∀ V, V ∈ L ↔ Admissible D B k V) (f : Space m → ℝ) :
    (∑ V ∈ L, f V) = ∑ i : Witness D B m k, f (space i) := by
  have he : L = (univ : Finset (Witness D B m k)).image space :=
    Finset.ext fun V => (hL V).trans (mem_image_space V).symm
  rw [he, sum_image space_injective.injOn]

private theorem superspaces (hL : ∀ V, V ∈ L ↔ Admissible D B k V)
    (α : Space m → ℝ) (j : Witness D B m k) :
    (∑ U ∈ L with space j ≤ U, α U) =
      ∑ i : Witness D B m k, if i ≤ j then α (space i) else 0 := by
  rw [sum_filter, reindex hL]
  refine sum_congr rfl fun i _ => ?_
  exact ite_congr (propext witness_le_iff.symm) (fun _ => rfl) (fun _ => rfl)

private theorem weights_eq (h : WeightedList D B k L α) :
    (α ∘ space : Witness D B m k → ℝ) = w := by
  apply w_unique
  intro j
  have hj := h.2 (space j) ((h.1 _).mpr ((admissible_iff _).mpr (space_listed j)))
  rw [superspaces h.1 α j] at hj
  rw [eq_sub_iff_add_eq, ← hj, predecessors, sum_filter]
  rw [show (α ∘ space) j = ∑ i : Witness D B m k, if i = j then α (space i) else 0 by simp,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst i
    simp
  · simp [h, lt_iff_le_and_ne]

private theorem represents_Z (D : Bool) (B : ℝ) :
    Represents D B (fun m k l ρ δ => Z D B m k l ρ (pos ρ δ) (neg ρ δ)) := by
  intro m k
  constructor
  · let L := (univ : Finset (Witness D B m k)).image space
    let α : Space m → ℝ := Function.extend (space (D := D) (B := B) (k := k)) w (fun _ => 0)
    have hα (i : Witness D B m k) : α (space i) = w i := space_injective.extend_apply _ _ _
    have hL : ∀ V, V ∈ L ↔ Admissible D B k V := fun V => mem_image_space V
    refine ⟨L, α, hL, ?_⟩
    intro V hV
    obtain ⟨j, _, rfl⟩ := mem_image.mp hV
    rw [superspaces hL α j]
    simp_rw [hα]
    exact w_spec j
  · intro L α h l ρ δ
    rw [reindex h.1]
    refine sum_congr rfl fun i _ => ?_
    have hα : α (space i) = w i := congrFun (weights_eq h) i
    rw [hα, mass_eq]


private theorem square_eq (n : ℕ) (ρ δ : ℝ) : square n ρ δ = Converse.sigma n ρ δ := by
  unfold square Converse.sigma prob
  dsimp only
  refine sum_congr rfl fun x _ => ?_
  have h : ((mat x).map (Int.castRingHom ℝ)).rank < n ↔ ¬full (mat x) := by
    rw [full_iff_real_rank_eq, lt_iff_le_and_ne, and_iff_right (Matrix.rank_le_height _)]
  have he : (((mat x).map (Int.castRingHom ℝ)).rank < n ∧ pairFree x) ↔
      ¬full (mat x) ∧ pairFree x := and_congr_left' h
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (he.mp h₁)).elim
  · exact (h₁ (he.mpr h₂)).elim
  · rfl

private theorem sign_square_base : upperBase signSquare =
    limsup (fun n : ℕ =>
      (prob 0 (1/2) (1/2) (fun x : Sample n n => ¬full (mat x) ∧ pairFree x)) ^ ((n:ℝ)⁻¹))
      atTop := by
  apply limsup_congr
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Converse.sign_square_count hn]
  rfl

private theorem tail_eq :
    tailRemainder = fun n => Sixth.tail n - Sixth.sixTerms n 1 := by
  funext n
  have he : tailCoefficient n = Sixth.sixthCoeff n 1 := by
    unfold tailCoefficient Sixth.sixthCoeff
    ring
  rw [tailRemainder, he, Sixth.tail, Converse.sign_count n (fun r => r+2 ≤ n)]
  rfl

private theorem point_eq :
    pointRemainder = fun n => Sixth.point n - Sixth.sixTerms n 0 := by
  funext n
  have he : pointCoefficient n = Sixth.sixthCoeff n 0 := by
    unfold pointCoefficient Sixth.sixthCoeff
    ring
  rw [pointRemainder, he, Sixth.point, Converse.sign_count n (fun r => r+2 = n)]
  rfl

private theorem threshold_eq {n : ℕ} (x : Fin n → ℝ) (L : ℝ) :
    threshold x L = _root_.RareZero.ternaryThreshold 0 x L := by
  rw [threshold, _root_.RareZero.ternaryThreshold_eq_sSup]
  simp only [Converse.levy_fair_count, concentration]

private theorem inc {n : ℕ} {α ν : ℝ} {x : Fin n → ℝ}
    (h : x ∈ Tikhomirov.Incomp n α ν) : incompressible α ν x := by
  refine ⟨h.1, fun y hy => lt_of_not_ge fun he => ?_⟩
  exact h.2 ⟨h.1, y, hy, he⟩

private theorem hsw (h : HSWCover) : Converse.HSWCover := by
  intro α ν hα hα' hν hν'
  obtain ⟨L, C, hL, hC, hcover⟩ := h α ν hα hα' hν hν'
  refine ⟨L, C, hL, hC, fun M hM => ?_⟩
  filter_upwards [hcover M hM] with n hn
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [← threshold_eq]
    exact hn.1 x (inc hx)
  · intro T hT hT' hN
    obtain ⟨Y, hY, hh⟩ := hn.2 T hT hT' hN
    refine ⟨Y, hY, fun x hx => ?_⟩
    rw [← threshold_eq]
    exact hh x (inc hx)

end Transfer

/-- Either discrepancy has a strict exponential gap exactly when the
pair-free singular square does. The original column count n indexes
both the law and every root, including for the square of side n−b+1. -/
theorem transfer :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ D : Bool,
      let B := (1/2:ℝ)^(a+b-1)
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D B Z ∧
        ∀ ρ δ : ℕ → ℝ, (∀ n, 0 ≤ ρ n) → Tendsto ρ atTop (𝓝 0) →
          BddAbove (Set.range fun n : ℕ => (n:ℝ) * δ n ^ 2) → (D = true ∨ ∀ n, ρ n = 0) →
          let P := fun n => rankProbability (n-b+a) n (ρ n) (δ n)
          let Z₀ := fun n => Z (n-b+a) a n (ρ n) (δ n) + Z n b (n-b+a) (ρ n) (δ n)
          let Z₁ := fun n =>
            Z (n-b+a) (a+1) n (ρ n) (δ n) + Z n (b+1) (n-b+a) (ρ n) (δ n)
          let Δ₀ := fun n => P n (fun r => r ≤ n-b) - Z₀ n
          let Δ₁ := fun n => P n (fun r => r = n-b) - (Z₀ n - Z₁ n)
          let S := upperBase (fun n => square (n-b+1) (ρ n) (δ n))
          (upperBase (fun n => |Δ₀ n|) < B ↔ S < 1/2) ∧
          (upperBase (fun n => |Δ₁ n|) < B ↔ S < 1/2) := by
  intro a b ha hb D
  refine ⟨_, Transfer.represents_Z D ((1/2)^(a+b-1)), ?_⟩
  intro ρ δ hr hρ hδ hD
  dsimp only
  simp only [Transfer.probability_eq, Transfer.square_eq]
  exact Converse.transfer_sequence a b ha hb D ρ δ hr hρ hδ hD

#print axioms transfer

/-- Both six-term corank-two errors separately characterize the fair-sign
pair-free singularity gap. No external hypothesis is used. -/
theorem six_transfer :
    (upperBase (fun n => |tailRemainder n|) < 1/8 ↔ upperBase signSquare < 1/2) ∧
    (upperBase (fun n => |pointRemainder n|) < 1/8 ↔ upperBase signSquare < 1/2) := by
  rw [Transfer.tail_eq, Transfer.point_eq, Transfer.sign_square_base]
  exact Converse.six_transfer

#print axioms six_transfer

/-- Conditional alternative for fair signs. The covering estimate bounds
the cost of an independent row test. The span estimate absorbs the
polynomial losses from the test and from choosing placements. -/
theorem polynomial_errors :
    HSWCover → XieSpan → ∀ a b : ℕ, 0 < a → 0 < b → ∀ D : Bool,
      let B := (1/2:ℝ)^(a+b-1)
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D B Z ∧ ∀ A : ℝ, 0 < A →
        let P := fun n => rankProbability (n-b+a) n 0 0
        let Z₀ := fun n => Z (n-b+a) a n 0 0 + Z n b (n-b+a) 0 0
        let Z₁ := fun n => Z (n-b+a) (a+1) n 0 0 + Z n (b+1) (n-b+a) 0 0
        let rate := fun n : ℕ => (n:ℝ)^(-A) * B^n
        ((fun n => P n (fun r => r ≤ n-b) - Z₀ n) =O[atTop] rate) ∧
        ((fun n => P n (fun r => r = n-b) - (Z₀ n - Z₁ n)) =O[atTop] rate) := by
  intro hH hX a b ha hb D
  refine ⟨_, Transfer.represents_Z D ((1/2)^(a+b-1)), ?_⟩
  intro A _
  dsimp only
  simp only [Transfer.probability_eq, show pos 0 0 = 1/2 by simp [pos],
    show neg 0 0 = 1/2 by simp [neg]]
  simpa only [Expansion.sides, show pos 0 0 = 1/2 by simp [pos],
    show neg 0 0 = 1/2 by simp [neg]] using
    Converse.polynomial_errors (Transfer.hsw hH) hX D ha hb A

#print axioms polynomial_errors

/-- Under the same two hypotheses the numerical six-term errors decay
faster than every fixed inverse power times (1/8)^n. -/
theorem polynomial_six :
    HSWCover → XieSpan → ∀ A : ℝ, 0 < A →
      let rate := fun n : ℕ => (n:ℝ)^(-A) * (1/8)^n
      (tailRemainder =O[atTop] rate) ∧ (pointRemainder =O[atTop] rate) := by
  intro hH hX A _
  rw [Transfer.tail_eq, Transfer.point_eq]
  exact Converse.polynomial_six (Transfer.hsw hH) hX A

#print axioms polynomial_six

end FiniteMath.Boundary.Verification
end
