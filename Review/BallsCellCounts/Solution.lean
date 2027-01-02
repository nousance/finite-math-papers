module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Review.BallsCellsProof.Extra

@[expose] public section

/-! # A Gaussian estimate for constrained word counts

Companion to Paper 8, Rank distance in regular binary matrices, the appendix on word counts under
linear constraints. There are about n independent trials in classes of prescribed sizes. The
outcome of a trial is a cell of its class, with a common law in each class. Integer linear
constraints prescribe some combinations of the numbers of trials in the cells. The joint upper tail
of linear scores of the centered counts divided by sqrt(n) is compared with that of the Gaussian law
on the space of the homogeneous constraints. The numbers of cells and constraints may grow with n:
P bounds the number of cells and n/P bounds the expected counts from below, for any P up to
n^(1/100), and all errors are uniform. For P = n^(o(1)) the thresholds move by n^(-1/2 + o(1)). -/

noncomputable section
namespace FiniteMath.Verification.BallsCellCounts
open Finset
open scoped Classical

open MeasureTheory

variable {J G ι R : Type} [Fintype J] [Fintype G] [Fintype ι] [Fintype R]

/-- The number of trials with outcome i. -/
def count (ω : J → ι) (i : ι) : ℕ := #{j | ω j = i}

/-- The probability of the outcomes ω. The trial j belongs to the class cl j, the cell i to the
class kd i, and q i is the probability of the cell i for one trial of its class. -/
def chance (cl : J → G) (kd : ι → G) (q : ι → ℝ) (ω : J → ι) : ℝ := if ∀ j, kd (ω j) = cl j then ∏ j, q (ω j) else 0

/-- The expected number of trials with outcome i. -/
def mean (cl : J → G) (kd : ι → G) (q : ι → ℝ) (i : ι) : ℝ := (#{j | cl j = kd i} : ℝ) * q i

/-- The probability of an event of the counts, given that the constraints A have the values v. -/
def conditional (cl : J → G) (kd : ι → G) (q : ι → ℝ) (A : R → ι → ℤ) (v : R → ℤ) (E : (ι → ℕ) → Prop) : ℝ :=
  (∑ ω : J → ι with (∀ r, ∑ i, A r i * (count ω i : ℤ) = v r) ∧ E (count ω), chance cl kd q ω) /
    ∑ ω : J → ι with ∀ r, ∑ i, A r i * (count ω i : ℤ) = v r, chance cl kd q ω

/-- The homogeneous constraints: zero total in each class and zero value of each constraint. -/
def slice (kd : ι → G) (A : R → ι → ℤ) : Set (ι → ℝ) :=
  {w | (∀ g, ∑ i with kd i = g, w i = 0) ∧ ∀ r, ∑ i, (A r i : ℝ) * w i = 0}

/-- The centered Gaussian law on the slice: independent normal coordinates of variance M i / n,
conditioned on the homogeneous constraints. (Conditioned on the class totals alone it has the
covariance of the scaled counts.) It has the density exp(- sum of w_i^2 / (2 M_i / n)) up to a
constant, in any linear coordinates e of the slice. -/
def gaussian {f : ℕ} (n : ℝ) (M : ι → ℝ) (e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)) (E : (ι → ℝ) → Prop) : ℝ :=
  (∫⁻ u in {u | E (e u)}, ENNReal.ofReal (Real.exp (-∑ i, e u i ^ 2 / (2 * (M i / n))))).toReal /
    (∫⁻ u, ENNReal.ofReal (Real.exp (-∑ i, e u i ^ 2 / (2 * (M i / n))))).toReal

/-- The assumptions. Each class g has a reference cell ref g. After subtracting the reference
columns the constraint matrix has an identity minor in the columns pv r. -/
structure Setting (n B P : ℝ) (cl : J → G) (kd : ι → G) (ref : G → ι) (q : ι → ℝ) (A : R → ι → ℤ) (v : R → ℤ)
    (pv : R → ι) : Prop where
  ref_class : ∀ g, kd (ref g) = g
  minor : ∀ r r', A r (pv r') - A r (ref (kd (pv r'))) = if r = r' then 1 else 0
  positive : ∀ i, 0 < q i
  total : ∀ g, ∑ i with kd i = g, q i = 1
  trials : |(Fintype.card J : ℝ) - n| ≤ B
  few_cells : (Fintype.card ι : ℝ) ≤ P
  large_means : ∀ i, n / P ≤ mean cl kd q i
  coefficients : ∀ r i, |(A r i : ℝ)| ≤ B
  values : ∀ r, |(v r : ℝ) - ∑ i, (A r i : ℝ) * mean cl kd q i| ≤ B

omit [Fintype G] [Fintype R] in
lemma setting_iff {n B P : ℝ} {cl : J → G} {kd : ι → G} {ref : G → ι} {q : ι → ℝ} {A : R → ι → ℤ} {v : R → ℤ} {pv : R → ι}
    (h : Setting n B P cl kd ref q A v pv) : BallsCell.Setting n B P cl kd ref q A v pv :=
  ⟨⟨h.ref_class, h.minor⟩, h.positive, h.total, h.trials, h.few_cells, h.large_means, h.coefficients, h.values⟩

/-- The slice has linear coordinates. -/
theorem coordinates_exist (kd : ι → G) (A : R → ι → ℤ) :
    ∃ (f : ℕ) (e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)), Function.Injective e ∧ Set.range e = slice kd A := BallsCell.coordinates_exist kd A

/-- The Gaussian law does not depend on the coordinates. -/
theorem coordinates_free {n : ℝ} (hn : 0 < n) (M : ι → ℝ) {kd : ι → G} {A : R → ι → ℤ} {f f' : ℕ}
    {e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)} {e' : (Fin f' → ℝ) →ₗ[ℝ] (ι → ℝ)} (he : Function.Injective e) (he' : Function.Injective e')
    (h : Set.range e = slice kd A) (h' : Set.range e' = slice kd A) {E : (ι → ℝ) → Prop} (hE : MeasurableSet {w | E w}) :
    gaussian n M e E = gaussian n M e' E := BallsCell.gaussian_free hn M he he' (h.trans h'.symm) hE

/-- For a bound B on the coefficients and any fixed D and eps, for all large n and every P between 1
and n^(1/100): the joint upper tail of the scores given the constraints lies between the Gaussian
tails with thresholds shifted by 13 B^2 P^3 / sqrt(n), up to a factor 1 + eps and an additive error
n^(-D). The first event has weak and the second strict inequalities, so both kinds are covered. The
number of scores is arbitrary. -/
theorem cell_counts {B : ℝ} (hB : 1 ≤ B) (D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ P : ℝ, 1 ≤ P → P ≤ (n : ℝ) ^ (1 / 100 : ℝ) →
    ∀ (J G ι R : Type) [Fintype J] [Fintype G] [Fintype ι] [Fintype R] (cl : J → G) (kd : ι → G) (ref : G → ι) (q : ι → ℝ)
      (A : R → ι → ℤ) (v : R → ℤ) (pv : R → ι), Setting n B P cl kd ref q A v pv →
      ∀ (f : ℕ) (e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)), Function.Injective e → Set.range e = slice kd A →
        ∀ (T : Type) [Fintype T] (c : T → ι → ℝ), (∀ a i, |c a i| ≤ B) → ∀ t : T → ℝ,
          conditional cl kd q A v (fun k => ∀ a, t a ≤ ∑ i, c a i * (((k i : ℝ) - mean cl kd q i) / Real.sqrt n)) ≤
              (1 + ε) * gaussian n (mean cl kd q) e (fun w => ∀ a, t a - 13 * B ^ 2 * P ^ 3 / Real.sqrt n < ∑ i, c a i * w i) +
                1 / (n : ℝ) ^ D ∧
          gaussian n (mean cl kd q) e (fun w => ∀ a, t a + 13 * B ^ 2 * P ^ 3 / Real.sqrt n ≤ ∑ i, c a i * w i) ≤
              (1 + ε) * conditional cl kd q A v (fun k => ∀ a, t a < ∑ i, c a i * (((k i : ℝ) - mean cl kd q i) / Real.sqrt n)) +
                1 / (n : ℝ) ^ D := by obtain ⟨n₀, h⟩ := BallsCell.cells hB D hε; exact ⟨n₀, fun n hn P h1 h2 J G ι R _ _ _ _ cl kd ref q A v pv hs => h n hn P h1 h2 J G ι R cl kd ref q A v pv (setting_iff hs)⟩

end FiniteMath.Verification.BallsCellCounts
