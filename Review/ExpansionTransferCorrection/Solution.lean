module

public import Review.ExpansionProof.TransferCorrection
public import Review.ExpansionProof.ConverseSign

@[expose] public section

/-!
# Fair-sign corrections at every fixed defect

An (n-j) by n matrix has m = n-j rows. The polynomial identity holds for
every admissible d,j. Above the natural cutoff, d+j>2, the error has a
strict exponential gap. The last two targets give the inverse-power
estimate and leading limit for all admissible pairs under the two
external hypotheses below.
-/

noncomputable section
namespace FiniteMath.Boundary.Verification

open Filter Module Finset Asymptotics Topology
open scoped Classical

namespace TransferCorrection

/-- V is the allowed space, the orthogonal complement of the relation
space. Thus the defect is the codimension of V. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k : ℕ}

def signs (x : Fin m → Bool) : Fin m → ℝ :=
  fun i => if x i then 1 else -1

/-- Each subspace spanned by a subset of a grid occurs once. -/
def spans {α : Type} [Fintype α] (grid : α → Fin m → ℝ) : Finset (Space m) :=
  univ.powerset.image fun S : Finset α => Submodule.span ℝ (grid '' (S : Set α))

def fair (V : Space m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun x => signs x ∈ V).card : ℝ) / 2^m

def cutoff (d : ℕ) : ℝ := (1/2:ℝ)^(d+1)

def c (j : ℕ) : ℝ := if j = 0 then 2 else 1

def strict (m d : ℕ) : Finset (Space m) :=
  (spans signs).filter fun V => finrank ℝ V + d = m ∧ cutoff d < fair V

def blockSize (block : Fin m → Fin k) (j : Fin k) : ℕ :=
  (univ.filter fun i => block i = j).card

/-- Count rectangular sign matrices by real rank. -/
def rankProbability (m n : ℕ) (P : ℕ → Prop) : ℝ :=
  (((univ : Finset (Fin m → Fin n → Bool)).filter fun x =>
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if x i j then 1 else -1
    P A.rank).card : ℝ) / 2^(m*n)

/-- Subtract the contributions with fair mass strictly above the cutoff. -/
def tail (d j n : ℕ) : ℝ :=
  let m := n-j
  rankProbability m n (fun t => t+d ≤ m) - c j * ∑ V ∈ strict m d, fair V ^ n

def point (d j n : ℕ) : ℝ :=
  let m := n-j
  rankProbability m n (fun t => t+d = m) - c j * ∑ V ∈ strict m d, fair V ^ n

/-- A partition is encoded by the map to the least element of each block. -/
def weightedStirling (m k : ℕ) : ℕ :=
  ∑ P ∈ (univ : Finset (Fin m → Fin m)).filter (fun P =>
    (∀ i, P i ≤ i) ∧ (∀ i, P (P i) = P i) ∧ (univ.image P).card = k),
    ∏ i ∈ univ.image P, (2 ^ blockSize P i - 1)

def signedCopies (t m : ℕ) : ℕ :=
  if t ≤ m then 2^t * Nat.stirlingSecond m (m-t) else 0

def incidences (d m : ℕ) : ℕ :=
  if d+1 ≤ m then
    2^d * (weightedStirling m (m-(d+1)) - Nat.stirlingSecond m (m-(d+1)))
  else 0

/-- Each row specifies core defect, active labels and signed count. -/
def lifts (m d : ℕ) : ℕ :=
  let rows : List (ℕ × ℕ × ℕ) :=
    [(1,5,80), (2,6,1440), (3,7,13440), (4,8,26880), (2,8,26880), (3,8,161280)]
  (rows.map fun (a, s, u) =>
    if a ≤ d then 2^(d-a) * Nat.stirlingSecond m (m-d+a) *
      ((m-d+a).choose s * u) else 0).sum

def coefficient (d j m : ℕ) (e : ℝ) : ℝ :=
  c j * ((lifts m d : ℝ) - incidences d m + e * signedCopies (d+1) m) +
    if j = 1 then (2:ℝ)^(d+1) * signedCopies (d+1) (m+1) else 0

def exponent (d : ℕ) : ℕ := if d = 1 then 5 else 2*d+4

def leading (d j : ℕ) : ℝ := 2 * c j / (3 * ((d-2).factorial:ℝ))

/-! ## External hypotheses for the inverse-power estimate and leading limit -/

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

end TransferCorrection

open TransferCorrection

namespace TransferCorrection

open Expansion

variable {m : ℕ}

private theorem spans_iff {α : Type} [Fintype α] (grid : α → Fin m → ℝ) (V : Space m) :
    V ∈ spans grid ↔ Submodule.span ℝ (grid '' {y | grid y ∈ V}) = V := by
  rw [spans, mem_image]
  constructor
  · rintro ⟨S, -, hs⟩
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    · refine hs.ge.trans (Submodule.span_mono (Set.image_mono ?_))
      intro y hy
      exact hs.le (Submodule.subset_span ⟨y, hy, rfl⟩)
  · intro h
    refine ⟨univ.filter (fun y => grid y ∈ V), mem_powerset.mpr (subset_univ _), ?_⟩
    simpa only [coe_filter, mem_univ, true_and] using h

private theorem sign_pool (m : ℕ) : spans (signs (m := m)) = Correction.pool false m := by
  ext V
  have h : {x | signs x ∈ V} = (Core.accepted V : Set (Fin m → Bool)) := by
    ext x
    exact Core.mem_accepted.symm
  rw [spans_iff, Correction.mem_sign_pool, h]
  rfl

private theorem strict_eq (m d : ℕ) : strict m d = Correction.strict m d := by
  rw [strict, sign_pool]
  rfl

private theorem probability_eq (m n : ℕ) (P : ℕ → Prop) :
    rankProbability m n P =
      prob 0 (pos 0 0) (neg 0 0) (fun x : Sample m n => P (realMat x).rank) := by
  rw [show pos 0 0 = 1/2 by norm_num [pos], show neg 0 0 = 1/2 by norm_num [neg],
    prob_fair_eq_card]
  simp only [realMat_signSample]
  rfl

private theorem tail_eq (d j n : ℕ) : tail d j n = Correction.tailR d j n 0 0 := by
  simp only [tail, probability_eq, strict_eq, Correction.tailR, Correction.strictTerms,
    Correction.power_fair]
  rfl

private theorem point_eq (d j n : ℕ) : point d j n = Correction.pointR d j n 0 0 := by
  simp only [point, probability_eq, strict_eq, Correction.pointR, Correction.strictTerms,
    Correction.power_fair]
  rfl

private theorem lifts_eq (m d : ℕ) : lifts m d = Lift.sixRows m d := by
  simp only [lifts, List.map, List.sum_cons, List.sum_nil, Lift.sixRows, Lift.term,
    add_zero, add_assoc]

private theorem coefficient_eq (d j m : ℕ) (e : ℝ) :
    coefficient d j m e = Correction.polynomial d j m e := by
  rw [coefficient, lifts_eq]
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

end TransferCorrection

/-- The same degree and leading coefficient apply to both e = 1 (tail)
and e = 0 (point). This finite polynomial identity requires neither
external input. -/
theorem transfer_correction_coefficient :
    ∀ d j : ℕ, 0 < d → 2 ≤ d+j → ∀ e : ℝ, ∃ P : Polynomial ℝ,
      (∀ m : ℕ, P.eval (m:ℝ) = coefficient d j m e) ∧
      P.natDegree = exponent d ∧ P.leadingCoeff = leading d j := by
  intro d j hd _ e
  refine ⟨Expansion.Correction.Poly.P d j e, ?_, Expansion.Correction.Poly.degree_lead hd j e⟩
  intro m
  rw [TransferCorrection.coefficient_eq, Expansion.Correction.Poly.eval_P]

#print axioms transfer_correction_coefficient

/-- Above the natural cutoff, the relaxed square bound suffices to
obtain a strict exponential gap with no covering or span hypothesis. -/
theorem transfer_correction_interior :
    ∀ d j : ℕ, 0 < d → 2 < d+j →
      ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop,
        |tail d j n - cutoff d ^ n * coefficient d j (n-j) 1| ≤ θ^n ∧
        |point d j n - cutoff d ^ n * coefficient d j (n-j) 0| ≤ θ^n := by
  intro d j hd hj
  simp only [TransferCorrection.tail_eq, TransferCorrection.point_eq,
    TransferCorrection.coefficient_eq]
  exact Converse.interior_fair hd hj

#print axioms transfer_correction_interior

/-- Conditional fair-sign expansion for every fixed admissible d,j.
The two stated external hypotheses give every inverse-power order
at the cutoff, including (d,j) = (1,1) and (2,0). -/
theorem transfer_correction_polynomial :
    HSWCover → XieSpan → ∀ d j : ℕ, 0 < d → 2 ≤ d+j → ∀ A : ℝ,
      let rate := fun n : ℕ => (n:ℝ)^(-A) * cutoff d ^ n
      ((fun n => tail d j n - cutoff d ^ n * coefficient d j (n-j) 1) =O[atTop] rate) ∧
      ((fun n => point d j n - cutoff d ^ n * coefficient d j (n-j) 0) =O[atTop] rate) := by
  intro hH hX d j hd hj A
  simp only [TransferCorrection.tail_eq, TransferCorrection.point_eq,
    TransferCorrection.coefficient_eq]
  exact Converse.corrected_polynomial (TransferCorrection.hsw hH) hX hd hj A

#print axioms transfer_correction_polynomial

/-- The leading limit after strict terms are removed, using the same
two external hypotheses. -/
theorem transfer_correction_limit :
    HSWCover → XieSpan → ∀ d j : ℕ, 0 < d → 2 ≤ d+j →
      Tendsto (fun n : ℕ => tail d j n / ((n:ℝ)^exponent d * cutoff d^n))
        atTop (𝓝 (leading d j)) ∧
      Tendsto (fun n : ℕ => point d j n / ((n:ℝ)^exponent d * cutoff d^n))
        atTop (𝓝 (leading d j)) := by
  intro hH hX d j hd hj
  simp only [TransferCorrection.tail_eq, TransferCorrection.point_eq]
  exact Converse.corrected_limit (TransferCorrection.hsw hH) hX hd hj

#print axioms transfer_correction_limit

end FiniteMath.Boundary.Verification
end
