module

public import Review.ExpansionProof.Correction
public import Review.ExpansionProof.Finite

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Filter Module Finset Topology
open scoped Classical

namespace CorrectionLists

/-- V is the allowed space, the orthogonal complement of the relation
space. Thus the defect is the codimension of V. -/
abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m k : ℕ}

def signs (x : Fin m → Bool) : Fin m → ℝ :=
  fun i => if x i then 1 else -1

def ternary (y : Fin m → Fin 3) : Fin m → ℝ :=
  fun i => ![(0:ℝ),1,-1] (y i)

/-- Each subspace spanned by a subset of a grid occurs once. -/
def spans {α : Type} [Fintype α] (grid : α → Fin m → ℝ) : Finset (Space m) :=
  univ.powerset.image fun S : Finset α => Submodule.span ℝ (grid '' (S : Set α))

def signSpan (V : Space m) : Space m :=
  Submodule.span ℝ (signs '' {x | signs x ∈ V})

def fair (V : Space m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun x => signs x ∈ V).card : ℝ) / 2^m

def cutoff (d : ℕ) : ℝ := (1/2:ℝ)^(d+1)

def c (j : ℕ) : ℝ := if j = 0 then 2 else 1

def strict (m d : ℕ) : Finset (Space m) :=
  (spans signs).filter fun V => finrank ℝ V + d = m ∧ cutoff d < fair V

def boundary (m d : ℕ) : Finset (Space m) :=
  (spans signs).filter fun V => finrank ℝ V + d = m ∧ fair V = cutoff d

/-- One representative per block, with all other coordinates equal to
that representative up to their chosen signs. -/
def Signed (W : Space m) (block : Fin m → Fin k)
    (rep : Fin k → Fin m) (o : Fin m → Bool) : Prop :=
  (∀ j, block (rep j) = j) ∧ (∀ j, o (rep j) = true) ∧
    ∀ x, x ∈ W ↔ ∀ i, x i = signs o i * x (rep (block i))

def copies (m d : ℕ) : Finset (Space m) :=
  (spans signs).filter fun W =>
    ∃ k : ℕ, k + (d+1) = m ∧ ∃ block rep o, Signed (k := k) W block rep o

/-- Immediate extensions in allowed-space coordinates are predecessors
in relation-space coordinates. Count the sign-spanned ones at each W. -/
def r (W : Space m) : ℕ :=
  ((spans signs).filter fun V => W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1).card

/-- The extra predecessors are spanned on the ternary grid and fail to
be spanned by their signs. Keep this grid even for zero-free laws. -/
def extra (W : Space m) : Finset (Space m) :=
  (spans ternary).filter fun V =>
    W ≤ V ∧ finrank ℝ V = finrank ℝ W + 1 ∧ signSpan V ≠ V

def blockSize (block : Fin m → Fin k) (j : Fin k) : ℕ :=
  (univ.filter fun i => block i = j).card

/-- Entry masses in the order 0, +1, −1. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if ternary y ∈ V then ∏ i, entry ρ δ (y i) else 0

def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => ternary (x j) i
    if P A.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- The strict terms are removed from both probabilities. -/
def tail (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  let m := n-j
  rankProbability m n ρ δ (fun t => t+d ≤ m) -
    c j * ∑ V ∈ strict m d, mass ρ δ V ^ n

def point (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  let m := n-j
  rankProbability m n ρ δ (fun t => t+d = m) -
    c j * ∑ V ∈ strict m d, mass ρ δ V ^ n

/-- All four sums retain the original signs. The opposite copies at
gap one have only m trials. The tail uses e = 1 and the point e = 0. -/
def correction (d j n : ℕ) (ρ δ e : ℝ) : ℝ :=
  let m := n-j
  c j * (∑ V ∈ boundary m d, mass ρ δ V ^ n) +
  (if j = 1 then ∑ W ∈ copies n d, mass ρ δ W ^ m else 0) +
  c j * (∑ W ∈ copies m d, (e - r W) * mass ρ δ W ^ n) +
  c j * (∑ W ∈ copies m d, ∑ V ∈ extra W, (mass ρ δ V ^ n - mass ρ δ W ^ n))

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

end CorrectionLists

open CorrectionLists

namespace CorrectionLists

open Expansion

variable {m k : ℕ}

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

private theorem sign_span_eq (V : Space m) : signSpan V = Core.signSpan V := by
  have h : {x | signs x ∈ V} = (Core.accepted V : Set (Fin m → Bool)) := by
    ext x
    exact Core.mem_accepted.symm
  rw [signSpan, h]
  rfl

private theorem sign_pool (m : ℕ) : spans (signs (m := m)) = Correction.pool false m := by
  ext V
  rw [spans_iff, Correction.mem_sign_pool, ← sign_span_eq]
  rfl

private theorem ternary_eq (y : Fin m → Fin 3) : ternary y = wordVec y := by
  funext i
  unfold ternary wordVec vector
  generalize y i = a
  fin_cases a <;> norm_num [letter]

private theorem ternary_pool (m : ℕ) : spans (ternary (m := m)) = Correction.pool true m := by
  ext V
  rw [spans_iff, Correction.mem_pool, closed, gridSpan,
    show ternary = wordVec (m := m) from funext ternary_eq]
  simp only [grid, true_or, true_and]

private theorem strict_eq (m d : ℕ) : strict m d = Correction.strict m d := by
  rw [strict, sign_pool]
  rfl

private theorem boundary_eq (m d : ℕ) : boundary m d = Correction.spanned m d := by
  rw [boundary, sign_pool]
  rfl

private theorem signed_space {W : Space m} {block : Fin m → Fin k}
    {rep : Fin k → Fin m} {o : Fin m → Bool} (h : Signed W block rep o) :
    ∃ C : Core.SignedCopy m k, C.block = block ∧ C.space = W := by
  let C : Core.SignedCopy m k := ⟨block, rep, o, h.1, h.2.1⟩
  refine ⟨C, rfl, ?_⟩
  ext x
  exact C.mem_iff.trans (h.2.2 x).symm

private theorem copies_eq (m d : ℕ) : copies m d = Correction.copies m d := by
  ext W
  rw [copies, mem_filter, sign_pool, Correction.mem_sign_pool, Correction.mem_copies]
  constructor
  · rintro ⟨-, k, hd, block, rep, o, h⟩
    obtain ⟨C, -, hC⟩ := signed_space h
    exact ⟨k, C, hd, hC⟩
  · rintro ⟨k, C, hd, rfl⟩
    exact ⟨C.span_eq, k, hd, C.block, C.rep, C.orient,
      C.block_rep, C.orient_rep, fun _ => C.mem_iff⟩

private theorem r_eq (W : Space m) : r W = Correction.r W := by
  rw [r, sign_pool]
  rfl

private theorem extra_eq (W : Space m) : extra W = Correction.extra W := by
  ext V
  rw [extra, mem_filter, ternary_pool, sign_span_eq, Correction.mem_extra, Correction.mem_pool]
  tauto

private theorem mass_eq (ρ δ : ℝ) (V : Space m) :
    mass ρ δ V = actual ρ (pos ρ δ) (neg ρ δ) V := by
  refine sum_congr rfl fun y _ => ?_
  rw [ternary_eq]
  rfl

private theorem probability_eq (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) :
    rankProbability m n ρ δ P =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => P (realMat x).rank) := by
  refine sum_congr rfl fun x _ => ?_
  have he : Matrix.of (fun i j => ternary (x j) i) = realMat x := by
    ext i j
    exact congrFun (ternary_eq (x j)) i
  exact ite_congr (congrArg (fun A => P (Matrix.rank A)) he) (fun _ => rfl) (fun _ => rfl)

private theorem tail_eq (d j n : ℕ) (ρ δ : ℝ) :
    tail d j n ρ δ = Correction.tailR d j n ρ δ := by
  simp only [tail, probability_eq, strict_eq, mass_eq]
  rfl

private theorem point_eq (d j n : ℕ) (ρ δ : ℝ) :
    point d j n ρ δ = Correction.pointR d j n ρ δ := by
  simp only [point, probability_eq, strict_eq, mass_eq]
  rfl

private theorem correction_eq (d j n : ℕ) (ρ δ e : ℝ) :
    correction d j n ρ δ e = Correction.correction d j (n-j) n ρ δ e := by
  simp only [correction, boundary_eq, copies_eq, extra_eq, r_eq, mass_eq]
  rfl

private theorem lifts_eq (m d : ℕ) : lifts m d = Lift.sixRows m d := by
  simp only [lifts, List.map, List.sum_cons, List.sum_nil, Lift.sixRows, Lift.term,
    add_zero, add_assoc]

private theorem coefficient_eq (d j m : ℕ) (e : ℝ) :
    coefficient d j m e = Correction.polynomial d j m e := by
  rw [coefficient, lifts_eq]
  rfl

private theorem normalized {d j : ℕ} {f : ℕ → ℝ}
    (h : Asymptotics.IsEquivalent atTop f (Correction.leading d j)) :
    Tendsto (fun n : ℕ => f n / ((n:ℝ)^exponent d * cutoff d^n)) atTop (𝓝 (leading d j)) := by
  have he := h.div (Asymptotics.IsEquivalent.refl
    (u := fun n : ℕ => (n:ℝ)^exponent d * cutoff d^n))
  refine he.tendsto_nhds_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  change leading d j = leading d j * (n:ℝ)^exponent d * cutoff d^n /
    ((n:ℝ)^exponent d * cutoff d^n)
  rw [mul_assoc, mul_div_cancel_right₀ _ (by unfold cutoff; positivity)]

end CorrectionLists

/-- Numbers of the two kinds of quotient directions, including singleton blocks. -/
theorem correction_direction_counts :
    ∀ (m k : ℕ) (W : Space m) (block : Fin m → Fin k) (rep : Fin k → Fin m)
      (o : Fin m → Bool), Signed W block rep o →
      let D := ∏ i, (2 ^ blockSize block i - 1)
      let J := ∏ i, (3 ^ blockSize block i - 2 ^ blockSize block i)
      2 * r W + 1 = D ∧ 2 * (extra W).card + 2 * D = J + 1 := by
  intro m k W block rep o h
  obtain ⟨C, hb, rfl⟩ := CorrectionLists.signed_space h
  have hs (i : Fin k) : blockSize block i = C.size i := by
    rw [← hb, Core.SignedCopy.size, Fintype.card_subtype]
    rfl
  dsimp only
  simp only [CorrectionLists.r_eq, CorrectionLists.extra_eq, hs]
  exact Expansion.Correction.directions C

#print axioms correction_direction_counts

/-- Corollary 13 with a single strict exponential rate for the two probabilities. -/
theorem correction_at_cutoff :
    ∀ d j : ℕ, 0 < d → 2 ≤ d+j → ∀ T : ℝ,
      ∃ θ ρ₀ : ℝ, 0 < θ ∧ θ < cutoff d ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
        ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n:ℝ)*δ^2 ≤ T →
          |tail d j n ρ δ - correction d j n ρ δ 1| ≤ θ^n ∧
          |point d j n ρ δ - correction d j n ρ δ 0| ≤ θ^n := by
  intro d j hd hj T
  obtain ⟨θ, ε, hθ, hθ', hε, he⟩ :=
    Expansion.Correction.corollary_thirteen finite_rank_expansion hd hj T
  refine ⟨θ, min ε 1, hθ, hθ', lt_min hε zero_lt_one, min_le_right _ _, ?_⟩
  filter_upwards [he] with n hn ρ δ hρ hρε hδ
  rw [CorrectionLists.tail_eq, CorrectionLists.point_eq, CorrectionLists.correction_eq,
    CorrectionLists.correction_eq]
  exact hn ρ δ hρ (hρε.trans (min_le_left _ _)) hδ

#print axioms correction_at_cutoff

/-- At fair signs the coefficient is a polynomial in the number of rows,
with the same degree and leading coefficient for both probabilities. -/
theorem correction_fair_polynomial :
    ∀ d j : ℕ, 0 < d → 2 ≤ d+j →
      (∀ e : ℝ, ∃ P : Polynomial ℝ,
        (∀ m : ℕ, P.eval (m:ℝ) = coefficient d j m e) ∧
        P.natDegree = exponent d ∧ P.leadingCoeff = leading d j) ∧
      ∃ θ : ℝ, 0 < θ ∧ θ < cutoff d ∧ ∀ᶠ n : ℕ in atTop,
        |tail d j n 0 0 - cutoff d ^ n * coefficient d j (n-j) 1| ≤ θ^n ∧
        |point d j n 0 0 - cutoff d ^ n * coefficient d j (n-j) 0| ≤ θ^n := by
  intro d j hd hj
  constructor
  · intro e
    refine ⟨Expansion.Correction.Poly.P d j e, ?_, Expansion.Correction.Poly.degree_lead hd j e⟩
    intro m
    rw [CorrectionLists.coefficient_eq, Expansion.Correction.Poly.eval_P]
  · obtain ⟨θ, hθ, hθ', he⟩ :=
      Expansion.Correction.fair_polynomial finite_rank_expansion hd hj
    refine ⟨θ, hθ, hθ', ?_⟩
    filter_upwards [he] with n hn
    rw [CorrectionLists.tail_eq, CorrectionLists.point_eq,
      CorrectionLists.coefficient_eq, CorrectionLists.coefficient_eq]
    exact hn

#print axioms correction_fair_polynomial

/-- Normalized errors after subtracting every term strictly above the cutoff. -/
theorem correction_leading_limit :
    ∀ d j : ℕ, 0 < d → 2 ≤ d+j →
      Tendsto (fun n : ℕ => tail d j n 0 0 / ((n:ℝ)^exponent d * cutoff d^n))
        atTop (𝓝 (leading d j)) ∧
      Tendsto (fun n : ℕ => point d j n 0 0 / ((n:ℝ)^exponent d * cutoff d^n))
        atTop (𝓝 (leading d j)) := by
  intro d j hd hj
  obtain ⟨ht, hp⟩ := Expansion.Correction.after_strict finite_rank_expansion hd hj
  simp only [CorrectionLists.tail_eq, CorrectionLists.point_eq]
  exact ⟨CorrectionLists.normalized ht, CorrectionLists.normalized hp⟩

#print axioms correction_leading_limit

end FiniteMath.Boundary.Verification
end
