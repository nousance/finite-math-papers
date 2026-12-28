module

public import Review.ExpansionProof.Finite

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Filter Module Finset
open scoped Classical

namespace FiniteSum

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

/-- A coordinate is inactive exactly when its unit vector is allowed. -/
def activeLabels (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ V

end FiniteSum

open FiniteSum

namespace FiniteSum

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

end FiniteSum

/-- Both rank formulas at the original cutoff. A single finite-sum rule
works for both orientations, both defects and every admissible law.
The sign grid can be used when the zero mass vanishes. -/
theorem finite_expansion :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ D : Bool,
      let B := (1/2:ℝ)^(a+b-1)
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D B Z ∧
        ∀ T : ℝ, ∃ θ ρ₀ : ℝ, 0 < θ ∧ θ < B ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
          ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ →
            ((t+b:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
            let m := t+a
            let n := t+b
            let Z₀ := Z m a n ρ δ + Z n b m ρ δ
            let Z₁ := Z m (a+1) n ρ δ + Z n (b+1) m ρ δ
            |rankProbability m n ρ δ (fun r => r ≤ t) - Z₀| ≤ θ^n ∧
            |rankProbability m n ρ δ (fun r => r = t) - (Z₀ - Z₁)| ≤ θ^n := by
  intro a b ha hb D
  let B := (1/2:ℝ)^(a+b-1)
  refine ⟨_, FiniteSum.represents_Z D B, ?_⟩
  intro T
  obtain ⟨θ, ε, hθ, hθB, hε, he⟩ := finite_rank_expansion a b ha hb T D
  refine ⟨θ, min ε 1, hθ, hθB, lt_min hε zero_lt_one, min_le_right _ _, ?_⟩
  filter_upwards [he] with t ht ρ δ hρ hρε hδ hD
  have hd : (t:ℝ)*δ^2 ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right t b)) (sq_nonneg δ)).trans hδ
  dsimp only
  rw [FiniteSum.probability_eq, FiniteSum.probability_eq]
  exact ht ρ δ hρ (hρε.trans (min_le_left _ _)) hd hD

#print axioms finite_expansion

/-- The central binomial threshold controls the support sharply. For
fixed deficits and grid, every ambient size uses a common finite list
of fully active spaces, placed by injections into the ambient labels. -/
theorem finite_support :
    ∃ ell : ℕ → ℕ,
      (∀ j : ℕ, 1 ≤ j → IsGreatest {s : ℕ | 1 ≤ s ∧
        (1/2:ℝ)^j ≤ (s.choose (s/2) : ℝ) / 2^s} (ell j)) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → ∀ (D : Bool) (k : ℕ),
        let B := (1/2:ℝ)^(a+b-1)
        ∃ L : Finset (Σ s : ℕ, Space s),
          (∀ u ∈ L, Admissible D B k u.2 ∧ activeLabels u.2 = univ) ∧
          ∀ (m : ℕ) (V : Space m), Admissible D B k V →
            let d := m - finrank ℝ V
            k ≤ d ∧ d ≤ a+b-1 ∧ (activeLabels V).card ≤ d * ell (a+b-d) ∧
            ∃ u ∈ L, ∃ e : Fin u.1 ↪ Fin m, ∀ x, x ∈ V ↔ x ∘ e ∈ u.2 := by
  refine ⟨Expansion.ell, fun j hj => Expansion.ell_isGreatest hj, ?_⟩
  intro a b ha _ D k
  let B := (1/2:ℝ)^(a+b-1)
  obtain ⟨S, hS, hT⟩ := Expansion.finite_templates (a+b-1) k D
  let T := Expansion.Template D B k S
  let _ : Fintype T := Fintype.ofFinite T
  let f : T → (Σ s : ℕ, Space s) := fun z => ⟨z.1.val, Expansion.space z.2.val⟩
  refine ⟨univ.image f, ?_, ?_⟩
  · intro u hu
    obtain ⟨z, _, rfl⟩ := mem_image.mp hu
    exact ⟨(FiniteSum.admissible_iff _).mpr (Expansion.space_listed z.2.val), z.2.property⟩
  · intro m V hV
    let v : Expansion.Witness D B m k :=
      OrderDual.toDual ⟨V, (FiniteSum.admissible_iff V).mp hV⟩
    obtain ⟨hk, hd, hs⟩ := Expansion.witness_support (a := a) (b := b) ha v
    obtain ⟨z, e, hz, _⟩ := hT m v
    let g : Fin z.1.val ↪ Fin m := ⟨fun i => Expansion.Place.labels e (.inl i),
      (Expansion.Place.labels e).injective.comp Sum.inl_injective⟩
    refine ⟨hk, hd, hs, f z, mem_image_of_mem f (mem_univ z), g, ?_⟩
    intro x
    have he : x ∈ V ↔ x ∈ Expansion.Place.inflate e (Expansion.space z.2.val) := by
      rw [hz]
      rfl
    exact he.trans (Expansion.Place.mem_inflate e _)

#print axioms finite_support

end FiniteMath.Boundary.Verification
end
