module

public import Review.ExpansionProof.Profile

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Profile

open Filter Finset Module Real Topology Asymptotics
open scoped Classical

/-! # The three transitions with bounded sign bias

There are n columns and n − j rows. A subspace W is the allowed space
of one column. Each family below is a finite set of distinct labelled
subspaces, retaining every orientation. The parameter d is the specified
corank, and the threshold for one column of fair signs is 2^(-(d+1)).
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def letters (y : Fin m → Fin 3) : Fin m → ℝ := fun i => ![(0:ℝ),1,-1] (y i)

def gridSpaces {α : Type} [Fintype α] (v : α → Fin m → ℝ) : Finset (Space m) :=
  (univ : Finset (Finset α)).image fun S : Finset α => Submodule.span ℝ (v '' (S : Set α))

def accepted (W : Space m) : Finset (Fin m → Bool) :=
  univ.filter fun y => signs y ∈ W

def signSpan (W : Space m) : Space m :=
  Submodule.span ℝ (signs '' (accepted W : Set (Fin m → Bool)))

def fair (W : Space m) : ℝ := ((accepted W).card : ℝ) / 2^m

def active (W : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ W

/-- The forced-zero sign is ignored, counting each such word twice. -/
def gain (W : Space m) : ℝ :=
  ∑ i ∈ active W, (((univ : Finset (Fin m → Bool)).filter fun y =>
    Function.update (signs y) i 0 ∈ W).card : ℝ) / (accepted W).card

/-- Four times the conditional sum of pair correlations. -/
def sigma (W : Space m) : ℝ :=
  4 * (∑ y ∈ accepted W, ∑ i ∈ active W, ∑ j ∈ active W with i < j,
    signs y i * signs y j) / (accepted W).card

def cutoff (d : ℕ) : ℝ := (1/2:ℝ)^(d+1)

def strict (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun W => finrank ℝ W + d = m ∧ cutoff d < fair W

def spanned (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun W => finrank ℝ W + d = m ∧ fair W = cutoff d

def largest (m d : ℕ) : Finset (Space m) :=
  (spanned m d).filter fun W => (active W).card = 2*d+4

def middle (m d : ℕ) : Finset (Space m) :=
  (spanned m d).filter fun W => (active W).card = 2*d+3 ∧ gain W = 3/2

/-- At maximal gain the additional ternary words extend the sign span. -/
def marked (m d : ℕ) : Finset (Space m) :=
  (gridSpaces letters).filter fun W =>
    finrank ℝ W + d = m ∧ fair W = cutoff d ∧ signSpan W ≠ W ∧ gain W = 2

def markedAt (m d s : ℕ) : Finset (Space m) :=
  (marked m d).filter fun W => (active W).card = s

def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def mass (ρ δ : ℝ) (W : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if letters y ∈ W then ∏ i, entry ρ δ (y i) else 0

def contribution (I : Finset (Space m)) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ W ∈ I, mass (ρ n) (δ n) W ^ n

/-- The three actual leading contributions and the last split by support. -/
def L (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) := contribution (largest (n-j) d) ρ δ n
def U (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) := contribution (middle (n-j) d) ρ δ n
def V (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) := contribution (marked (n-j) d) ρ δ n
def piece (d j s : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) := contribution (markedAt (n-j) d s) ρ δ n

def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => letters (x j) i
    if P M.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

/-- Divide the rank probability by two for a square, then subtract all
strict contributions on the principal side. True selects corank at
least d and false selects corank exactly d. -/
def R (tail : Bool) (d j : ℕ) (ρ δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  rankProbability (n-j) n (ρ n) (δ n)
      (fun k => if tail then k+d ≤ n-j else k+d = n-j) / (if j = 0 then 2 else 1) -
    contribution (strict (n-j) d) ρ δ n

def logarithmic (ρ δ : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 ≤ ρ n) ∧ (∃ M : ℝ, ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ M*log n) ∧
    (∃ T : ℝ, ∀ᶠ n : ℕ in atTop, (n:ℝ)*δ n^2 ≤ T)

def offset (r : ℝ) (ρ : ℕ → ℝ) (n : ℕ) : ℝ := (n:ℝ)*ρ n - r * log n

/-- A bounded displacement is equivalent to comparability by fixed
factors. Displacements tending to either infinity characterize strict
dominance in the corresponding direction. -/
def transition (F G z : ℕ → ℝ) : Prop :=
  (G =o[atTop] F ↔ Tendsto z atTop atBot) ∧
  (F =Θ[atTop] G ↔ z =O[atTop] (fun _ => (1:ℝ))) ∧
  (F =o[atTop] G ↔ Tendsto z atTop atTop)

/-- For a fixed set of active labels the orientation sum is taken
after exponentiation. The factorial accounts for placement. -/
def amplitude (I : Finset (Space m)) (ξ : ℝ) : ℝ :=
  (∑ W ∈ I, exp (sigma W * ξ)) / m.factorial

def A (d : ℕ) (ξ : ℝ) : ℝ := amplitude (largest (2*d+4) d) ξ
def B (d : ℕ) (ξ : ℝ) : ℝ := amplitude (middle (2*d+3) d) ξ
def C (d s : ℕ) (ξ : ℝ) : ℝ := amplitude (markedAt s d s) ξ

/-! ## Identification with the finite expansion -/

private theorem grid_iff {α : Type} [Fintype α] (v : α → Fin m → ℝ) (W : Space m) :
    W ∈ gridSpaces v ↔ Submodule.span ℝ (v '' {y | v y ∈ W}) = W := by
  rw [gridSpaces, mem_image]
  constructor
  · rintro ⟨S, _, rfl⟩
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    · exact Submodule.span_mono (Set.image_mono fun y hy =>
        Submodule.subset_span ⟨y, hy, rfl⟩)
  · intro h
    refine ⟨univ.filter (fun y => v y ∈ W), mem_univ _, ?_⟩
    simpa only [coe_filter, mem_univ, true_and] using h

private theorem signs_eq (m : ℕ) : gridSpaces (signs (m := m)) = Expansion.Correction.pool false m := by
  ext W
  rw [grid_iff, Expansion.Correction.mem_sign_pool]
  have h : {y | signs y ∈ W} = (accepted W : Set (Fin m → Bool)) := by
    ext y
    simp [accepted]
  rw [h]
  rfl

private theorem letters_eq (y : Fin m → Fin 3) : letters y = Expansion.wordVec y := by
  ext i
  unfold letters Expansion.wordVec vector letter
  generalize y i = a
  fin_cases a <;> norm_num

private theorem letters_iff (W : Space m) :
    W ∈ gridSpaces letters ↔ Expansion.closed true W := by
  have he : letters (m := m) = Expansion.wordVec := funext letters_eq
  rw [grid_iff, he, Expansion.closed, Expansion.gridSpan]
  simp only [Expansion.grid, true_or, true_and]

private theorem gain_eq (W : Space m) : gain W = Expansion.gain W := by
  rw [Expansion.gain_eq_card]
  rfl

private theorem largest_eq (m d : ℕ) : largest m d = Expansion.Leaders.large m d := by
  rw [largest, spanned, signs_eq]
  rfl

private theorem middle_eq (m d : ℕ) : middle m d = Expansion.Leaders.middle m d := by
  simp only [middle, spanned, signs_eq, gain_eq]
  rfl

private theorem marked_iff (d : ℕ) (W : Space m) :
    W ∈ marked m d ↔ W ∈ Expansion.Correction.principal m d ∧
      Core.signSpan W ≠ W ∧ Expansion.gain W = 2 := by
  rw [marked, mem_filter, letters_iff, gain_eq]
  constructor
  · rintro ⟨hc, hd, hf, hn, hg⟩
    exact ⟨Expansion.Correction.mem_principal.mpr ⟨hc, hd, hf.ge⟩, hn, hg⟩
  · rintro ⟨hp, hn, hg⟩
    obtain ⟨hc, hd, _⟩ := Expansion.Correction.mem_principal.mp hp
    have hv : W ∈ Expansion.Window.markedAt m d (Expansion.active W).card :=
      Expansion.Window.mem_markedAt.mpr ⟨hp, hn, hg, rfl⟩
    exact ⟨hc, hd, Expansion.Window.markedAt_fair hv, hn, hg⟩

private theorem marked_eq (m d : ℕ) : marked m d = Expansion.Profile.markedFamily m d := by
  ext W
  rw [marked_iff, Expansion.Profile.markedFamily, mem_filter]

private theorem markedAt_eq (m d s : ℕ) : markedAt m d s = Expansion.Window.markedAt m d s := by
  ext W
  rw [markedAt, mem_filter, marked_iff, Expansion.Window.mem_markedAt, and_assoc, and_assoc]
  rfl

private theorem mass_eq (ρ δ : ℝ) (W : Space m) :
    mass ρ δ W = Expansion.actual ρ (pos ρ δ) (neg ρ δ) W := by
  refine sum_congr rfl fun y _ => ?_
  exact ite_congr (congrArg (· ∈ W) (letters_eq y)) (fun _ => rfl) (fun _ => rfl)

private theorem rank_eq (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) :
    rankProbability m n ρ δ P =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => P (realMat x).rank) := by
  refine sum_congr rfl fun x _ => ?_
  have he : Matrix.of (fun i j => letters (x j) i) = realMat x := by
    ext i j
    exact congrFun (letters_eq (x j)) i
  exact ite_congr (congrArg (fun M => P (Matrix.rank M)) he) (fun _ => rfl) (fun _ => rfl)

private theorem L_eq (d j : ℕ) (ρ δ : ℕ → ℝ) : L d j ρ δ = Expansion.Profile.largeSum d j ρ δ := by
  funext n
  simp only [L, contribution, largest_eq, mass_eq]
  rfl

private theorem U_eq (d j : ℕ) (ρ δ : ℕ → ℝ) : U d j ρ δ = Expansion.Profile.middleSum d j ρ δ := by
  funext n
  simp only [U, contribution, middle_eq, mass_eq]
  rfl

private theorem V_eq (d j : ℕ) (ρ δ : ℕ → ℝ) : V d j ρ δ = Expansion.Profile.lastSum d j ρ δ := by
  funext n
  simp only [V, contribution, marked_eq, mass_eq, Expansion.Profile.lastSum,
    Expansion.Profile.marked_family_sum]
  rfl

private theorem piece_eq (d j s : ℕ) (ρ δ : ℕ → ℝ) :
    piece d j s ρ δ = Expansion.Profile.pieceSum d j s ρ δ := by
  funext n
  simp only [piece, contribution, markedAt_eq, mass_eq]
  rfl

private theorem R_eq (tail : Bool) (d j : ℕ) (ρ δ : ℕ → ℝ) :
    R tail d j ρ δ = Expansion.Profile.remainder tail d j ρ δ := by
  funext n
  have hc : Expansion.Correction.c j ≠ 0 := by unfold Expansion.Correction.c; split <;> norm_num
  have hs : strict (n-j) d = Expansion.Correction.strict (n-j) d := by
    rw [strict, signs_eq]
    rfl
  have hn : (if j = 0 then 2 else 1 : ℝ) = Expansion.Correction.c j := rfl
  rw [R, rank_eq, hn]
  cases tail <;>
    simp only [Expansion.Profile.remainder, Bool.false_eq_true, ite_false, ite_true,
      Expansion.Correction.pointR, Expansion.Correction.tailR, Expansion.Correction.strictTerms,
      sub_div, mul_div_cancel_left₀ _ hc, contribution, hs, mass_eq] <;> rfl

private theorem A_eq (d : ℕ) (ξ : ℝ) : A d ξ = Expansion.Profile.largeCoeff d ξ := by
  rw [A, largest_eq]
  rfl

private theorem B_eq (d : ℕ) (ξ : ℝ) : B d ξ = Expansion.Profile.middleCoeff d ξ := by
  rw [B, middle_eq]
  rfl

private theorem C_eq (d s : ℕ) (ξ : ℝ) : C d s ξ = Expansion.Profile.pieceCoeff ξ d s := by
  rw [C, markedAt_eq]
  rfl

private theorem sizes_eq (d : ℕ) : Icc (d+2) (2*d+2) = Expansion.Profile.sizes d := by
  ext s
  exact mem_Icc.trans Expansion.Profile.mem_sizes.symm

private theorem log_law {ρ δ : ℕ → ℝ} (h : logarithmic ρ δ) :
    Expansion.Profile.Logarithmic ρ δ := ⟨h.1, h.2.1, h.2.2⟩

private theorem as_transition {F G z : ℕ → ℝ} (h : Expansion.Profile.Window F G z) :
    transition F G z := ⟨h.below, h.within, h.above⟩

/-! ## Statements -/

/-- Every active label set in the indicated range occurs. -/
theorem supports :
    ∀ d m : ℕ, 0 < d → ∀ I : Finset (Fin m),
      (∃ W ∈ marked m d, active W = I) ↔ d+2 ≤ I.card ∧ I.card ≤ 2*d+2 := by
  intro d m hd I
  rw [← Expansion.Profile.mem_sizes, ← Expansion.Window.marked_support_iff hd]
  constructor
  · rintro ⟨W, hw, ha⟩
    have hm : W ∈ markedAt m d I.card := mem_filter.mpr ⟨hw, by rw [ha]⟩
    rw [markedAt_eq, Expansion.Window.markedAt_iff] at hm
    obtain ⟨Z, hz, hwz, _⟩ := hm
    exact ⟨Z, hz, (Expansion.Window.marked_active hz hwz).symm.trans ha, W, hwz⟩
  · rintro ⟨Z, hz, ha, W, hwz⟩
    have hm : W ∈ markedAt m d I.card := by
      rw [markedAt_eq, Expansion.Window.markedAt_iff]
      exact ⟨Z, hz, hwz, by rw [ha]⟩
    exact ⟨W, (mem_filter.mp hm).1, (Expansion.Window.marked_active hz hwz).trans ha⟩

#print axioms supports

/-- Exact placement identity with any weight on the active size. -/
theorem weighted_powers :
    ∀ (m d n : ℕ) (ρ δ : ℝ) (w : ℕ → ℝ),
      (∑ W ∈ marked m d, w (active W).card * mass ρ δ W ^ n) =
        ∑ s ∈ Icc (d+2) (2*d+2), w s * ((m.choose s : ℝ) *
          ∑ W ∈ markedAt s d s, mass ρ δ W ^ n) := by
  intro m d n ρ δ w
  have ht : ∀ W ∈ marked m d, (active W).card ∈ Expansion.Profile.sizes d := by
    intro W hw
    have hm : W ∈ markedAt m d (active W).card := mem_filter.mpr ⟨hw, rfl⟩
    rw [markedAt_eq] at hm
    exact Expansion.Window.markedAt_support hm
  rw [sizes_eq, ← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun s _ => ?_
  change (∑ W ∈ markedAt m d s, w (active W).card * mass ρ δ W ^ n) = _
  have he : (∑ W ∈ markedAt m d s, mass ρ δ W ^ n) =
      (m.choose s : ℝ) * ∑ W ∈ markedAt s d s, mass ρ δ W ^ n := by
    simp only [markedAt_eq, mass_eq]
    exact Expansion.Window.power_markedAt m d s n ρ δ
  rw [← he, mul_sum]
  exact sum_congr rfl fun W hw => by rw [(mem_filter.mp hw).2]

#print axioms weighted_powers

/-- At every limiting bias the first coefficient is present exactly
when d ≥ 2. All marked degrees in the support interval occur. -/
theorem amplitudes :
    ∀ (d : ℕ) (ξ : ℝ), 0 < d →
      (0 < A d ξ ↔ 2 ≤ d) ∧ 0 < B d ξ ∧
      ∀ s : ℕ, 0 < C d s ξ ↔ d+2 ≤ s ∧ s ≤ 2*d+2 := by
  intro d ξ hd
  simp only [A_eq, B_eq, C_eq]
  refine ⟨⟨?_, fun h => Expansion.Profile.largeCoeff_pos h ξ⟩,
    Expansion.Profile.middleCoeff_pos hd ξ, fun s => ?_⟩
  · intro hp
    by_contra! h
    simp [Expansion.Profile.largeCoeff, Expansion.Profile.tilted,
      Expansion.Leaders.large_empty _ h] at hp
  · rw [← Expansion.Profile.mem_sizes]
    refine ⟨?_, fun hs => Expansion.Profile.pieceCoeff_pos hd hs ξ⟩
    intro hp
    by_contra h
    have he : Expansion.Window.markedAt s d s = ∅ := by
      rw [← not_nonempty_iff_eq_empty, Expansion.Window.markedAt_nonempty_iff hd]
      exact fun hn => h hn.1
    simp [Expansion.Profile.pieceCoeff, Expansion.Profile.tilted, he] at hp

#print axioms amplitudes

/-- The leading sum controls the actual rank remainder for both events. -/
theorem rank_equivalent :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ), 0 < d → 2 ≤ d+j → logarithmic ρ δ →
      R tail d j ρ δ ~[atTop] (L d j ρ δ + U d j ρ δ + V d j ρ δ) := by
  intro d j tail ρ δ hd hj h
  rw [R_eq, L_eq, U_eq, V_eq]
  exact (log_law h).remainder_equivalent hd hj tail

#print axioms rank_equivalent

/-- The first transition is absent at defect one. In the last family
the comparison holds for any two different support sizes. -/
theorem locations :
    ∀ (d j : ℕ) (ρ δ : ℕ → ℝ), 0 < d → logarithmic ρ δ →
      (d = 1 → L d j ρ δ = 0) ∧
      (2 ≤ d → transition (L d j ρ δ) (U d j ρ δ) (offset (2/5) ρ)) ∧
      transition (U d j ρ δ) (V d j ρ δ) (offset (2/3) ρ) ∧
      ∀ s t : ℕ, d+2 ≤ s → s < t → t ≤ 2*d+2 →
        transition (piece d j t ρ δ) (piece d j s ρ δ) (offset 1 ρ) := by
  intro d j ρ δ hd h
  have hl := log_law h
  rw [L_eq, U_eq, V_eq]
  refine ⟨?_, fun hd' => as_transition (hl.first hd' j), as_transition (hl.second hd j), ?_⟩
  · rintro rfl
    exact Expansion.Profile.largeSum_one j ρ δ
  · intro s t hs hst ht
    rw [piece_eq, piece_eq]
    have he := hl.degrees hd j (Expansion.Profile.mem_sizes.mpr (by omega : d+2 ≤ s ∧ s ≤ 2*d+2))
      (Expansion.Profile.mem_sizes.mpr (by omega : d+2 ≤ t ∧ t ≤ 2*d+2)) hst
    rw [← Expansion.Profile.offset_one] at he
    exact as_transition he

#print axioms locations

/-- When the expected number of zeros moves away from the three
centers, these four equivalents give the successive leading terms. -/
theorem outside :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ), 0 < d → 2 ≤ d+j → logarithmic ρ δ →
      let Q := R tail d j ρ δ
      (2 ≤ d → Tendsto (offset (2/5) ρ) atTop atBot → Q ~[atTop] L d j ρ δ) ∧
      ((d = 1 ∨ Tendsto (offset (2/5) ρ) atTop atTop) →
        Tendsto (offset (2/3) ρ) atTop atBot → Q ~[atTop] U d j ρ δ) ∧
      (Tendsto (offset (2/3) ρ) atTop atTop → Tendsto (offset 1 ρ) atTop atBot →
        Q ~[atTop] piece d j (2*d+2) ρ δ) ∧
      (Tendsto (offset 1 ρ) atTop atTop → Q ~[atTop] piece d j (d+2) ρ δ) := by
  intro d j tail ρ δ hd hj h
  have hl := log_law h
  have he := hl.remainder_equivalent hd hj tail
  simp only [R_eq, L_eq, U_eq, piece_eq]
  refine ⟨fun hd' hw => he.trans (hl.before_first hd' j hw),
    fun h₁ h₂ => he.trans (hl.between_first_second hd j h₁ h₂),
    fun h₁ h₂ => he.trans (hl.between_second_third hd j h₁ ?_),
    fun h₃ => he.trans (hl.after_third hd j ?_)⟩
  · rwa [← Expansion.Profile.offset_one]
  · rwa [← Expansion.Profile.offset_one]

#print axioms outside

/-- Bounded offsets retain both neighbors at the first two centers.
At the last center all marked degrees have the same order as V. -/
theorem inside :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ), 0 < d → 2 ≤ d+j → logarithmic ρ δ →
      let Q := R tail d j ρ δ
      (2 ≤ d → offset (2/5) ρ =O[atTop] (fun _ => (1:ℝ)) →
        Q ~[atTop] (L d j ρ δ + U d j ρ δ)) ∧
      (offset (2/3) ρ =O[atTop] (fun _ => (1:ℝ)) →
        Q ~[atTop] (U d j ρ δ + piece d j (2*d+2) ρ δ) ∧
        U d j ρ δ =Θ[atTop] piece d j (2*d+2) ρ δ) ∧
      (offset 1 ρ =O[atTop] (fun _ => (1:ℝ)) →
        Q ~[atTop] V d j ρ δ ∧ ∀ s ∈ Icc (d+2) (2*d+2),
          piece d j s ρ δ =Θ[atTop] V d j ρ δ) := by
  intro d j tail ρ δ hd hj h
  have hl := log_law h
  have he := hl.remainder_equivalent hd hj tail
  simp only [R_eq, L_eq, U_eq, V_eq, piece_eq, sizes_eq]
  refine ⟨fun hd' hw => he.trans (hl.in_first hd' j hw).2, ?_, ?_⟩
  · intro hw
    have hh := hl.in_second hd j hw
    exact ⟨he.trans hh.2, hh.1⟩
  · intro hw
    have hh := hl.in_third hd j (by rwa [← Expansion.Profile.offset_one])
    exact ⟨he.trans hh.1, hh.2⟩

#print axioms inside

/-- Exact ratios when the scaled bias converges. The ratio of two
marked contributions includes their coefficients as well as the
difference in degrees. -/
theorem ratios :
    ∀ (d j : ℕ) (ρ δ : ℕ → ℝ) (ξ y : ℝ), 0 < d →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      (Tendsto (offset (2/5) ρ) atTop (𝓝 y) →
        Tendsto (fun n => L d j ρ δ n / U d j ρ δ n) atTop (𝓝 (A d ξ / B d ξ * exp (-5*y/2)))) ∧
      (Tendsto (offset (2/3) ρ) atTop (𝓝 y) →
        Tendsto (fun n => U d j ρ δ n / V d j ρ δ n) atTop (𝓝 (B d ξ / C d (2*d+2) ξ * exp (-3*y/2)))) ∧
      (Tendsto (offset 1 ρ) atTop (𝓝 y) → ∀ s t : ℕ, d+2 ≤ s → s < t → t ≤ 2*d+2 →
        Tendsto (fun n => piece d j t ρ δ n / piece d j s ρ δ n) atTop
          (𝓝 (C d t ξ / C d s ξ * exp (((s:ℝ)-t)*y)))) := by
  intro d j ρ δ ξ y hd hb
  simp only [L_eq, U_eq, V_eq, piece_eq, A_eq, B_eq, C_eq]
  refine ⟨fun h => Expansion.Profile.first_ratio hd j h hb,
    fun h => Expansion.Profile.second_ratio hd j h hb, ?_⟩
  intro hw s t hs hst ht
  exact Expansion.Profile.degree_ratio hd j t (Expansion.Profile.mem_sizes.mpr (by omega))
    (by rwa [← Expansion.Profile.offset_one]) hb

#print axioms ratios

/-- At defect two and displacement zero the neighboring degrees have
comparable weights, with ratios 3/2 and 1/3. -/
theorem center_two :
    ∀ (j : ℕ) (ρ δ : ℕ → ℝ),
      Tendsto (offset 1 ρ) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 0) →
      Tendsto (fun n => piece 2 j 5 ρ δ n / piece 2 j 4 ρ δ n) atTop (𝓝 (3/2)) ∧
      Tendsto (fun n => piece 2 j 6 ρ δ n / piece 2 j 5 ρ δ n) atTop (𝓝 (1/3)) := by
  intro j ρ δ hw hb
  have h := (ratios 2 j ρ δ 0 0 (by decide) hb).2.2 hw
  have h₄ : Expansion.Marked.coeff 2 4 = 4 := by
    norm_num [Expansion.Marked.coeff_bottom (d := 2) (by decide), Nat.factorial]
  have h₆ : Expansion.Marked.coeff 2 6 = 2 := by
    norm_num [Expansion.Marked.coeff_top (d := 2) (by decide), Nat.factorial]
  have h₅₄ := h 4 5 (by decide) (by decide) (by decide)
  have h₆₅ := h 5 6 (by decide) (by decide) (by decide)
  norm_num [C_eq, h₄, h₆, Expansion.Marked.coeff_two_five] at h₅₄ h₆₅ ⊢
  exact ⟨h₅₄, h₆₅⟩

#print axioms center_two

/-- Any fixed weight on the support size may be inserted before
taking the limit at log n. -/
theorem weighted_limit :
    ∀ (d j : ℕ) (ρ δ w : ℕ → ℝ) (ξ y : ℝ),
      Tendsto (offset 1 ρ) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      Tendsto (fun n : ℕ => (∑ s ∈ Icc (d+2) (2*d+2), w s * piece d j s ρ δ n) /
        (cutoff d ^ n * (n:ℝ)^2)) atTop
        (𝓝 (∑ s ∈ Icc (d+2) (2*d+2), w s * (C d s ξ * exp ((2-(s:ℝ))*y)))) := by
  intro d j ρ δ w ξ y hw hb
  simp only [piece_eq, C_eq, sizes_eq]
  exact Expansion.Profile.weighted_degree_limit d j w
    (by rwa [← Expansion.Profile.offset_one]) hb

#print axioms weighted_limit

/-- The rank profile at two fifths of log n. -/
theorem first_profile :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ) (ξ y : ℝ), 0 < d → 2 ≤ d+j →
      Tendsto (offset (2/5) ρ) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      Tendsto (fun n : ℕ => R tail d j ρ δ n / (cutoff d ^ n * (n:ℝ)^((6*(d:ℝ)+12)/5)))
        atTop (𝓝 (A d ξ * exp (-(2*(d:ℝ)+4)*y) + B d ξ * exp ((-2*(d:ℝ)-3/2)*y))) := by
  intro d j tail ρ δ ξ y hd hj hw hb
  simp only [R_eq, A_eq, B_eq]
  exact Expansion.Profile.rank_first hd hj tail hw hb

#print axioms first_profile

/-- The rank profile at two thirds of log n. -/
theorem second_profile :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ) (ξ y : ℝ), 0 < d → 2 ≤ d+j →
      Tendsto (offset (2/3) ρ) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      Tendsto (fun n : ℕ => R tail d j ρ δ n / (cutoff d ^ n * (n:ℝ)^((2*(d:ℝ)+6)/3)))
        atTop (𝓝 (B d ξ * exp ((-2*(d:ℝ)-3/2)*y) + C d (2*d+2) ξ * exp ((-2*(d:ℝ))*y))) := by
  intro d j tail ρ δ ξ y hd hj hw hb
  simp only [R_eq, B_eq, C_eq]
  exact Expansion.Profile.rank_second hd hj tail hw hb

#print axioms second_profile

/-- The last rank profile contains the full polynomial of tilted
coefficients. -/
theorem last_profile :
    ∀ (d j : ℕ) (tail : Bool) (ρ δ : ℕ → ℝ) (ξ y : ℝ), 0 < d → 2 ≤ d+j →
      Tendsto (offset 1 ρ) atTop (𝓝 y) →
      Tendsto (fun n : ℕ => (n:ℝ)*δ n^2) atTop (𝓝 ξ) →
      Tendsto (fun n : ℕ => R tail d j ρ δ n / (cutoff d ^ n * (n:ℝ)^2))
        atTop (𝓝 (exp (2*y) * ∑ s ∈ Icc (d+2) (2*d+2), C d s ξ * exp (-y)^s)) := by
  intro d j tail ρ δ ξ y hd hj hw hb
  simp only [R_eq, C_eq, sizes_eq]
  exact Expansion.Profile.rank_last hd hj tail (by rwa [← Expansion.Profile.offset_one]) hb

#print axioms last_profile

end FiniteMath.Boundary.Verification.Profile
end
