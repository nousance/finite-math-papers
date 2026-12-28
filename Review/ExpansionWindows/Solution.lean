module

public import Review.ExpansionProof.WindowCenters

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Windows

open Filter Finset Module Real Topology
open scoped Classical

/-! # Rank remainders and the three leading families

A space V is the allowed space of a column. Its codimension is the
number of independent relations. Images of finite sets remove repeats,
so each distinct labelled space contributes once.
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def letters (y : Fin m → Fin 3) : Fin m → ℝ := fun i => ![(0:ℝ),1,-1] (y i)

/-- All subspaces spanned by subsets of the given grid. -/
def gridSpaces {α : Type} [Fintype α] (v : α → Fin m → ℝ) : Finset (Space m) :=
  (univ : Finset (Finset α)).image fun S : Finset α => Submodule.span ℝ (v '' (S : Set α))

def accepted (V : Space m) : Finset (Fin m → Bool) :=
  univ.filter fun y => signs y ∈ V

def signSpan (V : Space m) : Space m :=
  Submodule.span ℝ (signs '' (accepted V : Set (Fin m → Bool)))

def fair (V : Space m) : ℝ := ((accepted V).card : ℝ) / 2^m

def active (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ V

/-- The bit at i is ignored when forcing a zero. Both choices of that
bit are counted, so the denominator is the original accepted count. -/
def gain (V : Space m) : ℝ :=
  ∑ i ∈ active V, (((univ : Finset (Fin m → Bool)).filter fun y =>
    Function.update (signs y) i 0 ∈ V).card : ℝ) / (accepted V).card

def cutoff (d : ℕ) : ℝ := (1/2:ℝ)^(d+1)

def multiplicity (j : ℕ) : ℝ := if j = 0 then 2 else 1

/-- The terms strictly above half the leading mass. -/
def strict (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun V => finrank ℝ V + d = m ∧ cutoff d < fair V

/-- Signed copy systems attain the maximal sign count at defect d+1. -/
def copies (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun W =>
    finrank ℝ W + (d+1) = m ∧ (accepted W).card = 2 ^ finrank ℝ W

/-- The sign-spanned spaces of defect d at the cutoff. -/
def spanned (m d : ℕ) : Finset (Space m) :=
  (gridSpaces signs).filter fun V => finrank ℝ V + d = m ∧ fair V = cutoff d

/-- The third family consists of ternary extensions of copy systems.
The sign span recovers the unique parent, and the extension adds one
dimension without adding a sign word. -/
def directions (m d : ℕ) : Finset (Space m) :=
  (gridSpaces letters).filter fun V =>
    finrank ℝ V + d = m ∧ signSpan V ∈ copies m d ∧ gain V = 2

/-- The two sign-spanned leading families and the gain-two extensions. -/
def leaders (m d : ℕ) : Finset (Space m) :=
  ((spanned m d).filter fun V => (active V).card = 2*d+4) ∪
  ((spanned m d).filter fun V => (active V).card = 2*d+3 ∧ gain V = 3/2) ∪
  directions m d

def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

def mass (ρ δ : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if letters y ∈ V then ∏ i, entry ρ δ (y i) else 0

def rankProbability (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ x : Fin n → Fin m → Fin 3,
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => letters (x j) i
    if P A.rank then ∏ j, ∏ i, entry ρ δ (x j i) else 0

def strictTerms (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  multiplicity j * ∑ V ∈ strict (n-j) d, mass ρ δ V ^ n

def tailR (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  rankProbability (n-j) n ρ δ (fun r => r+d ≤ n-j) - strictTerms d j n ρ δ

def pointR (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  rankProbability (n-j) n ρ δ (fun r => r+d = n-j) - strictTerms d j n ρ δ

/-- The positive leading sum Tₙ uses each space's actual column mass. -/
def leading (d j n : ℕ) (ρ δ : ℝ) : ℝ :=
  multiplicity j * ∑ V ∈ leaders (n-j) d, mass ρ δ V ^ n

/-- On s fixed labels, use exactly the directions active on all of them. -/
def coefficient (d s : ℕ) : ℝ :=
  (((directions s d).filter fun V => active V = univ).card : ℝ) / s.factorial

def P (d : ℕ) (x : ℝ) : ℝ :=
  ∑ s ∈ Icc (d+2) (2*d+2), coefficient d s * x^s

def L (d : ℕ) : ℝ := if 2 ≤ d then 2 / (3 * ((d-2).factorial:ℝ)) else 0

def U (d : ℕ) : ℝ := 2 / (3 * ((d-1).factorial:ℝ))

/-- Right hand side of (18.1), with l the mean number of zeros per row. -/
def profile (d n : ℕ) (l : ℝ) : ℝ :=
  let x := (n:ℝ) * exp (-l)
  L d * x^(2*d+4) + U d * x^(2*d+3) * exp (3*l/2) + exp (2*l) * P d x

/-! ## Identifying the finite families and their masses -/

private theorem grid_iff {α : Type} [Fintype α] (v : α → Fin m → ℝ) (V : Space m) :
    V ∈ gridSpaces v ↔ Submodule.span ℝ (v '' {y | v y ∈ V}) = V := by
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
    refine ⟨univ.filter (fun y => v y ∈ V), mem_univ _, ?_⟩
    simpa only [coe_filter, mem_univ, true_and] using h

private theorem signs_eq (m : ℕ) : gridSpaces (signs (m := m)) = Expansion.Correction.pool false m := by
  ext V
  rw [grid_iff, Expansion.Correction.mem_sign_pool]
  have h : {y | signs y ∈ V} = (accepted V : Set (Fin m → Bool)) := by
    ext y
    simp [accepted]
  rw [h]
  rfl

private theorem letters_eq (y : Fin m → Fin 3) : letters y = Expansion.wordVec y := by
  ext i
  unfold letters Expansion.wordVec vector letter
  generalize y i = a
  fin_cases a <;> norm_num

private theorem letters_iff (V : Space m) :
    V ∈ gridSpaces letters ↔ Expansion.closed true V := by
  have he : letters (m := m) = Expansion.wordVec := funext letters_eq
  rw [grid_iff, he, Expansion.closed, Expansion.gridSpan]
  simp only [Expansion.grid, true_or, true_and]

private theorem gain_eq (V : Space m) : gain V = Expansion.gain V := by
  rw [Expansion.gain_eq_card]
  rfl

private theorem strict_eq (m d : ℕ) : strict m d = Expansion.Correction.strict m d := by
  rw [strict, signs_eq]
  rfl

private theorem copies_eq (m d : ℕ) : copies m d = Expansion.Correction.copies m d := by
  rw [copies, signs_eq]
  rfl

private theorem spanned_eq (m d : ℕ) : spanned m d = Expansion.Correction.spanned m d := by
  rw [spanned, signs_eq]
  rfl

private theorem directions_iff (d : ℕ) (V : Space m) :
    V ∈ directions m d ↔ V ∈ Expansion.Correction.principal m d ∧
      Core.signSpan V ≠ V ∧ Expansion.gain V = 2 := by
  rw [directions, mem_filter, letters_iff, copies_eq, gain_eq]
  change Expansion.closed true V ∧ finrank ℝ V + d = m ∧
    Core.signSpan V ∈ Expansion.Correction.copies m d ∧ Expansion.gain V = 2 ↔ _
  constructor
  · rintro ⟨hc, hd, hw, hg⟩
    have hm := (Expansion.Correction.copies_iff.mp hw).1
    refine ⟨((Expansion.Correction.principal_over hw).mpr
      ⟨Core.signSpan_le V, by omega, hc⟩).1, ?_, hg⟩
    intro he
    rw [he] at hm
    omega
  · rintro ⟨hp, hn, hg⟩
    obtain ⟨hc, hd, _⟩ := Expansion.Correction.mem_principal.mp hp
    exact ⟨hc, hd, Expansion.Correction.copies_of_nonspanning hp hn, hg⟩

private theorem direction_sum (d : ℕ) (f : Space m → ℝ) :
    (∑ V ∈ directions m d, f V) =
      ∑ W ∈ Expansion.Correction.copies m d, ∑ V ∈ Expansion.Window.marked W, f V := by
  have he : directions m d =
      ((Expansion.Correction.principal m d).filter (fun V => Core.signSpan V ≠ V)).filter
        (fun V => Expansion.gain V = 2) := by
    ext V
    rw [directions_iff, mem_filter, mem_filter, and_assoc]
  rw [he, sum_filter, ← Expansion.Window.sum_extra]
  refine sum_congr rfl fun W _ => ?_
  rw [Expansion.Window.marked, sum_filter]

private theorem leaders_sum (d : ℕ) (f : Space m → ℝ) :
    (∑ V ∈ leaders m d, f V) =
      (∑ V ∈ Expansion.Leaders.large m d, f V) +
      (∑ V ∈ Expansion.Leaders.middle m d, f V) +
      ∑ W ∈ Expansion.Correction.copies m d, ∑ V ∈ Expansion.Window.marked W, f V := by
  have he : leaders m d =
      (Expansion.Leaders.large m d ∪ Expansion.Leaders.middle m d) ∪ directions m d := by
    ext V
    simp only [leaders, mem_union, mem_filter, spanned_eq, gain_eq,
      Expansion.Leaders.mem_large, Expansion.Leaders.mem_middle]
    rfl
  have hd : Disjoint (Expansion.Leaders.large m d ∪ Expansion.Leaders.middle m d)
      (directions m d) := by
    refine disjoint_left.mpr fun V hV hD => ?_
    apply ((directions_iff d V).mp hD).2.1
    refine ((Expansion.Correction.mem_spanned (V := V) (d := d)).mp ?_).1
    rcases mem_union.mp hV with h | h
    · exact (Expansion.Leaders.mem_large.mp h).1
    · exact (Expansion.Leaders.mem_middle.mp h).1
  rw [he, sum_union hd, sum_union (Expansion.Leaders.disjoint_large_middle m d), direction_sum]

private theorem mass_eq (ρ δ : ℝ) (V : Space m) :
    mass ρ δ V = Expansion.actual ρ (pos ρ δ) (neg ρ δ) V := by
  refine sum_congr rfl fun y _ => ?_
  exact ite_congr (congrArg (· ∈ V) (letters_eq y)) (fun _ => rfl) (fun _ => rfl)

private theorem rank_eq (m n : ℕ) (ρ δ : ℝ) (P : ℕ → Prop) :
    rankProbability m n ρ δ P =
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m n => P (realMat x).rank) := by
  refine sum_congr rfl fun x _ => ?_
  have he : Matrix.of (fun i j => letters (x j) i) = realMat x := by
    ext i j
    exact congrFun (letters_eq (x j)) i
  exact ite_congr (congrArg (fun A => P (Matrix.rank A)) he) (fun _ => rfl) (fun _ => rfl)

private theorem strictTerms_eq (d j n : ℕ) (ρ δ : ℝ) :
    strictTerms d j n ρ δ = Expansion.Correction.strictTerms d j (n-j) n ρ δ := by
  simp only [strictTerms, strict_eq, mass_eq]
  rfl

private theorem tail_eq (d j n : ℕ) (ρ δ : ℝ) :
    tailR d j n ρ δ = Expansion.Correction.tailR d j n ρ δ := by
  rw [tailR, rank_eq, strictTerms_eq]
  rfl

private theorem point_eq (d j n : ℕ) (ρ δ : ℝ) :
    pointR d j n ρ δ = Expansion.Correction.pointR d j n ρ δ := by
  rw [pointR, rank_eq, strictTerms_eq]
  rfl

private theorem leading_eq (d j n : ℕ) (ρ δ : ℝ) :
    leading d j n ρ δ = Expansion.Window.main d j n ρ δ := by
  rw [leading, leaders_sum]
  simp only [mass_eq]
  rfl

private theorem coefficient_eq (d s : ℕ) : coefficient d s = Expansion.Marked.coeff d s := by
  have he : (directions s d).filter (fun V => active V = univ) =
      Expansion.Window.markedAt s d s := by
    ext V
    rw [mem_filter, directions_iff, Expansion.Window.mem_markedAt, and_assoc, and_assoc]
    have ha : active V = univ ↔ (Expansion.active V).card = s :=
      ⟨fun h => by change (active V).card = s; rw [h, card_fin],
        fun h => eq_univ_of_card _ (by rwa [Fintype.card_fin])⟩
    rw [ha]
  rw [coefficient, he, Expansion.Window.card_markedAt_full]
  rfl

private theorem P_poly (d : ℕ) (x : ℝ) :
    P d x = Expansion.Profile.poly Expansion.Marked.coeff d x := by
  have he : Icc (d+2) (2*d+2) = Expansion.Profile.sizes d := by
    ext s
    exact mem_Icc.trans Expansion.Profile.mem_sizes.symm
  simp only [P, he, coefficient_eq, Expansion.Profile.poly]

private theorem P_eq (d : ℕ) (x : ℝ) : P d x = Expansion.Marked.P d x :=
  (P_poly d x).trans (Expansion.Profile.poly_marked d x)

private theorem profile_eq (d n : ℕ) (l : ℝ) :
    profile d n l = Expansion.Profile.value Expansion.Marked.coeff d n l := by
  simp only [profile, P_poly]
  rfl

/-- Theorem 14, with a single positive leading sum and a uniform relative
error for the tail and the point. The power improves to one for defect one. -/
theorem relative (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) (T : ℝ) :
    let r : ℝ := if d = 1 then 1 else 1/3
    ∃ K w : ℝ, 0 < K ∧ 0 < w ∧ w ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
        0 < leading d j n ρ δ ∧
        |tailR d j n ρ δ / leading d j n ρ δ - 1| ≤ K * (n:ℝ)^(-r) ∧
        |pointR d j n ρ δ / leading d j n ρ δ - 1| ≤ K * (n:ℝ)^(-r) := by
  obtain ⟨K, w, hK, hw, h⟩ := Expansion.Window.relative d j hd hj T
  refine ⟨K, min w 1, hK, lt_min hw zero_lt_one, min_le_right _ _, ?_⟩
  filter_upwards [h] with n hn ρ δ hρ hρ' hδ
  rw [leading_eq, tail_eq, point_eq]
  exact hn ρ δ hρ (hρ'.trans (min_le_left _ _)) hδ

#print axioms relative

/-- At the second window for defect two the leading relative error has
coefficient exactly one. -/
theorem sharpness (j : ℕ) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n = (2/3)*log n) :
    Tendsto (fun n : ℕ => (tailR 2 j n (ρ n) 0 / leading 2 j n (ρ n) 0 - 1) /
      (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (pointR 2 j n (ρ n) 0 / leading 2 j n (ρ n) 0 - 1) /
      (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) := by
  simp only [tail_eq, point_eq, leading_eq]
  exact Expansion.Window.sharpness j hρ

#print axioms sharpness

/-- The degree range, its endpoint coefficients and the first two
transition polynomials. Every intermediate size contributes. -/
theorem marked_polynomial :
    (∀ d s : ℕ, 1 ≤ d → d+2 ≤ s → s ≤ 2*d+2 → 0 < coefficient d s) ∧
    (∀ d s : ℕ, s < d+2 ∨ 2*d+2 < s → coefficient d s = 0) ∧
    (∀ d : ℕ, 1 ≤ d →
      coefficient d (d+2) = (2:ℝ)^(d+1) * (2^d - 1) / (d+1).factorial ∧
      coefficient d (2*d+2) = 2 / ((d-1).factorial:ℝ)) ∧
    (∀ x : ℝ, P 1 x = 2*x^3 + 2*x^4) ∧
    (∀ x : ℝ, P 2 x = 4*x^4 + 6*x^5 + 2*x^6) := by
  simp only [coefficient_eq, P_eq]
  refine ⟨fun _ _ hd hs hs' => Expansion.Marked.coeff_pos hd hs hs', ?_,
    fun _ hd => ⟨Expansion.Marked.coeff_bottom hd, Expansion.Marked.coeff_top hd⟩,
    Expansion.Marked.P_one, Expansion.Marked.P_two⟩
  exact fun _ _ h => h.elim Expansion.Marked.coeff_eq_zero_of_lt Expansion.Marked.coeff_eq_zero_of_gt

#print axioms marked_polynomial

/-- Equation (18.1) holds along all zero-bias sequences with at most a
constant times log n expected zeros per row. -/
theorem central_equivalent (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {A : ℝ}
    (hr : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ρ n ≤ A*log n) :
    Tendsto (fun n : ℕ => (tailR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n)) /
      profile d n (n * ρ n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (pointR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n)) /
      profile d n (n * ρ n)) atTop (𝓝 1) := by
  simp only [tail_eq, point_eq, profile_eq]
  exact Expansion.Window.profile hd hj hr hw

#print axioms central_equivalent

/-- The two sign-spanned families at the first center. The coefficient
of the largest family vanishes at defect one. -/
theorem first (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - (2/5)*log n) atTop (𝓝 y)) :
    let a := (6*(d:ℝ)+12)/5
    let z := L d * exp (-(2*(d:ℝ)+4)*y) + U d * exp ((-2*(d:ℝ)-3/2)*y)
    Tendsto (fun n : ℕ => tailR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^a))
      atTop (𝓝 z) ∧
    Tendsto (fun n : ℕ => pointR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^a))
      atTop (𝓝 z) := by
  simp only [tail_eq, point_eq]
  exact Expansion.Window.first hd hj hw

#print axioms first

/-- The second center retains the middle family and the largest active
size in the gain-two family. -/
theorem second (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - (2/3)*log n) atTop (𝓝 y)) :
    let a := (2*(d:ℝ)+6)/3
    let z := U d * exp ((-2*(d:ℝ)-3/2)*y) +
      (2 / ((d-1).factorial:ℝ)) * exp ((-2*(d:ℝ))*y)
    Tendsto (fun n : ℕ => tailR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^a))
      atTop (𝓝 z) ∧
    Tendsto (fun n : ℕ => pointR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^a))
      atTop (𝓝 z) := by
  simp only [tail_eq, point_eq]
  exact Expansion.Window.second hd hj hw

#print axioms second

/-- The last window retains contributions from every active size. -/
theorem last (d j : ℕ) (hd : 0 < d) (hj : 2 ≤ d+j) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => tailR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^2))
      atTop (𝓝 (exp (2*y) * P d (exp (-y)))) ∧
    Tendsto (fun n : ℕ => pointR d j n (ρ n) 0 / (multiplicity j * cutoff d ^ n * (n:ℝ)^2))
      atTop (𝓝 (exp (2*y) * P d (exp (-y)))) := by
  simp only [tail_eq, point_eq, P_eq]
  exact Expansion.Window.last hd hj hw

#print axioms last

/-- At defect two all three degrees occur in the last window. -/
theorem last_two (j : ℕ) {ρ : ℕ → ℝ} {y : ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)*ρ n - log n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => tailR 2 j n (ρ n) 0 / (multiplicity j * (1/8)^n * (n:ℝ)^2))
      atTop (𝓝 (4*exp (-2*y) + 6*exp (-3*y) + 2*exp (-4*y))) ∧
    Tendsto (fun n : ℕ => pointR 2 j n (ρ n) 0 / (multiplicity j * (1/8)^n * (n:ℝ)^2))
      atTop (𝓝 (4*exp (-2*y) + 6*exp (-3*y) + 2*exp (-4*y))) := by
  have he : (1/8:ℝ) = Expansion.Correction.cutoff 2 := by norm_num [Expansion.Correction.cutoff]
  simp only [tail_eq, point_eq, he]
  exact Expansion.Window.last_two j hw

#print axioms last_two

end FiniteMath.Boundary.Verification.Windows
end
