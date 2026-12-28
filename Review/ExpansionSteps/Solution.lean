module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Review.ExpansionStepsProof.Net
public import Review.ExpansionProof.PrescribedProjection
public import Review.ExpansionProof.SquareRates

@[expose] public section

/-!
# Three steps of the proofs in Paper 4

The net in display (7.1), Lemma 5 for blocks of every bounded shape, and display (10.1)
for a prescribed target space. The entries are independent with values 0, +1 and −1 of
masses ρ, (1−ρ)(1/2+δ) and (1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionSteps

open Filter Finset
open scoped Classical

variable {m n : ℕ}

/-- The values of the three letters. -/
def value : Fin 3 → ℝ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The scalar product of x with a word. -/
def linear (x : Fin n → ℝ) (y : Fin n → Fin 3) : ℝ := ∑ i, x i * value (y i)

/-- The probability that the scalar product of x with an independent word equals z. -/
def atom (ρ δ : ℝ) (x : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ y : Fin n → Fin 3, if linear x y = z then ∏ i, entry ρ δ (y i) else 0

/-- The Euclidean norm. -/
def norm2 (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- The number of nonzero coordinates. -/
def support (x : Fin n → ℝ) : ℕ := (univ.filter fun i => x i ≠ 0).card

/-- A unit vector farther than ν from every vector with at most αn nonzero coordinates. -/
def Incompressible (α ν : ℝ) (x : Fin n → ℝ) : Prop :=
  norm2 x = 1 ∧ ∀ y : Fin n → ℝ, (support y : ℝ) ≤ α * n → ν < norm2 (x - y)

/-! ## The net -/

/-- The largest mass of a closed interval of radius r under the scalar product of x with a
word of zero density ρ and equiprobable signs. -/
def concentration (ρ : ℝ) (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  ⨆ z : ℝ, ∑ y : Fin n → Fin 3, if |linear x y - z| ≤ r then ∏ i, entry ρ 0 (y i) else 0

/-- The threshold τ(x). -/
def threshold (ρ L : ℝ) (x : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ r ≤ 1 ∧ L * r < concentration ρ x r}

/-- The incompressible unit vectors with threshold between r/2 and r. -/
def Level (ρ L α ν r : ℝ) (x : Fin n → ℝ) : Prop :=
  Incompressible α ν x ∧ r/2 ≤ threshold ρ L x ∧ threshold ρ L x ≤ r

/-- The probability of an event on m rows of length n. -/
def rowProbability (ρ δ : ℝ) (E : (Fin m → Fin n → Fin 3) → Prop) : ℝ :=
  ∑ W, if E W then ∏ i, ∏ j, entry ρ δ (W i j) else 0

/-- The probability of an event on a block with R rows and N columns. The sample lists
the columns. -/
def probability (R N : ℕ) (ρ δ : ℝ) (E : (Fin N → Fin R → Fin 3) → Prop) : ℝ :=
  ∑ X, if E X then ∏ j, ∏ i, entry ρ δ (X j i) else 0

/-! ## Translation to the library -/

section Bridge

open FiniteMath.Boundary FiniteMath.Review

theorem value_eq (a : Fin 3) : value a = (letter a : ℝ) := by
  fin_cases a <;> norm_num [value, letter]

theorem linear_eq (x : Fin n → ℝ) (y : Fin n → Fin 3) :
    linear x y = ∑ i, (vector y i : ℝ) * x i := by
  simp only [linear, value_eq, vector, mul_comm]

theorem atom_eq (ρ δ : ℝ) (x : Fin n → ℝ) (z : ℝ) :
    atom ρ δ x z = ExpansionInput.freshAtom ρ δ x z := by
  rw [← Input_atom]
  simp only [atom, linear_eq]
  rfl

theorem incompressible_iff {α ν : ℝ} {x : Fin n → ℝ} :
    Incompressible α ν x ↔ x ∈ Tikhomirov.Incomp n α ν := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨Tikhomirov.Compressible.mem_sphere_iff.mpr h, ?_⟩
    rintro ⟨_, y, hy, hxy⟩
    exact (h' y hy).not_ge hxy
  · rintro ⟨h, h'⟩
    refine ⟨Tikhomirov.Compressible.mem_sphere_iff.mp h, fun y hy => ?_⟩
    by_contra! hxy
    exact h' ⟨h, y, hy, hxy⟩

theorem incompressible_eq {α ν : ℝ} {x : Fin n → ℝ} :
    Incompressible α ν x ↔ FiniteMath.Review.ExpansionProjection.incompressible α ν x :=
  and_congr Real.sqrt_eq_one Iff.rfl

theorem concentration_eq (ρ : ℝ) (x : Fin n → ℝ) (r : ℝ) :
    concentration ρ x r = _root_.RareZero.ternaryLevy ρ x r := by
  unfold concentration _root_.RareZero.ternaryLevy Tikhomirov.levy
  congr 1
  funext z
  unfold Tikhomirov.prob
  rw [← (optWord n).sum_comp]
  refine sum_congr rfl fun y _ => ?_
  have h₁ : _root_.RareZero.ternarySum x (optWord n y) = linear x y := by
    simp only [_root_.RareZero.ternarySum, linear, optWord_apply, value_eq,
      ← ExpansionInput.value_eq, Input_value, mul_comm]
  have h₂ : _root_.RareZero.ternaryVec ρ (Fin n) (optWord n y) = ∏ i, entry ρ 0 (y i) := by
    change ∏ i, _root_.RareZero.ternary ρ (optWord n y i) = _
    refine prod_congr rfl fun i _ => ?_
    rw [optWord_apply]
    generalize y i = a
    fin_cases a <;> simp [entry, optLetter, _root_.RareZero.ternary] <;> ring
  dsimp only
  rw [h₁, h₂]
  by_cases h : |linear x y - z| ≤ r <;> simp [h, Tikhomirov.ind]

theorem threshold_eq (ρ L : ℝ) (x : Fin n → ℝ) :
    threshold ρ L x = _root_.RareZero.ternaryThreshold ρ x L := by
  rw [_root_.RareZero.ternaryThreshold_eq_sSup]
  simp only [threshold, concentration_eq]

theorem level_iff {ρ L α ν r : ℝ} {x : Fin n → ℝ} :
    Level ρ L α ν r x ↔ _root_.RareZero.Projection.OnLevel ρ L α ν r x := by
  simp only [Level, _root_.RareZero.Projection.OnLevel, incompressible_iff, threshold_eq]

/-- The same space in the Euclidean copy. -/
def lift (V : Submodule ℝ (Fin m → ℝ)) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  V.comap (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap

theorem mem_lift {V : Submodule ℝ (Fin m → ℝ)} {u : Fin m → ℝ} :
    WithLp.toLp 2 u ∈ lift V ↔ u ∈ V := Iff.rfl

theorem finrank_lift (V : Submodule ℝ (Fin m → ℝ)) :
    Module.finrank ℝ (lift V) = Module.finrank ℝ V :=
  by
  have h : lift V = V.map (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap := by
    ext u
    rw [Submodule.mem_map]
    constructor
    · intro hu
      exact ⟨WithLp.linearEquiv 2 ℝ (Fin m → ℝ) u, hu, LinearEquiv.symm_apply_apply _ _⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw
  rw [h]
  exact LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm V

theorem atom_smul (ρ δ : ℝ) (u : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℝ) :
    ExpansionInput.freshAtom ρ δ (c • u) (c * z) = ExpansionInput.freshAtom ρ δ u z := by
  rw [← Input_atom, ← Input_atom]
  refine sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum,
    mul_right_inj' hc]

theorem probability_eq (R N : ℕ) (ρ δ : ℝ) (E : (Fin N → Fin R → Fin 3) → Prop) :
    probability R N ρ δ E = prob (m := R) (l := N) ρ (pos ρ δ) (neg ρ δ) E := rfl

theorem rowProbability_eq (ρ δ : ℝ) (E : (Fin m → Fin n → Fin 3) → Prop) :
    rowProbability ρ δ E = prob (m := n) (l := m) ρ (pos ρ δ) (neg ρ δ) E := rfl

end Bridge

/-- Display (7.1), with the bound on the threshold before it. The window for ρ and the
constants L and C are fixed before the saving A. The onset in n may depend on A. -/
theorem net {α ν g : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hg : 1/2 < g) :
    ∃ w L C : ℝ, 0 < w ∧ 1 ≤ L ∧ 0 < C ∧ ∀ A : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ w →
        (∀ x : Fin n → ℝ, Incompressible α ν x → threshold ρ L x ≤ ν / Real.sqrt n) ∧
        ∀ r : ℝ, g^n ≤ r → r ≤ ν / Real.sqrt n →
          ∃ S : Finset (Fin n → ℝ), (∀ x ∈ S, Level ρ L α ν r x) ∧
            (∀ x, Level ρ L α ν r x → ∃ x' ∈ S, norm2 (x - x') ≤ 4 * r) ∧
            (S.card : ℝ) ≤ Real.exp (-(A*n)) * (C / r)^n := by
  obtain ⟨w, L, C, hw, hL, hC, h⟩ := _root_.RareZero.Projection.level_net hα hα' hν hν' hg
  refine ⟨w, L, C, hw, hL, hC, fun A => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h A
  filter_upwards [eventually_ge_atTop n₀] with n hn ρ hρ hρ'
  obtain ⟨h₁, h₂⟩ := hn₀ n hn ρ hρ hρ'
  refine ⟨fun x hx => ?_, fun r hr hr' => ?_⟩
  · rw [threshold_eq]
    exact h₁ x (incompressible_iff.mp hx)
  · obtain ⟨S, hS, hS', hc⟩ := h₂ r hr hr'
    exact ⟨S, fun x hx => level_iff.mpr (hS x hx), fun x hx => hS' x (level_iff.mp hx), hc⟩

/-! ## Lemma 5 for every bounded shape -/

/-- Lemma 5. The numbers of rows and columns differ by at most j, in either direction.
The window for ρ precedes the bound on nδ², the shape, the dimension of V and the base. -/
theorem prescribed {α ν η : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ ∀ (T : ℝ) (j k : ℕ) (ξ : ℝ), 0 < ξ → ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, m ≤ n+j → n ≤ m+j → ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → n*δ^2 ≤ T →
        ∀ V : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ V ≤ k →
          rowProbability (m := m) (n := n) ρ δ (fun W => ∃ x : Fin n → ℝ,
            Incompressible α ν x ∧ (fun i => linear x (W i)) ∈ V ∧
              ∃ z, (1/2+η)^n < atom ρ δ x z) ≤ ξ^n := by
  obtain ⟨w, hw, hw', h⟩ := FiniteMath.Boundary.two_projected_atoms hα hα' hν hν' hη
  refine ⟨w, hw, fun T j k ξ hξ => ?_⟩
  obtain ⟨N, hN, h⟩ := h (max T 0) (le_max_right _ _) j k ξ hξ
  filter_upwards [eventually_ge_atTop N, FiniteMath.Boundary.Square.eventually_bias_small T]
    with n hn hs m _ hj ρ δ hρ hρ' hδ V hV
  refine le_trans (le_of_eq ?_) (h n m hn (by omega) ρ δ hρ hρ' (hs δ hδ)
    (hδ.trans (le_max_left _ _)) (lift V) ((finrank_lift V).trans_le hV))
  rw [rowProbability_eq]
  refine FiniteMath.Boundary.prob_congr fun W => ?_
  have hlin (x : Fin n → ℝ) (i : Fin m) :
      FiniteMath.Review.ExpansionProjection.linear x
        (FiniteMath.Boundary.optBlock m n (FiniteMath.Boundary.transpose W) i) =
        linear x (W i) := by
    rw [linear_eq]
    exact FiniteMath.Boundary.Projection_linear x (W i)
  refine exists_congr fun x => and_congr incompressible_eq (and_congr ?_ ?_)
  · unfold FiniteMath.Review.ExpansionProjection.fits
    simp only [hlin]
    exact mem_lift.symm
  · refine exists_congr fun z => ?_
    rw [FiniteMath.Review.ExpansionProjection.atom_eq, atom_eq]

/-! ## Display (10.1) -/

/-- Display (10.1) for a prescribed space V. The support bound s is chosen before β,
before the bound J on the shifts of the dimensions and on dim V, and before V. -/
theorem long_relations (T ζ : ℝ) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ s : ℕ, ∀ β : ℝ, 1/2 < β → β < 1 → ∃ w : ℝ, 0 < w ∧ ∀ J : ℕ, ∀ᶠ t : ℕ in atTop,
      ∀ R N : ℕ, R ≤ t+J → t ≤ R+J → N ≤ t+J → t ≤ N+J →
      ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → t*δ^2 ≤ T →
        ∀ V : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ V ≤ J →
          probability R N ρ δ (fun X => ∃ x : Fin R → ℝ, s < support x ∧
            (fun j => linear x (X j)) ∈ V ∧ ∃ z, β^t < atom ρ δ x z) ≤ ζ^t := by
  obtain ⟨s, _, h⟩ := FiniteMath.Boundary.Prescribed.uniform_atoms
    (T := max T 0) (le_max_right _ _) hζ hζ'.le
  refine ⟨s, fun β hβ hβ' => ?_⟩
  obtain ⟨w, hw, hw', h⟩ := h β hβ hβ'
  refine ⟨w, hw, fun J => ?_⟩
  filter_upwards [h J, FiniteMath.Boundary.Square.eventually_bias_small T]
    with t ht hs R N hR hR' hN hN' ρ δ hρ hρ' hδ V hV
  have hs := hs δ hδ
  refine le_trans ?_ (ht R N J hR hR' hN hN' le_rfl ρ δ hρ hρ' hs
    (hδ.trans (le_max_left _ _)) (lift V) ((finrank_lift V).trans_le hV))
  rw [probability_eq]
  refine FiniteMath.Boundary.prob_mono hρ
    (FiniteMath.Boundary.pos_nonneg (hρ'.trans hw') hs)
    (FiniteMath.Boundary.neg_nonneg (hρ'.trans hw') hs) ?_
  rintro X ⟨u, hu, hV, z, hz⟩
  have hu₀ : u ≠ 0 := by
    rintro rfl
    simp [support] at hu
  have hp : 0 < ∑ i, u i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu₀
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩
  let c := (Real.sqrt (∑ i, u i ^ 2))⁻¹
  have hc : c ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hp)).ne'
  refine ⟨c • u, ?_, ?_, ?_, c * z, ?_⟩
  · simp only [c, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hp.le,
      ← mul_sum, inv_mul_cancel₀ hp.ne']
  · simpa [FiniteMath.Boundary.twoSupport, support, hc] using hu
  · have e : (fun j => ∑ i, (FiniteMath.Boundary.vector (X j) i : ℝ) * (c • u) i) =
        c • fun j => linear u (X j) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, linear_eq, mul_sum, mul_left_comm]
    rw [e]
    exact mem_lift.mpr (V.smul_mem c hV)
  · rwa [atom_smul ρ δ u hc, ← atom_eq]

end FiniteMath.Verification.ExpansionSteps
end
