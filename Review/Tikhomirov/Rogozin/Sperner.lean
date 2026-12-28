module

public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# The Sperner step of the Littlewood–Offord bound

`bsum a v = ∑ i, a_i [v_i]` is the value of a sum of 0/1 variables with real
coefficients at the outcome `v`. If a family of outcomes agrees outside a set
`A` of coordinates, every coefficient in `A` has absolute value at least
`r > 0`, and all the sums lie in one half-open interval of length `r`, then the
family has at most `choose #A (#A / 2)` members. This is Erdős's proof of the
Littlewood–Offord inequality: after flipping the coordinates with negative
coefficient the outcomes, read as subsets of `A`, form an antichain, and
Sperner's theorem (`IsAntichain.sperner`) applies.
-/

namespace Tikhomirov.Rogozin

open Finset

variable {ι : Type*} [Fintype ι]

/-- The sum `∑ i, a_i b_i` at the outcome `v` of the 0/1 variables `b_i`. -/
def bsum (a : ι → ℝ) (v : ι → Bool) : ℝ := ∑ i, if v i then a i else 0

/-- Two outcomes agree outside `A`; on `A` the second one contains the first
one after the coordinates with negative coefficient are flipped, strictly at
`i₀`. Then the second sum exceeds the first by at least `r`. -/
theorem bsum_add_le_of_flip {a : ι → ℝ} {r : ℝ} (A : Finset ι)
    (ha : ∀ i ∈ A, r ≤ |a i|) {v v' : ι → Bool}
    (hoff : ∀ i, i ∉ A → v i = v' i)
    (hsub : ∀ i ∈ A, (v i = true ↔ 0 < a i) → (v' i = true ↔ 0 < a i))
    {i₀ : ι} (hi₀ : i₀ ∈ A) (h1 : ¬(v i₀ = true ↔ 0 < a i₀))
    (h2 : v' i₀ = true ↔ 0 < a i₀) :
    bsum a v + r ≤ bsum a v' := by
  classical
  have key : ∀ i, (if v i then a i else 0) ≤ (if v' i then a i else 0) := by
    intro i
    by_cases hi : i ∈ A
    · by_cases hT : (v i = true ↔ 0 < a i)
      · have hT' := hsub i hi hT
        have hvv : v i = v' i := Bool.eq_iff_iff.mpr (hT.trans hT'.symm)
        rw [hvv]
      · by_cases hv : v i = true
        · have hneg : ¬ 0 < a i := fun h => hT ⟨fun _ => h, fun _ => hv⟩
          have hle : a i ≤ 0 := not_lt.mp hneg
          rw [ite_eq_left hv]
          split_ifs <;> linarith
        · have hpos : 0 < a i := by
            by_contra h
            exact hT ⟨fun h' => absurd h' hv, fun h' => absurd h' h⟩
          rw [ite_eq_right hv]
          split_ifs <;> linarith
    · rw [hoff i hi]
  have key0 : (if v i₀ then a i₀ else 0) + r ≤ (if v' i₀ then a i₀ else 0) := by
    have hr0 := ha i₀ hi₀
    by_cases hv : v i₀ = true
    · have hneg : ¬ 0 < a i₀ := fun h => h1 ⟨fun _ => h, fun _ => hv⟩
      have hv' : ¬ v' i₀ = true := fun h => hneg (h2.mp h)
      have habs : |a i₀| = -a i₀ := abs_of_nonpos (not_lt.mp hneg)
      rw [ite_eq_left hv, ite_eq_right hv']
      linarith
    · have hpos : 0 < a i₀ := by
        by_contra h
        exact h1 ⟨fun h' => absurd h' hv, fun h' => absurd h' h⟩
      have hv' : v' i₀ = true := h2.mpr hpos
      have habs : |a i₀| = a i₀ := abs_of_pos hpos
      rw [ite_eq_right hv, ite_eq_left hv']
      linarith
  have hsum : r ≤ ∑ i, ((if v' i then a i else 0) - (if v i then a i else 0)) :=
    calc r ≤ (if v' i₀ then a i₀ else 0) - (if v i₀ then a i₀ else 0) := by linarith
      _ ≤ ∑ i, ((if v' i then a i else 0) - (if v i then a i else 0)) :=
        Finset.single_le_sum
          (f := fun i => (if v' i then a i else 0) - (if v i then a i else 0))
          (fun i _ => sub_nonneg.mpr (key i)) (Finset.mem_univ i₀)
  rw [Finset.sum_sub_distrib] at hsum
  unfold bsum
  linarith

/-- **Littlewood–Offord via Sperner.** A family of outcomes that agree outside
`A`, with `|a i| ≥ r > 0` on `A`, whose sums lie in one interval `[x, x + r)`,
has at most `choose #A (#A / 2)` members. -/
theorem card_le_choose_of_agree_off {a : ι → ℝ} {r : ℝ} (A : Finset ι)
    (ha : ∀ i ∈ A, r ≤ |a i|) (x : ℝ) (𝒱 : Finset (ι → Bool))
    (hagree : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, ∀ i, i ∉ A → v i = v' i)
    (hI : ∀ v ∈ 𝒱, x ≤ bsum a v ∧ bsum a v < x + r) :
    #𝒱 ≤ (#A).choose (#A / 2) := by
  classical
  let T : (ι → Bool) → Finset A :=
    fun v => univ.filter (fun i : A => (v i = true ↔ 0 < a i))
  have hmemT : ∀ (v : ι → Bool) (i : A), i ∈ T v ↔ (v i = true ↔ 0 < a i) := by
    intro v i
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hinj : Set.InjOn T (𝒱 : Set (ι → Bool)) := by
    intro v hv v' hv' hTT
    funext i
    by_cases hi : i ∈ A
    · have h := hmemT v ⟨i, hi⟩
      have h' := hmemT v' ⟨i, hi⟩
      rw [hTT] at h
      have hh : (v i = true ↔ 0 < a i) ↔ (v' i = true ↔ 0 < a i) := h.symm.trans h'
      exact Bool.eq_iff_iff.mpr (by tauto)
    · exact hagree v hv v' hv' i hi
  have hanti : IsAntichain (· ⊆ ·) ((𝒱.image T : Finset (Finset A)) : Set (Finset A)) := by
    intro s hs s' hs' hne hsub
    rw [Finset.mem_coe, Finset.mem_image] at hs hs'
    obtain ⟨v, hv, rfl⟩ := hs
    obtain ⟨v', hv', rfl⟩ := hs'
    obtain ⟨i₀, hi₀', hi₀⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hgap := bsum_add_le_of_flip A ha (v := v) (v' := v') (hagree v hv v' hv')
      (fun i hi hT => (hmemT v' ⟨i, hi⟩).mp (hsub ((hmemT v ⟨i, hi⟩).mpr hT)))
      i₀.2 (fun h => hi₀ ((hmemT v i₀).mpr h)) ((hmemT v' i₀).mp hi₀')
    have h1 := (hI v hv).1
    have h2 := (hI v' hv').2
    linarith
  calc #𝒱 = #(𝒱.image T) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fintype.card A).choose (Fintype.card A / 2) := hanti.sperner
    _ = (#A).choose (#A / 2) := by rw [Fintype.card_coe]

end Tikhomirov.Rogozin
