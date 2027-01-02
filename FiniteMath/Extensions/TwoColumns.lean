module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
Finite pieces of the singular-square estimate in Appendix H of the
sign-rank probability paper. The lattice supplies a shortest positive
pairing and separation of the eligible lines. We count separated lines
and two-column completions. The weighted sum of witnessed moduli controls
this count. Uniform estimates on the atoms remain inputs.
-/
namespace TwoColumns

open Finset
noncomputable section

/-- Bézout applied to the two coefficients of the omitted columns. -/
theorem pairingDvd {a b j k : ℤ} (h : a * j + b * k = 0) :
    k ∣ a * (j.gcd k : ℤ) := by
  rw [Int.gcd_eq_gcd_ab]
  refine ⟨a * j.gcdB k - b * j.gcdA k, ?_⟩
  linear_combination j.gcdA k * h

/-- A positive pairing of size a permits a coefficient no larger
than a times the gcd of the two coefficients. -/
theorem coefficient_le {a b j k : ℤ} (ha : 0 < a) (hk : k ≠ 0)
    (h : a * j + b * k = 0) : k.natAbs ≤ a.natAbs * j.gcd k := by
  have hg : j.gcd k ≠ 0 := by
    intro he
    have hd := Int.gcd_dvd_right j k
    rw [he, Nat.cast_zero] at hd
    exact hk (zero_dvd_iff.mp hd)
  have hz : a * (j.gcd k : ℤ) ≠ 0 :=
    mul_ne_zero ha.ne' (by exact_mod_cast hg)
  have hle := Int.natAbs_le_of_dvd_ne_zero (pairingDvd h) hz
  rwa [Int.natAbs_mul, Int.natAbs_natCast] at hle

/-- Write X for the length of the shorter normal, A for the area
of the lattice, p for the distance to the exposed span and K for the
largest opposite coefficient. The height identity and the gcd bound
put the shorter normal in the prescribed disk. -/
theorem disk_bound {X A p a K g n : ℝ} (ha : 0 ≤ A)
    (hg : 0 ≤ g) (hk : 0 < K) (height : X * a = p * A) (coeff : K ≤ a * g)
    (orient : p * X ≤ n * K) : X ^ 2 ≤ A * n * g := by
  apply le_of_mul_le_mul_right _ hk
  calc
    X ^ 2 * K ≤ X ^ 2 * (a * g) := mul_le_mul_of_nonneg_left coeff (sq_nonneg X)
    _ = X * (X * a) * g := by ring
    _ = (p * X) * (A * g) := by rw [height]; ring
    _ ≤ (n * K) * (A * g) := mul_le_mul_of_nonneg_right orient (mul_nonneg ha hg)
    _ = A * n * g * K := by ring

/-- Assign each direction a representative angle scaled by the
radius-squared to area ratio. Spacing at least one then suffices.
There is no assumption on the order of the finite list. -/
theorem separated_count {ι : Type*} (lines : Finset ι) (t : ι → ℝ)
    (K : ℕ) (h0 : ∀ i ∈ lines, 0 ≤ t i) (hK : ∀ i ∈ lines, t i < K)
    (hsep : ∀ i ∈ lines, ∀ j ∈ lines, i ≠ j → 1 ≤ |t i - t j|) :
    lines.card ≤ K := by
  have hmap : Set.MapsTo (fun i => ⌊t i⌋₊) (↑lines) (↑(range K)) := by
    intro i hi
    apply mem_range.mpr
    have h : (⌊t i⌋₊ : ℝ) < K := lt_of_le_of_lt (Nat.floor_le (h0 i hi)) (hK i hi)
    exact_mod_cast h
  have hInj : Set.InjOn (fun i => ⌊t i⌋₊) (↑lines) := by
    intro i hi j hj hij
    change ⌊t i⌋₊ = ⌊t j⌋₊ at hij
    by_contra hne
    have hi₀ := Nat.floor_le (h0 i hi)
    have hi₁ := Nat.lt_floor_add_one (t i)
    have hj₀ := Nat.floor_le (h0 j hj)
    have hj₁ := Nat.lt_floor_add_one (t j)
    rw [hij] at hi₀ hi₁
    exact (not_lt_of_ge (hsep i hi j hj hne)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  simpa only [card_range] using card_le_card_of_injOn _ hmap hInj

variable {α ι β : Type*} [DecidableEq α]

/-- Tests are subsets of the same finite fresh-column space.
No disjointness among the directions is needed. -/
theorem double_count (lines : Finset ι) (hits : ι → Finset α) (K : ℕ)
    (h : ∀ i ∈ lines, (hits i).card ≤ K) :
    (lines.biUnion fun i => hits i ×ˢ hits i).card ≤ lines.card * K ^ 2 := by
  apply card_biUnion_le_card_mul
  intro i hi
  rw [card_product, pow_two]
  exact Nat.mul_le_mul (h i hi) (h i hi)

/-- The choice of tests can depend arbitrarily on the exposed block.
The sum is taken before division by the common sample size. -/
theorem sum_double_count (blocks : Finset β) (lines : β → Finset ι)
    (hits : β → ι → Finset α) (K : ℕ)
    (h : ∀ b ∈ blocks, ∀ i ∈ lines b, (hits b i).card ≤ K) :
    (∑ b ∈ blocks, ((lines b).biUnion fun i => hits b i ×ˢ hits b i).card) ≤
    (∑ b ∈ blocks, (lines b).card) * K ^ 2 := by
  rw [Finset.sum_mul]
  exact sum_le_sum fun b hb => double_count (lines b) (hits b) K (h b hb)

/-- For a fixed modulus, count the successful pairs of a block and
a vector. A successful block supplies every unit multiple of its
primitive relation. Each possible vector passes at most L blocks. -/
theorem modulus_count {γ : Type*} (blocks : Finset β) (vectors : Finset γ)
    (pass : β → γ → Prop) [∀ b i, Decidable (pass b i)]
    (U L : ℕ)
    (hm : ∀ b ∈ blocks, U ≤ (vectors.filter (pass b)).card)
    (hv : ∀ i ∈ vectors, (blocks.filter fun b => pass b i).card ≤ L) :
    blocks.card * U ≤ vectors.card * L := by
  calc
    blocks.card * U = ∑ _b ∈ blocks, U := by simp
    _ ≤ ∑ b ∈ blocks, (vectors.filter (pass b)).card :=
      sum_le_sum hm
    _ = ∑ i ∈ vectors, (blocks.filter fun b => pass b i).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _i ∈ vectors, L := sum_le_sum hv
    _ = vectors.card * L := by simp

/-- Charge G to one plus all witnessed moduli. The bound is for
unconditional blocks. It also works with an empty modulus list. -/
theorem modulus_sum (blocks : Finset β) (moduli : Finset ℕ)
    (G : β → ℕ) (found : β → ℕ → Prop) [∀ b a, Decidable (found b a)]
    (hg : ∀ b ∈ blocks, G b ≤ 1 ∨ G b ∈ moduli ∧ found b (G b)) :
    (∑ b ∈ blocks, G b) ≤
    blocks.card + ∑ a ∈ moduli, a * (blocks.filter fun b => found b a).card := by
  calc
    _ ≤ ∑ b ∈ blocks, (1 + ∑ a ∈ moduli, if found b a then a else 0) := by
      apply sum_le_sum
      intro b hb
      rcases hg b hb with h | ⟨ha, hf⟩
      · exact h.trans (Nat.le_add_right _ _)
      · have hl := single_le_sum (f := fun a => if found b a then a else 0)
          (fun i _ => Nat.zero_le _) ha
        rw [ite_eq_left hf] at hl
        exact hl.trans (Nat.le_add_left _ _)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := blocks) (t := moduli)]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      apply sum_congr rfl
      intro a _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Sum the double tests and the common-divisor charge over the
same block space, without conditioning on which columns were chosen. -/
theorem unconditional (blocks : Finset β) (moduli : Finset ℕ)
    (G : β → ℕ) (found : β → ℕ → Prop) [∀ b a, Decidable (found b a)]
    (lines : β → Finset ι) (hits : β → ι → Finset α) (R K : ℕ)
    (hg : ∀ b ∈ blocks, G b ≤ 1 ∨ G b ∈ moduli ∧ found b (G b))
    (hl : ∀ b ∈ blocks, (lines b).card ≤ R * G b)
    (hh : ∀ b ∈ blocks, ∀ i ∈ lines b, (hits b i).card ≤ K) :
    (∑ b ∈ blocks, ((lines b).biUnion fun i => hits b i ×ˢ hits b i).card) ≤
    R * (blocks.card + ∑ a ∈ moduli, a * (blocks.filter fun b => found b a).card)
        * K ^ 2 := by
  refine (sum_double_count blocks lines hits K hh).trans (Nat.mul_le_mul_right _ ?_)
  refine (sum_le_sum hl).trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left R (modulus_sum blocks moduli G found hg)

end
end TwoColumns
