module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section

noncomputable section
namespace FiniteMath.Review.ExpansionIndex.Characters

/-- Number of elements of a character group whose orders are at most the real cutoff B. -/
def characterCount (G : Type*) [CommGroup G] (B : ℝ) : ℕ :=
  Nat.card {χ : G // (orderOf χ : ℝ) ≤ B}

/-- The full subgroup of characters killed by two. -/
def parityKernel (G : Type*) [CommGroup G] : Subgroup G :=
  (powMonoidHom 2 : G →* G).ker

variable {G : Type*} [CommGroup G]

/-- The two counts of cosets used to compute the size of a product subgroup. -/
theorem card_sup_mul_card_inf (C K : Subgroup G) :
    Nat.card ↥(C ⊔ K) * Nat.card ↥(C ⊓ K) = Nat.card C * Nat.card K := by
  have h := K.relIndex_mul_card (C ⊔ K)
  rw [Subgroup.relIndex_sup_right, inf_of_le_left le_sup_right] at h
  rw [← h, mul_right_comm, inf_comm C K, Subgroup.relIndex_mul_card]

/-- Every product in the generated subgroup has order dividing twice the cyclic order. -/
theorem product_order_dvd (χ : G) (K : Subgroup G) (hK : ∀ k ∈ K, k ^ 2 = 1)
    {x : G} (hx : x ∈ Subgroup.zpowers χ ⊔ K) :
    orderOf x ∣ 2 * orderOf χ := by
  obtain ⟨y, hy, k, hk, rfl⟩ := Subgroup.mem_sup.mp hx
  have hy' : y ^ orderOf χ = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers hy)
  rw [orderOf_dvd_iff_pow_eq_one, mul_pow, pow_mul k, hK k hk, one_pow, mul_one,
    mul_comm 2, pow_mul, hy', one_pow]

variable [Finite G]

/-- A cyclic subgroup meets any subgroup killed by two in at most two elements. -/
theorem cyclic_intersection_le_two (χ : G) (K : Subgroup G) (hK : ∀ k ∈ K, k ^ 2 = 1) :
    Nat.card ↥(Subgroup.zpowers χ ⊓ K) ≤ 2 := by
  let D := Subgroup.zpowers χ ⊓ K
  have hD : IsCyclic D := Subgroup.isCyclic_of_le (show D ≤ Subgroup.zpowers χ from inf_le_left)
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hD
  change Nat.card D ≤ 2
  rw [← hg]
  apply orderOf_le_of_pow_eq_one zero_lt_two
  apply Subtype.ext
  exact hK g (Subgroup.mem_inf.mp g.property).2

/-- With a character of order h, the count up to any B ≥ 2h is at least h times
half the size of K. The factor two is on the right to avoid rounding. -/
theorem character_count_of_order (χ : G) {h : ℕ} (hχ : orderOf χ = h)
    (K : Subgroup G) (hK : ∀ k ∈ K, k ^ 2 = 1) {B : ℝ} (hB : 2 * (h : ℝ) ≤ B) :
    h * Nat.card K ≤ 2 * characterCount G B := by
  let P := Subgroup.zpowers χ ⊔ K
  have hsmall (x : P) : (orderOf (x : G) : ℝ) ≤ B := by
    have hdiv := product_order_dvd χ K hK x.property
    have hle := Nat.le_of_dvd (Nat.mul_pos zero_lt_two (orderOf_pos χ)) hdiv
    have hcast : (orderOf (x : G) : ℝ) ≤ ((2 * orderOf χ : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    rw [Nat.cast_mul, Nat.cast_ofNat, hχ] at hcast
    exact hcast.trans hB
  have hsize : Nat.card P ≤ characterCount G B := by
    unfold characterCount
    apply Nat.card_le_card_of_injective (fun x : P => ⟨(x : G), hsmall x⟩)
    exact fun _ _ hxy => Subtype.ext (Subtype.mk.inj hxy)
  calc
    h * Nat.card K = Nat.card ↥(Subgroup.zpowers χ) * Nat.card K := by
      rw [Nat.card_zpowers, hχ]
    _ = Nat.card P * Nat.card ↥(Subgroup.zpowers χ ⊓ K) :=
      (card_sup_mul_card_inf (Subgroup.zpowers χ) K).symm
    _ ≤ characterCount G B * 2 := Nat.mul_le_mul hsize (cyclic_intersection_le_two χ K hK)
    _ = 2 * characterCount G B := mul_comm _ _

/-- A large integer with all prime divisors at most z has a divisor in [z, z²].
Take the least divisor at least z, then remove a prime from it. -/
theorem exists_intermediate_divisor {E : ℕ} {z : ℝ} (hz : 1 ≤ z) (hE : z ≤ (E : ℝ))
    (hprime : ∀ p : ℕ, p.Prime → p ∣ E → (p : ℝ) ≤ z) :
    ∃ h : ℕ, h ∣ E ∧ z ≤ (h : ℝ) ∧ (h : ℝ) ≤ z ^ 2 := by
  classical
  have hex : ∃ h : ℕ, h ∣ E ∧ z ≤ (h : ℝ) := ⟨E, dvd_refl _, hE⟩
  let h := Nat.find hex
  have hs : h ∣ E ∧ z ≤ (h : ℝ) := Nat.find_spec hex
  refine ⟨h, hs.1, hs.2, ?_⟩
  by_cases h1 : h = 1
  · rw [h1, Nat.cast_one]
    exact one_le_pow₀ hz
  have hpos : 0 < h := Nat.cast_pos.mp ((zero_lt_one.trans_le hz).trans_le hs.2)
  obtain ⟨p, hp, hph⟩ := Nat.exists_prime_and_dvd h1
  have hpart : ((h / p : ℕ) : ℝ) < z := by
    apply lt_of_not_ge
    intro hzpart
    exact Nat.find_min hex (Nat.div_lt_self hpos hp.one_lt)
      ⟨(Nat.div_dvd_of_dvd hph).trans hs.1, hzpart⟩
  calc
    (h : ℝ) = (p : ℝ) * ((h / p : ℕ) : ℝ) := by rw [← Nat.cast_mul, Nat.mul_div_cancel' hph]
    _ ≤ z * z := mul_le_mul (hprime p hp (hph.trans hs.1)) hpart.le
      (Nat.cast_nonneg _) (zero_le_one.trans hz)
    _ = z ^ 2 := (pow_two z).symm

/-- The group exponent is attained, and powering a witness realizes the intermediate divisor. -/
theorem exists_intermediate_order {z : ℝ} (hz : 1 ≤ z)
    (hE : z ≤ (Monoid.exponent G : ℝ))
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Monoid.exponent G → (p : ℝ) ≤ z) :
    ∃ χ : G, z ≤ (orderOf χ : ℝ) ∧ (orderOf χ : ℝ) ≤ z ^ 2 := by
  obtain ⟨h, hd, hlo, hhi⟩ := exists_intermediate_divisor hz hE hprime
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (G := G) Monoid.ExponentExists.of_finite
  rw [← hg] at hd
  refine ⟨g ^ (orderOf g / h), ?_⟩
  rw [orderOf_pow_orderOf_div (orderOf_pos g).ne' hd]
  exact ⟨hlo, hhi⟩

/-- The normalized count implied by a lower bound on the exponent and an upper bound
on all its prime divisors. The cutoff and threshold can both be nonintegral. -/
theorem character_ratio_of_exponent (K : Subgroup G) (hK : ∀ k ∈ K, k ^ 2 = 1)
    {z B : ℝ} (hz : 1 ≤ z) (hE : z ≤ (Monoid.exponent G : ℝ))
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Monoid.exponent G → (p : ℝ) ≤ z)
    (hB : 2 * z ^ 2 ≤ B) :
    z / 2 ≤ (characterCount G B : ℝ) / (Nat.card K : ℝ) := by
  obtain ⟨χ, hlo, hhi⟩ := exists_intermediate_order hz hE hprime
  have hbound := (mul_le_mul_of_nonneg_left hhi zero_le_two).trans hB
  have hc := character_count_of_order χ rfl K hK hbound
  have hc' : ((orderOf χ * Nat.card K : ℕ) : ℝ) ≤ ((2 * characterCount G B : ℕ) : ℝ) :=
    Nat.cast_le.mpr hc
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hc'
  have hkpos : (0 : ℝ) < Nat.card K := Nat.cast_pos.mpr Nat.card_pos
  rw [div_le_div_iff₀ zero_lt_two hkpos, mul_comm _ (2 : ℝ)]
  exact (mul_le_mul_of_nonneg_right hlo hkpos.le).trans hc'

/-- Specialization to the full parity kernel and the prime exclusion on group size. -/
theorem parity_kernel_lower_bound {z B : ℝ} (hz : 1 ≤ z)
    (hE : z ≤ (Monoid.exponent G : ℝ))
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → (p : ℝ) ≤ z)
    (hB : 2 * z ^ 2 ≤ B) :
    z / 2 ≤ (characterCount G B : ℝ) / (Nat.card (parityKernel G) : ℝ) := by
  apply character_ratio_of_exponent (parityKernel G) (fun _ hk => hk) hz hE _ hB
  exact fun p hp hd => hprime p hp (hd.trans Group.exponent_dvd_nat_card)

/-- The finite additive group and its multiplicative group of complex characters
have the same exponent. Separation by characters gives the reverse divisibility. -/
theorem complex_character_exponent (A : Type*) [AddCommGroup A] [Finite A] :
    Monoid.exponent (AddChar A ℂ) = AddMonoid.exponent A := by
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro χ
    apply DFunLike.ext
    intro a
    change χ a ^ AddMonoid.exponent A = 1
    rw [← AddChar.map_nsmul_eq_pow, AddMonoid.exponent_nsmul_eq_zero, χ.map_zero_eq_one]
  · rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    intro a
    apply AddChar.forall_apply_eq_zero.mp
    intro χ
    rw [AddChar.map_nsmul_eq_pow]
    exact congrArg (fun ψ : AddChar A ℂ => ψ a) (Monoid.pow_exponent_eq_one χ)

/-- Applied to the finite additive quotient itself. Both numerical hypotheses refer
to the original group, while the conclusion counts its complex characters. -/
theorem complex_character_lower_bound (A : Type*) [AddCommGroup A] [Finite A]
    {z B : ℝ} (hz : 1 ≤ z) (hE : z ≤ (AddMonoid.exponent A : ℝ))
    (hprime : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → (p : ℝ) ≤ z)
    (hB : 2 * z ^ 2 ≤ B) :
    z / 2 ≤ (characterCount (AddChar A ℂ) B : ℝ) /
      (Nat.card (parityKernel (AddChar A ℂ)) : ℝ) := by
  apply character_ratio_of_exponent (parityKernel (AddChar A ℂ)) (fun _ hk => hk) hz _ _ hB
  · rwa [complex_character_exponent]
  · intro p hp hd
    rw [complex_character_exponent] at hd
    exact hprime p hp (hd.trans AddGroup.exponent_dvd_nat_card)

#print axioms card_sup_mul_card_inf
#print axioms product_order_dvd
#print axioms cyclic_intersection_le_two
#print axioms character_count_of_order
#print axioms exists_intermediate_divisor
#print axioms exists_intermediate_order
#print axioms character_ratio_of_exponent
#print axioms parity_kernel_lower_bound
#print axioms complex_character_exponent
#print axioms complex_character_lower_bound

end FiniteMath.Review.ExpansionIndex.Characters
end
