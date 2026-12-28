module

public import FiniteMath.FiniteLaw.JSSMassMeans
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Data.Fintype.Order

@[expose] public section

/-!
# Strict finite permutation moments

The equality case in the integer Young inequality identifies precisely the
permutations preserving a finite law. A finite family of permutations then
has a common positive loss away from those symmetries. These are the finite
ingredients of the ambient-dimension-independent subspace gap.
-/

noncomputable section
namespace JSS.Extremizer
open Finset
open scoped Classical

theorem amgm_equality {J : Type*} [Fintype J] {k : ℕ} (hk : 0 < k)
    (hc : Fintype.card J = k) (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (he : (k : ℝ) * (∏ j, x j) = ∑ j, x j ^ k) :
    ∀ i j, x i = x j := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : ∀ i ∈ (univ : Finset J), 0 < (k : ℝ)⁻¹ :=
    fun _ _ => inv_pos.mpr hk'
  have hs : (∑ _j : J, (k : ℝ)⁻¹) = 1 := by simp [hc, hk'.ne']
  have hpow (j : J) : (x j ^ k) ^ (k : ℝ)⁻¹ = x j :=
    Real.pow_rpow_inv_natCast (hx j) hk.ne'
  have he' : (∏ j, x j) = (k : ℝ)⁻¹ * ∑ j, x j ^ k := by
    rw [← he]
    simp [hk'.ne']
  have hew : (∏ j, (x j ^ k) ^ (k : ℝ)⁻¹) =
      ∑ j, (k : ℝ)⁻¹ * x j ^ k := by
    simpa only [hpow, ← mul_sum] using he'
  have hh := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ
    (fun _ : J => (k : ℝ)⁻¹) (fun j => x j ^ k) hw hs
    (fun j _ => pow_nonneg (hx j) _)).mp hew
  intro i j
  exact (pow_left_inj₀ (hx i) (hx j) hk.ne').mp (hh i (mem_univ _) j (mem_univ _))

theorem young_eq_iff {j : ℕ} (hj : 0 < j) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((j : ℝ) + 1) * (x * y ^ j) = x ^ (j + 1) + j * y ^ (j + 1) ↔ x = y := by
  constructor
  · intro he
    let u : Unit ⊕ Fin j → ℝ := Sum.elim (fun _ => x) (fun _ => y)
    have hu : ∀ i, 0 ≤ u i := by
      rintro (_ | _) <;> assumption
    have hc : Fintype.card (Unit ⊕ Fin j) = j + 1 := by simp [Nat.add_comm]
    have he' : ((j + 1 : ℕ) : ℝ) * (∏ i, u i) = ∑ i, u i ^ (j + 1) := by
      simpa [u, Fintype.prod_sum_type, Fintype.sum_sum_type] using he
    exact amgm_equality (Nat.succ_pos j) hc u hu he' (Sum.inl ()) (Sum.inr ⟨0, hj⟩)
  · rintro rfl
    rw [pow_succ]
    ring

theorem young_lt {j : ℕ} (hj : 0 < j) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    ((j : ℝ) + 1) * (x * y ^ j) < x ^ (j + 1) + j * y ^ (j + 1) :=
  lt_of_le_of_ne (JSS.sparse_young j hx hy)
    (fun he => hne ((young_eq_iff hj hx hy).mp he))

def collision {A : Type*} [Fintype A] (μ : A → ℝ) (j : ℕ) : ℝ :=
  ∑ x, μ x ^ (j + 1)

def permutationMoment {A : Type*} [Fintype A] (μ : A → ℝ)
    (e : A ≃ A) (j : ℕ) : ℝ :=
  ∑ x, μ x * μ (e x) ^ j

def Preserves {A : Type*} (μ : A → ℝ) (e : A ≃ A) : Prop :=
  ∀ x, μ (e x) = μ x

theorem permutation_moment_le {A : Type*} [Fintype A] (μ : A → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (e : A ≃ A) (j : ℕ) :
    permutationMoment μ e j ≤ collision μ j := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  apply le_of_mul_le_mul_left _ hj
  have he : (∑ x, μ (e x) ^ (j + 1)) = ∑ x, μ x ^ (j + 1) :=
    e.sum_comp (fun x => μ x ^ (j + 1))
  calc
    ((j : ℝ) + 1) * permutationMoment μ e j =
        ∑ x, ((j : ℝ) + 1) * (μ x * μ (e x) ^ j) := by
      rw [permutationMoment, mul_sum]
    _ ≤ ∑ x, (μ x ^ (j + 1) + j * μ (e x) ^ (j + 1)) :=
      sum_le_sum (fun x _ => JSS.sparse_young j (hμ x) (hμ (e x)))
    _ = ((j : ℝ) + 1) * collision μ j := by
      rw [sum_add_distrib, ← mul_sum, he]
      unfold collision
      ring

theorem permutation_moment_lt {A : Type*} [Fintype A] (μ : A → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (e : A ≃ A) {j : ℕ} (hj : 0 < j)
    (hne : ¬ Preserves μ e) : permutationMoment μ e j < collision μ j := by
  have hj' : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  apply lt_of_mul_lt_mul_left _ hj'.le
  have he : (∑ x, μ (e x) ^ (j + 1)) = ∑ x, μ x ^ (j + 1) :=
    e.sum_comp (fun x => μ x ^ (j + 1))
  have hex : ∃ x, μ x ≠ μ (e x) := by
    by_contra! hn
    exact hne (fun x => (hn x).symm)
  obtain ⟨x, hx⟩ := hex
  calc
    ((j : ℝ) + 1) * permutationMoment μ e j =
        ∑ x, ((j : ℝ) + 1) * (μ x * μ (e x) ^ j) := by
      rw [permutationMoment, mul_sum]
    _ < ∑ x, (μ x ^ (j + 1) + j * μ (e x) ^ (j + 1)) := by
      exact sum_lt_sum (fun y _ => JSS.sparse_young j (hμ y) (hμ (e y)))
        ⟨x, mem_univ _, young_lt hj (hμ x) (hμ (e x)) hx⟩
    _ = ((j : ℝ) + 1) * collision μ j := by
      rw [sum_add_distrib, ← mul_sum, he]
      unfold collision
      ring

theorem permutation_moment_eq_iff {A : Type*} [Fintype A] (μ : A → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (e : A ≃ A) {j : ℕ} (hj : 0 < j) :
    permutationMoment μ e j = collision μ j ↔ Preserves μ e := by
  constructor
  · intro he
    by_contra hn
    exact (permutation_moment_lt μ hμ e hj hn).ne he
  · intro hp
    unfold permutationMoment collision
    apply sum_congr rfl
    intro x _
    rw [hp x, pow_succ']

/-- Choose the largest bad value in a finite family. If there are no bad
members the numerical choice is immaterial and one may take one. -/
theorem finite_strict_gap {B : Type*} [Fintype B] (v : B → ℝ) (C : ℝ)
    (good : B → Prop) (hstrict : ∀ b, ¬ good b → v b < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, ¬ good b → v b ≤ C - δ := by
  classical
  let bad := univ.filter (fun b => ¬ good b)
  by_cases hb : bad.Nonempty
  · obtain ⟨b, hmem, hmax⟩ := exists_max_image bad v hb
    have hbad : ¬ good b := (mem_filter.mp hmem).2
    refine ⟨C - v b, sub_pos.mpr (hstrict b hbad), ?_⟩
    intro a ha
    have hle := hmax a (mem_filter.mpr ⟨mem_univ _, ha⟩)
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro b hbad
    exact (hb ⟨b, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩).elim

/-- A finite family of permutations has a uniform positive moment loss
away from law-preserving permutations. No minimum atom is required. -/
theorem finite_permutation_gap {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x) (e : B → A ≃ A) {j : ℕ} (hj : 0 < j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, ¬ Preserves μ (e b) →
      permutationMoment μ (e b) j ≤ collision μ j - δ :=
  finite_strict_gap (fun b => permutationMoment μ (e b) j) (collision μ j)
    (fun b => Preserves μ (e b)) (fun b hb => permutation_moment_lt μ hμ (e b) hj hb)

section PrimeField
variable {q : ℕ} [Fact q.Prime]

/-- All invertible affine maps, indexed by a finite type. -/
def affine (a : (ZMod q)ˣ) (b : ZMod q) : ZMod q ≃ ZMod q :=
  (Equiv.mulLeft₀ (a : ZMod q) a.ne_zero).trans (Equiv.addRight b)

@[simp] theorem affine_apply (a : (ZMod q)ˣ) (b x : ZMod q) :
    affine a b x = (a : ZMod q) * x + b := rfl

theorem affine_gap (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x) {j : ℕ} (hj : 0 < j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : (ZMod q)ˣ) (b : ZMod q),
      ¬ Preserves μ (affine a b) →
      (∑ x, μ x * μ ((a : ZMod q) * x + b) ^ j) ≤ collision μ j - δ := by
  obtain ⟨δ, hδ, hgap⟩ := finite_permutation_gap μ hμ
    (fun z : (ZMod q)ˣ × ZMod q => affine z.1 z.2) hj
  exact ⟨δ, hδ, fun a b hb => hgap (a, b) hb⟩

private theorem periodic_nat (μ : ZMod q → ℝ) (t : ZMod q)
    (h : ∀ x, μ (x + t) = μ x) (n : ℕ) (x : ZMod q) :
    μ (x + (n : ZMod q) * t) = μ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]

/-- A nonzero additive period on the prime cyclic field makes a function
constant. This is the exact use of primality in translation uniqueness. -/
theorem constant_of_period (μ : ZMod q → ℝ) {t : ZMod q} (ht : t ≠ 0)
    (h : ∀ x, μ (x + t) = μ x) : ∀ x y, μ x = μ y := by
  intro x y
  have he := periodic_nat μ t h ((y - x) / t).val x
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht, add_sub_cancel] at he
  exact he.symm

/-- There is at most one law-preserving translation for a fixed multiplier.
Nonconstancy as a function on the entire field is enough; proper nonempty
support is one sufficient condition. -/
theorem affine_translation_unique (μ : ZMod q → ℝ)
    (hn : ∃ x y, μ x ≠ μ y) (a : (ZMod q)ˣ) {b c : ZMod q}
    (hb : Preserves μ (affine a b)) (hc : Preserves μ (affine a c)) : b = c := by
  by_contra hbc
  have ht : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbc)
  have hp : ∀ y, μ (y + (c - b)) = μ y := by
    intro y
    obtain ⟨x, rfl⟩ := (affine a b).surjective y
    have he : affine a b x + (c - b) = affine a c x := by
      simp only [affine_apply]
      ring
    rw [he, hc x, hb x]
  obtain ⟨x, y, hxy⟩ := hn
  exact hxy (constant_of_period μ ht hp x y)

end PrimeField

/-- The total weight of a set with at most one element is no larger than
the largest allowed atom. -/
theorem unique_mass_le {A : Type*} [Fintype A] (p : A → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hp : ∀ a, p a ≤ ρ) (good : A → Prop)
    (hu : ∀ a b, good a → good b → a = b) :
    (∑ a, if good a then p a else 0) ≤ ρ := by
  classical
  by_cases hg : ∃ a, good a
  · obtain ⟨a, ha⟩ := hg
    have he : (∑ b, if good b then p b else 0) = p a := by
      rw [sum_eq_single a]
      · simp [ha]
      · intro b _ hba
        exact ite_eq_right (fun hb => hba (hu b a hb ha))
      · simp
    rw [he]
    exact hp a
  · have hn : ∀ a, ¬ good a := by simpa using hg
    simpa [hn] using hρ

/-- If a finite mixture can use an exceptional value with probability at
most ρ, its uniform pointwise loss δ survives with factor 1-ρ. -/
theorem mixture_gap {A : Type*} [Fintype A] (p v : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (good : A → Prop) {C δ ρ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ a, v a ≤ if good a then C else C - δ)
    (hg : (∑ a, if good a then p a else 0) ≤ ρ) :
    (∑ a, p a * v a) ≤ C - (1 - ρ) * δ := by
  classical
  calc
    (∑ a, p a * v a) ≤ ∑ a, p a * (if good a then C else C - δ) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hv a) (hp a))
    _ = C - δ + δ * ∑ a, if good a then p a else 0 := by
      have he (a : A) : p a * (if good a then C else C - δ) =
          p a * (C - δ) + δ * (if good a then p a else 0) := by
        split <;> ring
      simp_rw [he]
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, hs, one_mul]
    _ ≤ C - δ + δ * ρ := by linarith [mul_le_mul_of_nonneg_left hg hδ]
    _ = C - (1 - ρ) * δ := by ring

end JSS.Extremizer
