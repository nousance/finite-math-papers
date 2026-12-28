module

public import Review.MarginGoodProof.OddRing
public import Review.MarginGoodProof.Pieces
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-! # Integral points of a rational subspace

A subspace of dimension d has at most g^d reductions modulo g = 2^t of vectors with odd
denominators. -/

noncomputable section
namespace MarginGain
open Finset MarginGood Module
open scoped Classical

lemma odd_of_val {q : ℚ} (hq : q ≠ 0) (h : 0 ≤ padicValRat 2 q) : q ∈ OddQ := by
  show Odd q.den
  by_contra hd
  rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hd
  have h1 : ¬ 2 ∣ q.num.natAbs := by
    intro h3
    have := Nat.dvd_gcd h3 hd
    rw [q.reduced] at this; omega
  have h4 : multiplicity 2 q.num.natAbs = 0 := multiplicity_eq_zero_of_not_dvd h1
  have h5 : multiplicity 2 q.den ≠ 0 := (dvd_iff_multiplicity_ne_zero q.den_ne_zero).1 hd
  unfold padicValRat padicValInt at h
  rw [h4] at h
  omega

/-- Some entry divides all the others in O. -/
lemma exists_top {ι : Type*} [Fintype ι] {u : ι → ℚ} (h : u ≠ 0) : ∃ i, u i ≠ 0 ∧ ∀ i', u i' / u i ∈ OddQ := by
  obtain ⟨i₀, h0⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi, hm⟩ := exists_min_image (univ.filter fun i => u i ≠ 0) (fun i => padicValRat 2 (u i))
    ⟨i₀, mem_filter.2 ⟨mem_univ _, h0⟩⟩
  have ui := (mem_filter.1 hi).2
  refine ⟨i, ui, fun i' => ?_⟩
  by_cases h' : u i' = 0
  · rw [h', zero_div]; exact OddQ.zero_mem
  · apply odd_of_val (div_ne_zero h' ui)
    rw [padicValRat.div h' ui]
    have := hm i' (mem_filter.2 ⟨mem_univ _, h'⟩)
    omega

variable {ι : Type*} [Fintype ι]

/-- The reductions modulo 2^t of the integral points of a subspace. -/
def points (t : ℕ) (S : Submodule ℚ (ι → ℚ)) : Finset (ι → ZMod (2 ^ t)) :=
  univ.filter fun ω => ∃ x : ι → OddQ, (fun i => (x i : ℚ)) ∈ S ∧ ω = fun i => red t (x i)

lemma mem_points {t : ℕ} {S : Submodule ℚ (ι → ℚ)} {ω : ι → ZMod (2 ^ t)} :
    ω ∈ points t S ↔ ∃ x : ι → OddQ, (fun i => (x i : ℚ)) ∈ S ∧ ω = fun i => red t (x i) := by
  unfold points; simp

theorem points_card (t : ℕ) (d : ℕ) (S : Submodule ℚ (ι → ℚ)) (hS : finrank ℚ S ≤ d) : #(points t S) ≤ (2 ^ t) ^ d := by
  induction d generalizing S with
  | zero =>
    have S0 : S = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [pow_zero]
    apply card_le_one.2
    intro a ha b hb
    obtain ⟨-, x, hx, rfl⟩ := mem_filter.1 ha
    obtain ⟨-, y, hy, rfl⟩ := mem_filter.1 hb
    rw [S0, Submodule.mem_bot] at hx hy
    funext i
    have h1 : x i = 0 := Subtype.ext (congrFun hx i)
    have h2 : y i = 0 := Subtype.ext (congrFun hy i)
    rw [h1, h2]
  | succ d ih =>
    by_cases h0 : S = ⊥
    · exact (ih S (by rw [h0]; simp)).trans (Nat.pow_le_pow_right (by positivity) (by omega))
    obtain ⟨u, uS, u0⟩ := (Submodule.ne_bot_iff S).1 h0
    obtain ⟨j, uj, hu⟩ := exists_top u0
    let w : ι → OddQ := fun i => ⟨u i / u j, hu i⟩
    have wS : (fun i => (w i : ℚ)) ∈ S := by
      have : (fun i => (w i : ℚ)) = (u j)⁻¹ • u := by funext i; simp [w, div_eq_inv_mul]
      rw [this]; exact S.smul_mem _ uS
    have wj : w j = 1 := Subtype.ext (by simp [w, uj])
    let S' : Submodule ℚ (ι → ℚ) := S ⊓ LinearMap.ker (LinearMap.proj j : (ι → ℚ) →ₗ[ℚ] ℚ)
    have lt : S' < S := by
      refine lt_of_le_of_ne inf_le_left fun e => ?_
      have : (fun i => (w i : ℚ)) ∈ S' := e ▸ wS
      have := (Submodule.mem_inf.1 this).2
      rw [LinearMap.mem_ker, LinearMap.proj_apply, wj] at this
      exact one_ne_zero this
    have r' := Submodule.finrank_lt_finrank_of_lt lt
    have sub : points t S ⊆ ((univ : Finset (ZMod (2 ^ t))) ×ˢ points t S').image
        fun q i => q.1 * red t (w i) + q.2 i := by
      intro ω hω
      obtain ⟨-, x, hx, rfl⟩ := mem_filter.1 hω
      refine mem_image.2 ⟨(red t (x j), fun i => red t (x i - x j * w i)), mem_product.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · refine mem_filter.2 ⟨mem_univ _, fun i => x i - x j * w i, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · have : (fun i => ((x i - x j * w i : OddQ) : ℚ)) = (fun i => (x i : ℚ)) - (x j : ℚ) • fun i => (w i : ℚ) := by
            funext i; simp
          rw [this]; exact S.sub_mem hx (S.smul_mem _ wS)
        · rw [LinearMap.mem_ker, LinearMap.proj_apply]
          show ((x j - x j * w j : OddQ) : ℚ) = 0
          rw [wj, mul_one, sub_self]; rfl
      · funext i
        simp only [map_sub, map_mul]; ring
    calc _ ≤ _ := (card_le_card sub).trans card_image_le
      _ = 2 ^ t * #(points t S') := by rw [card_product, card_univ, ZMod.card]
      _ ≤ 2 ^ t * (2 ^ t) ^ d := Nat.mul_le_mul_left _ (ih S' (by omega))
      _ = _ := by rw [pow_succ, mul_comm]

/-- Points with a prescribed sum, when the subspace contains the constants. -/
theorem points_sum {n : ℕ} (hn : 0 < n) (t d : ℕ) (S : Submodule ℚ (Fin n → ℚ)) (hS : finrank ℚ S ≤ d + 1) (one : (fun _ => 1) ∈ S)
    (z : ZMod (2 ^ t)) : #{ω ∈ points t S | ∑ i, ω i = z} ≤ n * (2 ^ t) ^ d := by
  have g0 : 0 < 2 ^ t := by positivity
  let f : (Fin n → ZMod (2 ^ t)) × ZMod (2 ^ t) → (Fin n → ZMod (2 ^ t)) := fun q i => q.1 i + q.2
  have key : #(({ω ∈ points t S | ∑ i, ω i = z} : Finset _) ×ˢ (univ : Finset (ZMod (2 ^ t)))) ≤ n * #(points t S) := by
    refine card_le_mul_card_image_of_maps_to (f := f) ?_ n ?_
    · rintro ⟨ω, x⟩ h
      obtain ⟨h1, -⟩ := mem_product.1 h
      obtain ⟨h2, -⟩ := mem_filter.1 h1
      obtain ⟨y, hy, rfl⟩ := mem_points.1 h2
      refine mem_points.2 ⟨fun i => y i + ((x.val : ℕ) : OddQ), ?_, ?_⟩
      · have : (fun i => ((y i + (x.val : OddQ) : OddQ) : ℚ)) = (fun i => (y i : ℚ)) + (x.val : ℚ) • fun _ => 1 := by
          funext i
          show ((y i + ((x.val : ℕ) : OddQ) : OddQ) : ℚ) = y i + (x.val : ℚ) * 1
          rw [mul_one]; rfl
        rw [this]; exact S.add_mem hy (S.smul_mem _ one)
      · funext i
        show red t (y i) + x = red t (y i + ((x.val : ℕ) : OddQ))
        rw [map_add, map_natCast, ZMod.natCast_zmod_val]
    · intro τ _
      have few := few_constants (r := 1) hn (fun _ => t) (fun _ => ∑ i, τ i - z)
      rw [pow_one] at few
      refine le_trans ?_ few
      refine le_trans (card_le_card_of_injOn (fun q (_ : Fin 1) => q.2) ?_ ?_) le_rfl
      · rintro ⟨ω, x⟩ h
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 h)
        obtain ⟨h3, -⟩ := mem_product.1 h1
        obtain ⟨-, h4⟩ := mem_filter.1 h3
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
        funext l
        simp only at h2 h4
        rw [← h2, ← h4]
        simp [f, sum_add_distrib]
      · rintro ⟨ω, x⟩ h ⟨ω', x'⟩ h' e
        have h2 := (mem_filter.1 (mem_coe.1 h)).2
        have h2' := (mem_filter.1 (mem_coe.1 h')).2
        have ex : x = x' := congrFun e 0
        subst ex
        have : ω = ω' := by
          funext i
          have := congrFun (h2.trans h2'.symm) i
          exact add_right_cancel this
        rw [this]
  rw [card_product, card_univ, ZMod.card] at key
  have := points_card t (d + 1) S hS
  apply Nat.le_of_mul_le_mul_right _ g0
  calc _ ≤ n * #(points t S) := key
    _ ≤ n * (2 ^ t) ^ (d + 1) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

end MarginGain
