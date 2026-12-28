module

public import Review.CorankFastProof.Pieces
public import Review.CorankFastProof.Delete

@[expose] public section

/-! # Few quiet lists exceed the mean

The prefix gives both a small high part of the density and its maximum. The final list then
smooths that part. -/

noncomputable section
namespace CorankFast
open Finset Smooth
open scoped BigOperators Classical ComplexConjugate

variable {G I : Type*} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {M m k L : ℕ} {U V s ε t : ℝ}

/-- Characters that are not of low order. -/
def highChars (G : Type*) [Fintype G] [AddCommGroup G] (L : ℕ) : Finset (AddChar G ℂ) :=
  univ.filter fun ψ => (2^L : ℕ) • ψ ≠ 0

/-- The two tests, for the prefix `x`, the final list `y` and the pivots `p`. -/
def calm (L : ℕ) (s q : ℝ) (p : Fin k → G) (x : I → G) (y : Fin m → G) : Prop :=
  (∑ ψ ∈ (highChars G L)ᶜ.erase 0,
    (∏ i, factor ψ (x i)) * (∏ i, factor ψ (y i)) * ∏ i, factor ψ (p i)) ≤ s ∧
  ∀ ψ ∈ highChars G L, ∏ i, factor ψ (x i) ≤ q

def exceeds (c : ℝ) (p : Fin k → G) (x : I → G) (y : Fin m → G) : Prop :=
  ∃ z, c < smear (smear (density (binarySum x)) (binarySum y)) (binarySum p) z

/-- Every partial list has bounded density. -/
def spread (c : I → Fin M) (U : ℝ) (x : I → G) : Prop :=
  ∀ j z, density (binarySum (sub (off c j) x)) z ≤ U

lemma high_sup (x : I → G) (hU : ∀ z, density (binarySum x) z ≤ U)
    (hV : 1 + U + #(highChars G L)ᶜ ≤ V) (z : G) :
    1 + ‖partial_ (density (binarySum x)) (highChars G L) z‖ ≤ V := by
  set f := density (binarySum x)
  have h1 : partial_ f (highChars G L) z = (f z : ℂ) - partial_ f (highChars G L)ᶜ z := by
    rw [← expand f z, partial_, partial_, partial_, ← sum_add_sum_compl (highChars G L)]
    ring
  have h2 : ‖partial_ f (highChars G L)ᶜ z‖ ≤ #(highChars G L)ᶜ := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_one, ← sum_const]
    apply sum_le_sum
    intro ψ _
    rw [norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one, norm_coeff]
    exact prod_le_one₀ (fun _ _ => factor_nonneg _ _) fun _ _ => factor_le_one _ _
  have h3 : ‖(f z : ℂ)‖ ≤ U := by
    rw [Complex.norm_real, Real.norm_of_nonneg (density_nonneg _ _)]
    exact hU z
  rw [h1]
  have := norm_sub_le (f z : ℂ) (partial_ f (highChars G L)ᶜ z)
  linarith

set_option maxHeartbeats 1000000 in
/-- For a fixed spread prefix, few final lists are calm and exceed the mean. -/
theorem fixed_prefix {e σ : ℕ} (hG : ∀ g : G, (2^e : ℕ) • g = 0) (c : I → Fin M) (hM : 0 < M)
    (hε : 0 < ε) (ht : 0 ≤ t) (hU : 0 < U) (hV : 1 + U + #(highChars G L)ᶜ ≤ V)
    (hsize : 2^(σ+1) ≤ (2:ℝ)^m * (ε/V)) (p : Fin k → G) (x : I → G) (hx : spread c U x) :
    pr (fun y : Fin m → G => calm L s (t^M) p x y ∧ exceeds (1 + s + 2*ε) p x y) ≤
      Fintype.card G * (2 * (t^2*(M*U)) * V / ε^3)^σ := by
  have hV0 : 0 < V := by
    have : (0:ℝ) ≤ #(highChars G L)ᶜ := Nat.cast_nonneg _
    linarith
  set f := density (binarySum x) with hf
  set H := highChars G L with hH
  by_cases hq : ∀ ψ ∈ H, ∏ i, factor ψ (x i) ≤ t^M
  swap
  · have h0 : pr (fun y : Fin m → G => calm L s (t^M) p x y ∧ exceeds (1 + s + 2*ε) p x y) = 0 := by
      unfold pr
      apply expect_eq_zero
      intro y _
      exact ite_eq_right fun h => hq h.1.2
    rw [h0]
    positivity
  have hsup : ∀ z, f z ≤ U := density_le_of_sub _ x (hx ⟨0, hM⟩)
  let F : G → ℝ := fun z => 1 + ‖partial_ f H z‖
  let ρ := Real.sqrt (t^2*(M*U)/V)
  have hρ : ρ^2 = t^2*(M*U)/V := Real.sq_sqrt (by positivity)
  have hmoment : 𝔼 z, (F z - 1)^2 ≤ ρ^2 * V := by
    rw [hρ, div_mul_cancel₀ _ hV0.ne']
    simp only [F, add_sub_cancel_left]
    rw [partial_mass]
    simp_rw [hf, norm_coeff, ← prod_pow]
    exact high_mass c hM x H ht hq hx
  have h0H : (0 : AddChar G ℂ) ∉ H := by simp [hH, highChars]
  have htail := final_tail (V := (binarySum : (Fin m → G) → Cube (Fin m) → G)) (ρ := ρ)
    (binary_tuple_bound hG σ) hV0 hε
    (by simpa [Cube, ZMod.card] using hsize) (f := F) (high_sup x hsup hV) hmoment
  refine (pr_mono ?_).trans (htail.trans (le_of_eq ?_))
  · rintro y ⟨hc, z, hz⟩
    obtain ⟨w, hw⟩ := excess_from_high (density_mean _) H h0H (binarySum y) (binarySum p) (s := s)
      (θ := 2*ε) (by
        refine le_trans (le_of_eq (sum_congr rfl fun ψ _ => ?_)) hc.1
        rw [norm_coeff, binary_spectrum, binary_spectrum]
        rfl) z hz
    refine ⟨w, ?_⟩
    have : smear F (binarySum y) w = 1 + smear (fun g => ‖partial_ f H g‖) (binarySum y) w := by
      simp only [smear, F]
      rw [expect_add_distrib, Fintype.expect_const]
    rw [this]
    linarith
  · congr 2
    rw [hρ]
    field_simp

/-- The prefix is spread except with small probability. -/
theorem spread_tail {e τ : ℕ} (hG : ∀ g : G, (2^e : ℕ) • g = 0) (c : I → Fin M) (hU : 0 < U)
    (hsize : ∀ j, 2^(τ+1) ≤ (2:ℝ)^(Fintype.card {i // off c j i}) * (U / Fintype.card G)) :
    pr (fun x : I → G => ¬ spread c U x) ≤ M * (Fintype.card G * (2/U)^τ) := by
  have h := pr_union (fun (x : I → G) (j : Fin M) =>
    ∃ z, U < density (binarySum (sub (off c j) x)) z) (b := Fintype.card G * (2/U)^τ)
    (fun j => by
      rw [pr_sub (off c j) (fun w : {i // off c j i} → G =>
        ∃ z, U < density (binarySum w) z)]
      exact initial_tail (V := (binarySum : ({i // off c j i} → G) → Cube {i // off c j i} → G))
        (binary_tuple_bound hG τ) hU (by simpa [Cube, ZMod.card] using hsize j))
  rw [Fintype.card_fin] at h
  refine (pr_mono fun x hx => ?_).trans h
  unfold spread at hx
  push Not at hx
  exact hx

/-- Both blocks together. -/
theorem overlap_pair {e σ τ : ℕ} (hG : ∀ g : G, (2^e : ℕ) • g = 0) (c : I → Fin M) (hM : 0 < M)
    (hε : 0 < ε) (ht : 0 ≤ t) (hU : 0 < U) (hV : 1 + U + #(highChars G L)ᶜ ≤ V)
    (hsize : 2^(σ+1) ≤ (2:ℝ)^m * (ε/V))
    (hsize' : ∀ j, 2^(τ+1) ≤ (2:ℝ)^(Fintype.card {i // off c j i}) * (U / Fintype.card G))
    (p : Fin k → G) :
    pr (fun w : (I → G) × (Fin m → G) =>
      calm L s (t^M) p w.1 w.2 ∧ exceeds (1 + s + 2*ε) p w.1 w.2) ≤
      M * (Fintype.card G * (2/U)^τ) +
        Fintype.card G * (2 * (t^2*(M*U)) * V / ε^3)^σ := by
  have hV0 : 0 < V := by
    have : (0:ℝ) ≤ #(highChars G L)ᶜ := Nat.cast_nonneg _
    linarith
  set B := Fintype.card G * (2 * (t^2*(M*U)) * V / ε^3)^σ
  have hB : 0 ≤ B := by positivity
  refine le_trans ?_ (add_le_add_left (spread_tail hG c hU hsize') B)
  rw [pr_prod, pr, ← Fintype.expect_const (ι := I → G) B, ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases hx : spread c U x
  · refine le_add_of_nonneg_of_le (flag_nonneg _) ?_
    exact fixed_prefix hG c hM hε ht hU hV hsize p x hx
  · rw [flag, ite_eq_left hx]
    exact (pr_le_one _).trans (le_add_of_nonneg_right hB)

end CorankFast
