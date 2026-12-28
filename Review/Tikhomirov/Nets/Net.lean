module

public import Review.Tikhomirov.Nets.Separated
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Nets inside bounded sets (N2)

Deterministic net existence for Tikhomirov, "Singularity of random Bernoulli
matrices". Nothing here is probabilistic. Throughout, "`N` is an `ε`-net of
`S`" is spelled out: `↑N ⊆ S` and `∀ x ∈ S, ∃ y ∈ N, ‖x - y‖ < ε` (strict
inequality; this implies the form with `≤`).

* `exists_maximal_separated`: in any normed group, if every finite
  `ε`-separated subset of `S` has at most `B` points, then `S` contains a
  finite `ε`-separated subset `N` that is an `ε`-net of `S` (a separated
  subset of maximal cardinality).
* `exists_net`: a subset `S` of the closed ball of radius `R` of a
  finite-dimensional real normed space `E` has an `ε`-net `N ⊆ S` with
  `N.card ≤ (1 + 2 R / ε) ^ finrank ℝ E`.
* `exists_net_of_mem`: the same with exponent `finrank ℝ W` when `S` lies in a
  finite-dimensional subspace `W`.
* `exists_sphere_net`, `exists_sphere_net_fin`, `exists_sphere_net_fin_three`:
  nets of the unit sphere of `EuclideanSpace ℝ ι` contained in the sphere, of
  cardinality at most `(1 + 2 / ε) ^ card ι`, resp. `(1 + 2 / ε) ^ n` and
  (for `ε ≤ 1`) `(3 / ε) ^ n` for `ι = Fin n`.
-/

namespace Tikhomirov.Nets

open Module

/-- A separated subset of maximal cardinality is a net. If every finite
`ε`-separated subset of `S` has at most `B` points, there is a finite
`ε`-separated `N ⊆ S` such that every point of `S` is at distance `< ε` from a
point of `N`. -/
theorem exists_maximal_separated {E : Type*} [NormedAddCommGroup E] {ε : ℝ} (hε : 0 < ε)
    (S : Set E) (B : ℕ)
    (hB : ∀ s : Finset E, (↑s : Set E) ⊆ S → (∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖) →
      s.card ≤ B) :
    ∃ N : Finset E, (↑N : Set E) ⊆ S ∧ (∀ c ∈ N, ∀ d ∈ N, c ≠ d → ε ≤ ‖c - d‖) ∧
      ∀ x ∈ S, ∃ y ∈ N, ‖x - y‖ < ε := by
  classical
  let P : ℕ → Prop := fun k => ∃ s : Finset E, (↑s : Set E) ⊆ S ∧
    (∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖) ∧ s.card = k
  have h0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨N, hNS, hNsep, hNcard⟩ : P (Nat.findGreatest P B) :=
    Nat.findGreatest_spec (Nat.zero_le B) h0
  refine ⟨N, hNS, hNsep, fun x hx => ?_⟩
  by_contra hcon
  have hcon' : ∀ y ∈ N, ε ≤ ‖x - y‖ := fun y hy => not_lt.1 fun hlt => hcon ⟨y, hy, hlt⟩
  have hxN : x ∉ N := fun hxN => by
    have := hcon' x hxN
    rw [sub_self, norm_zero] at this
    exact absurd this (not_le.2 hε)
  have hsep' : ∀ c ∈ insert x N, ∀ d ∈ insert x N, c ≠ d → ε ≤ ‖c - d‖ := by
    intro c hc d hd hcd
    rcases Finset.mem_insert.1 hc with hcx | hc
    · rcases Finset.mem_insert.1 hd with hdx | hd
      · exact absurd (hcx.trans hdx.symm) hcd
      · rw [hcx]; exact hcon' d hd
    · rcases Finset.mem_insert.1 hd with hdx | hd
      · rw [hdx, norm_sub_rev]; exact hcon' c hc
      · exact hNsep c hc d hd hcd
  have hsub' : (↑(insert x N) : Set E) ⊆ S := by
    intro y hy
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with hyx | hy
    · rw [hyx]; exact hx
    · exact hNS (Finset.mem_coe.2 hy)
  have hcard' : (insert x N).card = Nat.findGreatest P B + 1 := by
    rw [Finset.card_insert_of_notMem hxN, hNcard]
  have hle : Nat.findGreatest P B + 1 ≤ B := by
    have := hB _ hsub' hsep'
    rwa [hcard'] at this
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨_, hsub', hsep', hcard'⟩

/-- **Nets inside a bounded subset of a subspace.** If `S` lies in a
finite-dimensional subspace `W` and in the closed ball of radius `R`, then for
every `ε > 0` there is a finite `N ⊆ S`, `ε`-separated, with
`N.card ≤ (1 + 2 R / ε) ^ dim W`, such that every point of `S` is at distance
`< ε` from a point of `N`. -/
theorem exists_net_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (S : Set E) (hSW : ∀ x ∈ S, x ∈ W) (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ N : Finset E, (↑N : Set E) ⊆ S ∧ (N.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ W ∧
      (∀ c ∈ N, ∀ d ∈ N, c ≠ d → ε ≤ ‖c - d‖) ∧ ∀ x ∈ S, ∃ y ∈ N, ‖x - y‖ < ε := by
  have hbound : ∀ s : Finset E, (↑s : Set E) ⊆ S →
      (∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖) →
      (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ W := fun s hsS hsep =>
    card_le_of_separated_of_mem W hε hR s (fun c hc => hSW c (hsS (Finset.mem_coe.2 hc)))
      (fun c hc => hS c (hsS (Finset.mem_coe.2 hc))) hsep
  obtain ⟨N, hNS, hNsep, hNnet⟩ := exists_maximal_separated hε S
    ⌊(1 + 2 * R / ε) ^ finrank ℝ W⌋₊ (fun s hsS hsep => Nat.le_floor (hbound s hsS hsep))
  exact ⟨N, hNS, hbound N hNS hNsep, hNsep, hNnet⟩

/-- **Nets inside a bounded set.** A subset `S` of the closed ball of radius
`R` of a finite-dimensional real normed space has, for every `ε > 0`, a finite
`ε`-separated `N ⊆ S` with `N.card ≤ (1 + 2 R / ε) ^ dim` such that every point
of `S` is at distance `< ε` from a point of `N`. -/
theorem exists_net {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (S : Set E) (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ N : Finset E, (↑N : Set E) ⊆ S ∧ (N.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E ∧
      (∀ c ∈ N, ∀ d ∈ N, c ≠ d → ε ≤ ‖c - d‖) ∧ ∀ x ∈ S, ∃ y ∈ N, ‖x - y‖ < ε := by
  have hbound : ∀ s : Finset E, (↑s : Set E) ⊆ S →
      (∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ ‖c - d‖) →
      (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E := fun s hsS hsep =>
    card_le_of_separated hε hR s (fun c hc => hS c (hsS (Finset.mem_coe.2 hc))) hsep
  obtain ⟨N, hNS, hNsep, hNnet⟩ := exists_maximal_separated hε S
    ⌊(1 + 2 * R / ε) ^ finrank ℝ E⌋₊ (fun s hsS hsep => Nat.le_floor (hbound s hsS hsep))
  exact ⟨N, hNS, hbound N hNS hNsep, hNsep, hNnet⟩

/-- For `0 < ε ≤ 1`, `1 + 2 / ε ≤ 3 / ε`. -/
theorem one_add_two_div_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 1 + 2 / ε ≤ 3 / ε := by
  have h1 : (1 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h3 : (3 : ℝ) / ε = 1 / ε + 2 / ε := by ring
  linarith

/-- **Nets of the Euclidean unit sphere.** For every `ε > 0` the unit sphere
of `EuclideanSpace ℝ ι` contains a finite set `N` with
`N.card ≤ (1 + 2 / ε) ^ card ι` such that every unit vector is at distance
`< ε` from a point of `N`. (For `ι` empty the sphere is empty and `N = ∅`.) -/
theorem exists_sphere_net (ι : Type*) [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ ι), (∀ y ∈ N, ‖y‖ = 1) ∧
      (N.card : ℝ) ≤ (1 + 2 / ε) ^ Fintype.card ι ∧
      ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ < ε := by
  obtain ⟨N, hNS, hNcard, -, hNnet⟩ := exists_net hε zero_le_one
    {x : EuclideanSpace ℝ ι | ‖x‖ = 1} (fun x hx => le_of_eq hx)
  refine ⟨N, fun y hy => hNS (Finset.mem_coe.2 hy), ?_, fun x hx => hNnet x hx⟩
  rwa [finrank_euclideanSpace, mul_one] at hNcard

/-- Nets of the unit sphere of `EuclideanSpace ℝ (Fin n)`, of cardinality at
most `(1 + 2 / ε) ^ n`. -/
theorem exists_sphere_net_fin (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)), (∀ y ∈ N, ‖y‖ = 1) ∧
      (N.card : ℝ) ≤ (1 + 2 / ε) ^ n ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ < ε := by
  obtain ⟨N, h1, h2, h3⟩ := exists_sphere_net (Fin n) hε
  rw [Fintype.card_fin] at h2
  exact ⟨N, h1, h2, h3⟩

/-- Nets of the unit sphere of `EuclideanSpace ℝ (Fin n)` for `0 < ε ≤ 1`, of
cardinality at most `(3 / ε) ^ n`. -/
theorem exists_sphere_net_fin_three (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)), (∀ y ∈ N, ‖y‖ = 1) ∧
      (N.card : ℝ) ≤ (3 / ε) ^ n ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ < ε := by
  obtain ⟨N, h1, h2, h3⟩ := exists_sphere_net_fin n hε
  have h0 : (0 : ℝ) ≤ 1 + 2 / ε := by
    have : (0 : ℝ) ≤ 2 / ε := div_nonneg zero_le_two hε.le
    linarith
  exact ⟨N, h1, h2.trans (pow_le_pow_left₀ h0 (one_add_two_div_le hε hε1) n), h3⟩

end Tikhomirov.Nets
