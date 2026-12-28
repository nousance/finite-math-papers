module

public import Review.CubeSectionLanguageProof.ExampleBridge
public import Review.CubeSectionLanguageProof.ModularCount
public import Review.CubeSectionLanguageProof.ModularRank

@[expose] public section

/-! # Proposition 11.9: (CA) and the number of counts

A minor of an equation modulo three is an equation with summed coefficients. If it holds for all values
of the free coordinates, their coefficients vanish, so every parallel restriction is full or empty. A
formula with at least `α 2^k` solutions is a system with `c ≤ log₂(1/α)` independent equations. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionExamples.Modular

open Finset Real
open scoped Classical

/-- Identifying coordinates adds coefficients. -/
theorem sum_minor {r s : ℕ} (a : Fin r → ZMod 3) (p : Fin r → Fin s) (x : Fin s → ZMod 2) :
    ∑ i, a i * up (x (p i)) = ∑ u, (∑ i with p i = u, a i) * up (x u) := by
  rw [← sum_fiberwise univ p]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2]

/-- An equation modulo three satisfies (CA). -/
theorem ca_equation {R : CubeSectionLanguages.Relation} (a : Fin R.arity → ZMod 3) (b : ZMod 3)
    (hR : R.tuples = {x | ∑ i, a i * up (x i) = b}) : CubeSectionLanguages.CA {R} := by
  rintro S rfl s p _ B _ ⟨β, hβ⟩ β'
  rw [CubeSectionLanguages.Lang.restrict_full] at hβ
  rw [CubeSectionLanguages.Lang.restrict_affine]
  let a' : Fin s → ZMod 3 := fun u => ∑ i with p i = u, a i
  have hmem : ∀ x : Fin s → ZMod 2,
      x ∈ CubeSectionLanguages.minor S p ↔ ∑ u, a' u * up (x u) = b := by
    intro x
    show x ∘ p ∈ S.tuples ↔ ∑ u, (∑ i with p i = u, a i) * up (x u) = b
    rw [← sum_minor a p x, hR]
    rfl
  have hfree : ∀ j, j ∉ B → a' j = 0 := by
    intro j hj
    let x₀ := CubeSectionLanguages.Lang.ext B β
    let x₁ := Function.update x₀ j 1
    have h₀ : x₀ ∈ CubeSectionLanguages.minor S p := hβ fun _ _ => rfl
    have h₁ : x₁ ∈ CubeSectionLanguages.minor S p := hβ fun i hi => by
      show Function.update x₀ j 1 i = _
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    rw [hmem] at h₀ h₁
    have hd : ∑ u, a' u * (up (x₁ u) - up (x₀ u)) = 0 := by
      have : ∀ u, a' u * (up (x₁ u) - up (x₀ u)) = a' u * up (x₁ u) - a' u * up (x₀ u) :=
        fun u => by ring
      simp only [this]
      rw [sum_sub_distrib, h₀, h₁, sub_self]
    rw [sum_eq_single j] at hd
    · have e1 : x₁ j = 1 := Function.update_self _ _ _
      have e0 : x₀ j = 0 := by simp [x₀, CubeSectionLanguages.Lang.ext, hj]
      rw [e1, e0] at hd
      have h1 : up 1 - up 0 = 1 := by decide
      rwa [h1, mul_one] at hd
    · intro u _ hu
      show a' u * (up (Function.update x₀ j 1 u) - up (x₀ u)) = 0
      rw [Function.update_of_ne hu, sub_self, mul_zero]
    · exact fun h => absurd (mem_univ j) h
  intro x hx y hy z hz
  have hc := CubeSectionLanguages.Lang.closed3_cyl B (CubeSectionLanguages.Lang.ext B β')
    x hx.2 y hy.2 z hz.2
  refine ⟨?_, hc⟩
  rw [hmem, ← (hmem x).1 hx.1]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ B
  · rw [hc u hu, hx.2 u hu]
  · rw [hfree u hu, zero_mul, zero_mul]

/-- Proposition 11.9, (CA). -/
theorem ca_modular : CA modular := by
  rw [Bridge.ca_iff]
  rintro R ⟨a, b, -, hR⟩
  exact ca_equation (R := R) a b hR R rfl

/-- A formula over `𝓜` is a system of linear equations. -/
theorem count_sol {k q : ℕ} (hq : q ∈ counts modular k) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin k) (ZMod 3)) (b : Fin n → ZMod 3), q = sol A b := by
  obtain ⟨φ, hφ, rfl⟩ := hq
  choose a b _ hR using hφ
  refine ⟨φ.size, fun j u => ∑ i with φ.var j i = u, a j i, b, ?_⟩
  unfold sol Formula.solutions
  congr 1
  refine filter_congr fun x _ => forall_congr' fun j => ?_
  rw [hR j, ← sum_minor (a j) (φ.var j) x]
  rfl

/-- Proposition 11.9, the number of the counts. -/
theorem modular_bound {α : ℝ} (h0 : 0 < α) (k : ℕ) :
    {q ∈ counts modular k | α * 2^k ≤ q}.ncard ≤
      ∑ c ∈ range (⌊logb 2 (1/α)⌋ + 1).toNat, 3^c * (k+1)^(3^c - 1) := by
  let V : ℕ → Finset ℕ := fun c => (values_card c k).1.toFinset
  have hsub : {q ∈ counts modular k | α * 2^k ≤ q} ⊆
      ((range (⌊logb 2 (1/α)⌋ + 1).toNat).biUnion V : Finset ℕ) := by
    rintro q ⟨hq, hα⟩
    obtain ⟨n, A, b, rfl⟩ := count_sol hq
    have hpos : 0 < sol A b := by
      have h1 : (0:ℝ) < sol A b := lt_of_lt_of_le (by positivity) hα
      exact_mod_cast h1
    obtain ⟨c, M, β, hM, hs⟩ := independent_rows A b hpos
    obtain ⟨hck, hle⟩ := independent_bound hM β
    rw [hs] at hle
    refine mem_coe.2 (mem_biUnion.2 ⟨c, ?_, (values_card c k).1.mem_toFinset.2 ⟨M, β, hs.symm⟩⟩)
    rw [mem_range, Int.lt_toNat, Int.lt_add_one_iff, Int.le_floor, Int.cast_natCast,
      le_logb_iff_rpow_le (by norm_num) (by positivity), rpow_natCast, le_div_iff₀ h0]
    have h1 : α * 2^k ≤ 2^(k-c) := hα.trans (by exact_mod_cast hle)
    have h2 : (2:ℝ)^k = 2^(k-c) * 2^c := by rw [← pow_add, Nat.sub_add_cancel hck]
    have h3 : (0:ℝ) < 2^(k-c) := by positivity
    rw [h2] at h1
    by_contra hc
    push Not at hc
    nlinarith
  calc _ ≤ _ := Set.ncard_le_ncard hsub (finite_toSet _)
    _ = #((range (⌊logb 2 (1/α)⌋ + 1).toNat).biUnion V) := Set.ncard_coe_finset _
    _ ≤ ∑ c ∈ range (⌊logb 2 (1/α)⌋ + 1).toNat, #(V c) := card_biUnion_le
    _ ≤ _ := sum_le_sum fun c _ => by
      show #(values_card c k).1.toFinset ≤ _
      rw [← Set.ncard_eq_toFinset_card _ (values_card c k).1]
      exact (values_card c k).2

/-- Proposition 11.9. -/
theorem modular_counts_proof :
    CA modular ∧
    (∀ α : ℝ, 0 < α → ∀ k, {q ∈ counts modular k | α * 2^k ≤ q}.ncard ≤
      ∑ c ∈ range (⌊logb 2 (1/α)⌋ + 1).toNat, 3^c * (k+1)^(3^c - 1)) ∧
    (∀ m, m % 6 = 3 →
      #(univ.filter fun x : Fin m → ZMod 2 => ∑ i, ((x i).val : ZMod 3) = 0) = (2^m - 2) / 3 ∧
      (Nat.digits 2 ((2^m - 2) / 3)).count 1 = (m - 1) / 2) ∧
    StrictMono fun n : ℕ => ((2:ℝ)^(6*n+3) - 2) / 3 / 2^(6*n+3) :=
  ⟨ca_modular, fun _ h0 k => modular_bound h0 k, fun _ hm => ⟨equation_count hm, equation_ones hm⟩,
    densities_strictMono⟩

end FiniteMath.Verification.CubeSectionExamples.Modular
