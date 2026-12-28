module

public import Review.CubeSectionRateProof.Bases
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
/-! # At most 39 forms carry all long tests -/

noncomputable section
namespace CubeRate
open Finset Module Filter
open scoped Classical Topology

variable {ι J : Type*} [Fintype ι]

/-- Solutions of rational tests, as sets of indices of ones. -/
def sols (a : J → ι → ℚ) (b : J → ℚ) : Finset (Finset ι) :=
  univ.filter fun x => ∀ j, b j + ∑ i ∈ x, a j i = 0 ∨ b j + ∑ i ∈ x, a j i = 1

/-- Forty rows with many disjoint bases have few solutions. -/
lemma sols_le (a : J → ι → ℚ) (b : J → ℚ) (T : Finset J) {m : ℕ} (hm : 0 < m)
    (h : Fam a T (2*m)) :
    (#(sols a b) : ℝ) ≤ 2^#T * (((m.centralBinom : ℝ) / 4^m)^#T * 2^(Fintype.card ι)) := by
  have hsub : sols a b ⊆ T.powerset.biUnion fun U =>
      univ.filter fun x => ∀ t ∈ T, ∑ i ∈ x, a t i = (if t ∈ U then 1 else 0) - b t := by
    intro x hx
    replace hx := (mem_filter.mp hx).2
    refine mem_biUnion.mpr ⟨T.filter fun t => b t + ∑ i ∈ x, a t i = 1,
      mem_powerset.mpr (filter_subset _ _), mem_filter.mpr ⟨mem_univ _, fun t ht => ?_⟩⟩
    rcases hx t with h0 | h1
    · rw [ite_eq_right (by simp [h0])]; linarith
    · rw [ite_eq_left (by simp [h1, ht])]; linarith
  calc (#(sols a b) : ℝ) ≤ ∑ U ∈ T.powerset, (#(univ.filter fun x => ∀ t ∈ T,
        ∑ i ∈ x, a t i = (if t ∈ U then 1 else 0) - b t) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _U ∈ T.powerset, (((m.centralBinom : ℝ) / 4^m)^#T * 2^(Fintype.card ι)) :=
        sum_le_sum fun U _ => rat_hits a T _ hm h
    _ = _ := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring

lemma central_ratio (m : ℕ) : ((m.centralBinom : ℝ) / 4^m)^2 * (2*m+1) ≤ 1 := by
  have h : ((m.centralBinom^2 * (2*m+1) : ℕ) : ℝ) ≤ ((16^m : ℕ) : ℝ) := Nat.cast_le.mpr (central_sq m)
  push_cast at h
  have h4 : ((4:ℝ)^m)^2 = 16^m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, h4, div_mul_eq_mul_div, div_le_one (by positivity)]
  exact h

lemma forty (m : ℕ) (hm : 0 < m) : ((m.centralBinom : ℝ) / 4^m)^40 ≤ 1/(2*m)^20 := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h := central_ratio m
  have h2 : ((m.centralBinom : ℝ) / 4^m)^2 ≤ 1/(2*m) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((m.centralBinom : ℝ) / 4^m)]
  have h3 := pow_le_pow_left₀ (by positivity) h2 20
  rw [← pow_mul, one_div_pow] at h3
  exact h3

/-- The choice of the forms, for a given length of the families. -/
lemma choose_forms (a : J → ι → ℚ) (b : J → ℚ) {m : ℕ} (hm : 0 < m)
    (hp : 2^40 * (1/(2*m)^20) * 2^(Fintype.card ι) < (#(sols a b) : ℝ)) :
    ∃ T : Finset J, #T ≤ 39 ∧ ∀ j, ∃ c : J → ℚ,
      #(univ.filter fun i => a j i ≠ ∑ t ∈ T, c t * a t i) ≤ 42^40 * (2*m) := by
  let M : ℕ → ℕ := fun j => 42^(40-j) * (2*m)
  let P : ℕ → Prop := fun s => ∃ T : Finset J, #T = s ∧ Fam a T (M s)
  have h0 : P 0 := ⟨∅, rfl, fun _ => ∅, fun _ => ⟨rfl, fun c _ t ht => by simp at ht⟩,
    fun _ _ _ => disjoint_empty_left _⟩
  have h40 : ¬ P 40 := by
    rintro ⟨T, hT, hF⟩
    have hM : M 40 = 2*m := by simp [M]
    rw [hM] at hF
    have h1 := sols_le a b T hm hF
    rw [hT] at h1
    have h2 : (2:ℝ)^40 * (((m.centralBinom : ℝ) / 4^m)^40 * 2^(Fintype.card ι)) ≤
        2^40 * (1/(2*m)^20 * 2^(Fintype.card ι)) := by
      gcongr
      exact forty m hm
    linarith
  obtain ⟨s, hs, ⟨T, hT, hF⟩, hno⟩ : ∃ s < 40, P s ∧ ¬ P (s+1) := by
    by_contra h
    push Not at h
    have : ∀ s ≤ 40, P s := by
      intro s
      induction s with
      | zero => exact fun _ => h0
      | succ s ih => exact fun hs => h s hs (ih (by omega))
    exact h40 (this 40 le_rfl)
  refine ⟨T, by omega, fun j => ?_⟩
  by_cases hj : j ∈ T
  · refine ⟨fun t => if t = j then 1 else 0, ?_⟩
    rw [card_eq_zero.mpr]
    · exact Nat.zero_le _
    · refine filter_eq_empty_iff.mpr fun i _ => ?_
      simp [hj]
  · have hpos : 0 < M (s+1) := by positivity
    have hstep : M s = 42 * M (s+1) := by
      simp only [M]
      rw [show 40 - s = (40 - (s+1)) + 1 by omega, pow_succ]; ring
    obtain ⟨c, hc⟩ := combination a hj (n := M (s+1)) (M := M s) hF
      (fun hf => hno ⟨insert j T, by rw [card_insert_of_notMem hj, hT], hf⟩)
      (by rw [hstep, hT]; exact Nat.mul_lt_mul_of_pos_right (by omega) hpos)
    refine ⟨c, hc.trans ?_⟩
    calc (#T + 1) * M (s+1) ≤ 42 * M (s+1) := Nat.mul_le_mul_right _ (by omega)
      _ = M s := hstep.symm
      _ ≤ 42^40 * (2*m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Lemma B.2. -/
theorem few_forms : ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ ∀ (ι J : Type) [Fintype ι], k₀ ≤ Fintype.card ι →
    ∀ (a : J → ι → ℚ) (b : J → ℚ),
    (Fintype.card ι : ℝ)^(-(3/2) : ℝ) * 2^(Fintype.card ι) ≤ #(sols a b) →
    ∃ T : Finset J, #T ≤ 39 ∧ ∀ j, ∃ c : J → ℚ,
      (#(univ.filter fun i => a j i ≠ ∑ t ∈ T, c t * a t i) : ℝ) ≤
        C * (Fintype.card ι : ℝ)^(1/10 : ℝ) := by
  refine ⟨42^40 * 4, 2^41, by positivity, ?_⟩
  intro ι J _ hk a b hp
  set k := Fintype.card ι
  have hk0 : (2:ℝ)^41 ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk0
  have hx1 : (1:ℝ) ≤ (k:ℝ)^(1/10 : ℝ) := Real.one_le_rpow (le_trans (by norm_num) hk0) (by norm_num)
  let m := ⌈(k:ℝ)^(1/10 : ℝ)⌉₊
  have hm1 : (k:ℝ)^(1/10 : ℝ) ≤ m := Nat.le_ceil _
  have hm2 : (m:ℝ) < (k:ℝ)^(1/10 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmk : (k:ℝ)^2 ≤ (m:ℝ)^20 := by
    calc (k:ℝ)^2 = ((k:ℝ)^(1/10 : ℝ))^20 := by
          rw [← Real.rpow_natCast ((k:ℝ)^(1/10 : ℝ)), ← Real.rpow_mul hkpos.le,
            ← Real.rpow_natCast]
          norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hm1 20
  have hlt : 2^40 * (1/(2*m)^20) * 2^k < (#(sols a b) : ℝ) := by
    refine lt_of_lt_of_le ?_ hp
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    have h1 : (2:ℝ)^40 * (1/(2*m)^20) ≤ 2^20 * (1/(k:ℝ)^2) := by
      rw [mul_pow]
      have : 1/((2:ℝ)^20 * (m:ℝ)^20) ≤ 1/(2^20 * (k:ℝ)^2) := by gcongr
      calc _ ≤ (2:ℝ)^40 * (1/(2^20 * (k:ℝ)^2)) := by gcongr
        _ = _ := by field_simp
    refine lt_of_le_of_lt h1 ?_
    have h2 : (k:ℝ)^(-(3/2):ℝ) = (k:ℝ)^(1/2:ℝ) * (1/(k:ℝ)^2) := by
      rw [one_div ((k:ℝ)^2), ← Real.rpow_natCast (k:ℝ) 2, ← Real.rpow_neg hkpos.le, ← Real.rpow_add hkpos]
      norm_num
    rw [h2]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    rw [← Real.sqrt_eq_rpow]
    apply Real.lt_sqrt_of_sq_lt
    refine lt_of_lt_of_le ?_ hk0
    norm_num
  obtain ⟨T, hT, hc⟩ := choose_forms a b hm hlt
  refine ⟨T, hT, fun j => ?_⟩
  obtain ⟨c, hc⟩ := hc j
  refine ⟨c, ?_⟩
  calc (#(univ.filter fun i => a j i ≠ ∑ t ∈ T, c t * a t i) : ℝ) ≤ ((42^40 * (2*m) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hc
    _ = 42^40 * (2*(m:ℝ)) := by push_cast; ring
    _ ≤ 42^40 * (2*(2*(k:ℝ)^(1/10 : ℝ))) := by gcongr; linarith
    _ = _ := by ring

end CubeRate
