module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A nonnegative relation of smallest support for a space of zero-sum vectors. -/

noncomputable section
namespace BallsEnt
open Finset Module
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- The vectors of U that vanish on J. -/
def kerOn (U : Submodule ℝ (ι → ℝ)) (J : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {u | u ∈ U ∧ ∀ i ∈ J, u i = 0}
  add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c a ha => ⟨U.smul_mem c ha.1, fun i hi => by simp [ha.2 i hi]⟩

lemma mem_kerOn {U : Submodule ℝ (ι → ℝ)} {J : Finset ι} {u : ι → ℝ} : u ∈ kerOn U J ↔ u ∈ U ∧ ∀ i ∈ J, u i = 0 := Iff.rfl

theorem small_relation (U : Submodule ℝ (ι → ℝ)) (h0 : ∀ u ∈ U, ∑ i, u i = 0) (hU : U ≠ ⊥) :
    ∃ (l : ι → ℝ) (J : Finset ι), (∀ i, i ∈ J → 0 < l i) ∧ (∀ i, i ∉ J → l i = 0) ∧
      (∀ u ∈ U, ∑ i, l i * u i = 0) ∧ 2 ≤ #J ∧ finrank ℝ (kerOn U J) + #J = finrank ℝ U + 1 ∧
      ∀ z : ι → ℝ, ∑ i, l i * z i = 0 → ∃ u ∈ U, ∀ i ∈ J, u i = z i := by
  let S : Finset ι := univ.filter fun i => ∃ u ∈ U, u i ≠ 0
  let P : ℕ → Prop := fun n => ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ l ≠ 0 ∧ (∀ u ∈ U, ∑ i, l i * u i = 0) ∧
    (∀ i, i ∉ S → l i = 0) ∧ #{i | l i ≠ 0} = n
  obtain ⟨u0, hu0, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hne
  have hS0 : i0 ∈ S := mem_filter.2 ⟨mem_univ _, u0, hu0, hi0⟩
  have hSout : ∀ i, i ∉ S → ∀ u ∈ U, u i = 0 := by
    intro i hi u hu
    by_contra h
    exact hi (mem_filter.2 ⟨mem_univ _, u, hu, h⟩)
  have hex : ∃ n, P n := by
    refine ⟨_, fun i => if i ∈ S then 1 else 0, fun i => by positivity, ?_, ?_, ?_, rfl⟩
    · intro h; have := congrFun h i0; simp [hS0] at this
    · intro u hu
      rw [← h0 u hu]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hSout i hi u hu]
    · intro i hi; simp [hi]
  obtain ⟨l, l0, lne, lU, lS, lcard⟩ := Nat.find_spec hex
  have hmin : ∀ l' : ι → ℝ, (∀ i, 0 ≤ l' i) → l' ≠ 0 → (∀ u ∈ U, ∑ i, l' i * u i = 0) → (∀ i, i ∉ S → l' i = 0) →
      #{i | l i ≠ 0} ≤ #{i | l' i ≠ 0} := by
    intro l' a b c d; rw [lcard]; exact Nat.find_min' hex ⟨l', a, b, c, d, rfl⟩
  set J : Finset ι := univ.filter fun i => l i ≠ 0 with hJ
  have hpos : ∀ i, i ∈ J → 0 < l i := fun i hi => lt_of_le_of_ne (l0 i) (Ne.symm (mem_filter.1 hi).2)
  have hzero : ∀ i, i ∉ J → l i = 0 := by
    intro i hi; by_contra h; exact hi (mem_filter.2 ⟨mem_univ _, h⟩)
  have hJS : J ⊆ S := by
    intro i hi; by_contra h; exact (mem_filter.1 hi).2 (lS i h)
  have hJne : J.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 lne
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have onJ : ∀ g : ι → ℝ, (∀ i, i ∉ J → g i = 0) → ∑ i, g i = ∑ a : ↥J, g a.1 := by
    intro g hg
    rw [Finset.sum_coe_sort J g]
    exact (Finset.sum_subset (subset_univ J) fun i _ hi => hg i hi).symm
  refine ⟨l, J, hpos, hzero, lU, ?_, ?_⟩
  · by_contra hlt
    have h1 : #J = 1 := by have := card_pos.2 hJne; omega
    obtain ⟨k, hk⟩ := card_eq_one.1 h1
    have hkJ : k ∈ J := by rw [hk]; simp
    obtain ⟨u, hu, hne⟩ := (mem_filter.1 (hJS hkJ)).2
    have := lU u hu
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [hzero i (by rw [hk]; simpa using hi)]; ring) (by simp)] at this
    exact (mul_ne_zero (hpos k hkJ).ne' hne) this
  · let π : (ι → ℝ) →ₗ[ℝ] (↥J → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : ↥J → ι)
    have hπ : ∀ u a, π u a = u a.1 := fun _ _ => rfl
    let W : Submodule ℝ (↥J → ℝ) := U.map π
    have h1 : finrank ℝ (kerOn U J) + finrank ℝ W = finrank ℝ U := by
      have h := LinearMap.finrank_range_add_finrank_ker (π.domRestrict U)
      have h2 : LinearMap.range (π.domRestrict U) = W := by
        ext w; simp only [LinearMap.mem_range, W, Submodule.mem_map]
        constructor
        · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
      have h3 : (LinearMap.ker (π.domRestrict U)).map U.subtype = kerOn U J := by
        ext w; simp only [Submodule.mem_map, LinearMap.mem_ker, mem_kerOn]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, fun i hi => congrFun hu ⟨i, hi⟩⟩
        · rintro ⟨hw, h⟩; exact ⟨⟨w, hw⟩, funext fun a => h a.1 a.2, rfl⟩
      rw [h2] at h
      rw [← h3, Submodule.finrank_map_subtype_eq]; omega
    have h2 : finrank ℝ W + finrank ℝ (W.dualAnnihilator) = #J := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      rw [this, finrank_fintype_fun_eq_card, Fintype.card_coe]
    have h3 : finrank ℝ (W.dualAnnihilator) = 1 ∧ ∀ z : ι → ℝ, ∑ i, l i * z i = 0 → ∃ u ∈ U, ∀ i ∈ J, u i = z i := by
      let v : Dual ℝ (↥J → ℝ) := ∑ a : ↥J, l a.1 • LinearMap.proj a
      have hv : ∀ z, v z = ∑ a : ↥J, l a.1 * z a := by intro z; simp [v]
      have hvm : v ∈ W.dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        rintro w ⟨u, hu, rfl⟩
        rw [hv, ← lU u hu, onJ (fun i => l i * u i) (fun i hi => by beta_reduce; rw [hzero i hi, zero_mul])]
        rfl
      obtain ⟨k0, hk0⟩ := hJne
      have hspan : ∀ w : W.dualAnnihilator, ∃ c : ℝ, c • (⟨v, hvm⟩ : W.dualAnnihilator) = w := by
        rintro ⟨w, hw⟩
        let ν : ↥J → ℝ := fun a => w (Pi.single a 1)
        have hwν : ∀ z, w z = ∑ a : ↥J, ν a * z a := by
          intro z
          have := LinearMap.pi_apply_eq_sum_univ w z
          rw [this]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_eq_mul, mul_comm]; congr 2; funext b; simp [Pi.single_apply, eq_comm]
        obtain ⟨m, _, hm⟩ := Finset.exists_min_image (univ : Finset ↥J) (fun a => ν a / l a.1) ⟨⟨k0, hk0⟩, mem_univ _⟩
        let c := ν m / l m.1
        have hge : ∀ a : ↥J, 0 ≤ ν a - c * l a.1 := by
          intro a
          have h := hm a (mem_univ a)
          have hp := hpos a.1 a.2
          have : c * l a.1 ≤ ν a := by
            change c ≤ _ at h
            rwa [le_div_iff₀ hp] at h
          linarith
        let l' : ι → ℝ := fun i => if h : i ∈ J then ν ⟨i, h⟩ - c * l i else 0
        have hl' : ∀ a : ↥J, l' a.1 = ν a - c * l a.1 := fun a => by simp [l']
        have hl0 : ∀ i, i ∉ J → l' i = 0 := fun i hi => by simp [l', hi]
        have hz : l' = 0 := by
          by_contra hne
          have hle := hmin l' ?_ hne ?_ ?_
          · have hss : univ.filter (fun i => l' i ≠ 0) ⊂ J := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨m.1, m.2, ?_⟩
                simp only [mem_filter, mem_univ, true_and, not_not, hl', c]
                have := (hpos m.1 m.2).ne'; field_simp; ring
              · intro i hi; by_contra h; exact (mem_filter.1 hi).2 (hl0 i h)
            exact absurd (Finset.card_lt_card hss) (not_lt.2 hle)
          · intro i
            by_cases hi : i ∈ J
            · rw [hl' ⟨i, hi⟩]; exact hge _
            · rw [hl0 i hi]
          · intro u hu
            rw [onJ (fun i => l' i * u i) (fun i hi => by beta_reduce; rw [hl0 i hi, zero_mul])]
            have e1 : w (π u) = 0 := (Submodule.mem_dualAnnihilator _).1 hw _ ⟨u, hu, rfl⟩
            have e2 := lU u hu
            rw [onJ (fun i => l i * u i) (fun i hi => by beta_reduce; rw [hzero i hi, zero_mul])] at e2
            rw [hwν] at e1
            simp only [hl', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            rw [e2]
            change ∑ a : ↥J, ν a * u a.1 = 0 at e1
            rw [e1]; ring
          · intro i hi; exact hl0 i fun h => hi (hJS h)
        refine ⟨c, Subtype.ext (LinearMap.ext fun z => ?_)⟩
        change c * v z = w z
        rw [hv, hwν, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have := hl' a
        rw [hz] at this
        have : ν a = c * l a.1 := by simp only [Pi.zero_apply] at this; linarith
        rw [this]; ring
      refine ⟨finrank_eq_one (⟨v, hvm⟩ : W.dualAnnihilator) ?_ hspan, fun z hz => ?_⟩
      · intro h
        have h := congrArg Subtype.val h
        have h := LinearMap.congr_fun h (Pi.single ⟨k0, hk0⟩ 1)
        simp only [hv, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true] at h
        exact (hpos k0 hk0).ne' h
      · have : π z ∈ W := by
          rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W]
          intro φ hφ
          obtain ⟨c, hc⟩ := hspan ⟨φ, hφ⟩
          have hc := congrArg Subtype.val hc
          change c • v = φ at hc
          rw [← hc, LinearMap.smul_apply, hv]
          rw [onJ (fun i => l i * z i) (fun i hi => by beta_reduce; rw [hzero i hi, zero_mul])] at hz
          change c * ∑ a : ↥J, l a.1 * z a.1 = 0
          rw [hz, mul_zero]
        obtain ⟨u, hu, hh⟩ := this
        exact ⟨u, hu, fun i hi => congrFun hh ⟨i, hi⟩⟩
    exact ⟨by omega, h3.2⟩

end BallsEnt
