module

public import FiniteMath.ChangingBlocks.Enough
public import FiniteMath.ChangingBlocks.Reports
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Types chosen at random -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

variable {ι : Type*} [Fintype ι]

/-- The law has a density on the simplex: without any one slot, the other slot probabilities
have a density for Lebesgue measure. -/
def hasDensity (ρ : Measure (ι → ℝ)) : Prop :=
  ∀ i₀ : ι, (ρ.map fun p (i : {i // i ≠ i₀}) => p i.1) ≪ volume

/-- Types from which no other type can be put together slot by slot are determined. -/
theorem determined {h b : ℕ} (hb : 2 ≤ b) (hm : b < Fintype.card ι) {p : Fin h → ι → ℝ}
    (generic : ∀ c : ι → Fin h, (∃ i j, c i ≠ c j) → ∑ i, p (c i) i ≠ 1)
    {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν) (cμ : ∀ᵐ q ∂μ, ∃ j, q = p j)
    (e : ∀ B : Finset ι, B.card = b → agreeFree (2*h) B μ ν) : μ = ν := by
  set s : Finset (ι → ℝ) := univ.image p with hs
  have mem : ∀ q, q ∈ s ↔ ∃ j, q = p j := fun q => by simp [hs, eq_comm]
  have cs : ∀ᵐ q ∂μ, q ∈ s := cμ.mono fun q hq => (mem q).mpr hq
  have card : s.card ≤ h := Finset.card_image_le.trans (by simp)
  have near := fun (B : Finset ι) (hB : B.card = b) =>
    carried_near hμ hν (e B hB) cs (by omega)
  -- a block that avoids a given slot
  have avoid : ∀ i : ι, ∃ B : Finset ι, B.card = b ∧ i ∉ B := by
    intro i
    obtain ⟨B, hB, c⟩ := Finset.exists_subset_card_eq (s := univ.erase i) (n := b)
      (by rw [Finset.card_erase_of_mem (mem_univ i), card_univ]; omega)
    exact ⟨B, c, fun h => Finset.notMem_erase i univ (hB h)⟩
  have cν : ∀ᵐ q ∂ν, q ∈ s := by
    have all : ∀ᵐ q ∂ν, ∀ B : Finset ι, B.card = b → q ∈ s ∨ ∃ z ∈ s, ∀ i ∉ B, z i = q i := by
      rw [ae_all_iff]
      intro B
      by_cases hB : B.card = b
      · refine (near B hB).1.mono fun q hq _ => hq.imp_right ?_
        rintro ⟨z, hz, k⟩
        exact ⟨z, (Finset.mem_filter.mp hz).1, k⟩
      · exact .of_forall fun q k => absurd k hB
    filter_upwards [all, hν.2] with q hq sq
    have each : ∀ i, ∃ j, p j i = q i := by
      intro i
      obtain ⟨B, hB, hi⟩ := avoid i
      rcases hq B hB with k | ⟨z, hz, k⟩
      · obtain ⟨j, rfl⟩ := (mem q).mp k; exact ⟨j, rfl⟩
      · obtain ⟨j, rfl⟩ := (mem z).mp hz; exact ⟨j, k i hi⟩
    choose c hc using each
    have const : ∀ i j, c i = c j := by
      by_contra no
      push Not at no
      exact generic c no (by simp only [hc]; exact sq.2)
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact (mem q).mpr ⟨c i, funext fun j => by rw [← hc j, const j i]⟩
  have le : ∀ z ∈ s, ν.real {z} ≤ μ.real {z} := by
    intro z hz
    by_contra lt
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨B, hB, hi⟩ := avoid i
    obtain ⟨q, hq, k⟩ := (near B hB).2 z hz (not_le.mp lt)
    obtain ⟨hq, lt'⟩ := Finset.mem_filter.mp hq
    obtain ⟨a, rfl⟩ := (mem z).mp hz
    obtain ⟨a', rfl⟩ := (mem q).mp hq
    have ne : a' ≠ a := by rintro rfl; exact lt lt'.le
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) i
    have sz : p a ∈ simplex ι := by
      refine atom_simplex hν fun h0 => ?_
      rw [h0] at lt
      exact lt measureReal_nonneg
    refine generic (fun l => if l = i then a' else a) ⟨i, j, by simp [hj, ne]⟩ ?_
    rw [← sz.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = i
    · subst hl; simp only [ite_true]; exact k l hi
    · simp only [hl, ite_false]
  -- equal total masses
  have one : ∀ {ρ : Measure (ι → ℝ)}, isLaw ρ → (∀ᵐ q ∂ρ, q ∈ s) → ∑ z ∈ s, ρ.real {z} = 1 := by
    intro ρ hρ cρ
    have := hρ.1
    have h1 := integral_points hρ cρ 1
    simpa using h1.symm
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp ((one hν cν).trans (one hμ cs).symm)
  have := hμ.1
  have := hν.1
  exact LostPrinciple.eq_of_atoms cs cν fun z hz => (eq z hz).symm

/-- A sum of some but not all slot probabilities misses each value almost surely. -/
theorem partial_sum {ρ : Measure (ι → ℝ)} (hρ : hasDensity ρ) (A : Finset ι) {i₀ i₁ : ι}
    (h0 : i₀ ∉ A) (h1 : i₁ ∈ A) (k : ℝ) : ρ {q | ∑ i ∈ A, q i = k} = 0 := by
  have ne : i₁ ≠ i₀ := fun h => h0 (h ▸ h1)
  let f : ({i // i ≠ i₀} → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i : {i // i ≠ i₀}, (if i.1 ∈ A then (1:ℝ) else 0) • LinearMap.proj i
  have fe : ∀ v, f v = ∑ i : {i // i ≠ i₀}, if i.1 ∈ A then v i else 0 := by
    intro v
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul]
  let v0 : {i // i ≠ i₀} → ℝ := Pi.single ⟨i₁, ne⟩ k
  have f0 : ∀ t : ℝ, f (Pi.single ⟨i₁, ne⟩ t) = t := by
    intro t
    rw [fe, Finset.sum_eq_single_of_mem ⟨i₁, ne⟩ (mem_univ _)]
    · simp [h1]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  let S : AffineSubspace ℝ ({i // i ≠ i₀} → ℝ) := AffineSubspace.mk' v0 (LinearMap.ker f)
  have memS : ∀ v, v ∈ S ↔ f v = k := by
    intro v
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, f0, sub_eq_zero]
  have top : S ≠ ⊤ := by
    intro h
    have : Pi.single ⟨i₁, ne⟩ (k+1) ∈ S := h ▸ AffineSubspace.mem_top ℝ _ _
    rw [memS, f0] at this
    linarith
  have null := hρ i₀ (Measure.addHaar_affineSubspace volume S top)
  have meas : Measurable fun (p : ι → ℝ) (i : {i // i ≠ i₀}) => p i.1 := by fun_prop
  have mS : MeasurableSet (S : Set ({i // i ≠ i₀} → ℝ)) := by
    have : (S : Set ({i // i ≠ i₀} → ℝ)) = f ⁻¹' {k} := by
      ext v; exact memS v
    rw [this]
    exact (LinearMap.continuous_of_finiteDimensional f).measurable (measurableSet_singleton k)
  rw [Measure.map_apply meas mS] at null
  refine measure_mono_null (fun q hq => ?_) null
  change _ ∈ S
  rw [memS, fe, ← (show ∑ i ∈ A, q i = k from hq)]
  have h2 : ∑ i ∈ A, q i = ∑ i, if i ∈ A then q i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h2, ← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ i₀) fun i => if i ∈ A then q i else 0]
  refine (add_eq_left.mpr (Finset.sum_eq_zero fun i _ => ?_)).symm
  rw [not_not.mp i.2, ite_eq_right h0]

theorem generic_sum {h : ℕ} {ρ : Fin h → Measure (ι → ℝ)} (hρ : ∀ j, isLaw (ρ j))
    (dens : ∀ j, hasDensity (ρ j)) (c : ι → Fin h) (nc : ∃ i j, c i ≠ c j) :
    ∀ᵐ p ∂Measure.pi ρ, ∑ i, p (c i) i ≠ 1 := by
  have := fun j => (hρ j).1
  obtain ⟨i₁, i₀, ne⟩ := nc
  cases h with
  | zero => exact (c i₁).elim0
  | succ n =>
    set s := c i₁ with hs
    have mp := measurePreserving_piFinSuccAbove ρ s
    let N : Set ((ι → ℝ) × (Fin n → ι → ℝ)) :=
      {z | ∑ i, (Fin.insertNth (α := fun _ => ι → ℝ) s z.1 z.2) (c i) i = 1}
    have coordinate : ∀ i, Measurable fun z : (ι → ℝ) × (Fin n → ι → ℝ) =>
        (Fin.insertNth (α := fun _ => ι → ℝ) s z.1 z.2) (c i) i := by
      intro i
      by_cases hi : c i = s
      · rw [hi]; simp only [Fin.insertNth_apply_same]; fun_prop
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
        rw [← hj]; simp only [Fin.insertNth_apply_succAbove]; fun_prop
    have mN : MeasurableSet N :=
      (Finset.measurable_sum _ fun i _ => coordinate i) (measurableSet_singleton 1)
    have zero : ((ρ s).prod (Measure.pi fun j => ρ (s.succAbove j))) N = 0 := by
      rw [Measure.prod_apply_symm mN]
      refine (lintegral_congr fun r => ?_).trans lintegral_zero
      have := partial_sum (dens s) (univ.filter fun i => c i = s) (i₀ := i₀) (i₁ := i₁)
        (by simp [Ne.symm ne]) (by simp [hs])
        (1 - ∑ i with ¬ c i = s, (Fin.insertNth (α := fun _ => ι → ℝ) s 0 r) (c i) i)
      refine measure_mono_null (fun q hq => ?_) this
      have hq : ∑ i, (Fin.insertNth (α := fun _ => ι → ℝ) s q r) (c i) i = 1 := hq
      rw [← Finset.sum_filter_add_sum_filter_not univ fun i => c i = s] at hq
      have a : ∑ i with c i = s, (Fin.insertNth (α := fun _ => ι → ℝ) s q r) (c i) i =
          ∑ i with c i = s, q i := Finset.sum_congr rfl fun i hi => by
        rw [(Finset.mem_filter.mp hi).2, Fin.insertNth_apply_same]
      have d : ∑ i with ¬ c i = s, (Fin.insertNth (α := fun _ => ι → ℝ) s q r) (c i) i =
          ∑ i with ¬ c i = s, (Fin.insertNth (α := fun _ => ι → ℝ) s 0 r) (c i) i :=
        Finset.sum_congr rfl fun i hi => by
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.mem_filter.mp hi).2
          rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      rw [a, d] at hq
      change ∑ i with c i = s, q i = _
      linarith
    have : ∀ᵐ z ∂((ρ s).prod (Measure.pi fun j => ρ (s.succAbove j))), z ∉ N :=
      measure_eq_zero_iff_ae_notMem.mp zero
    filter_upwards [mp.quasiMeasurePreserving.ae this] with p hp h1
    refine hp ?_
    change ∑ i, (Fin.insertNth (α := fun _ => ι → ℝ) s (p s) fun j => p (s.succAbove j)) (c i) i = 1
    have : (Fin.insertNth (α := fun _ => ι → ℝ) s (p s) fun j => p (s.succAbove j)) = p :=
      Fin.insertNth_self_removeNth s p
    rw [this]; exact h1

/-- Almost surely size 2h tells every mixture of the sampled types from every other law. -/
theorem random_types (b h : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (w : Finset ι → ℝ)
    (hw : isDraw (allBlocks ι b) w) (ρ : Fin h → Measure (ι → ℝ)) (hρ : ∀ j, isLaw (ρ j))
    (dens : ∀ j, hasDensity (ρ j)) :
    ∀ᵐ p ∂Measure.pi ρ, ∀ R : Kind ι, R = lost ∨ R = pooled →
      ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → (∀ᵐ q ∂μ, ∃ j, q = p j) →
        sameReports R w (2*h) μ ν → μ = ν := by
  have all : ∀ᵐ p ∂Measure.pi ρ, ∀ c : ι → Fin h, (∃ i j, c i ≠ c j) → ∑ i, p (c i) i ≠ 1 := by
    rw [ae_all_iff]
    intro c
    by_cases nc : ∃ i j, c i ≠ c j
    · exact (generic_sum hρ dens c nc).mono fun p hp _ => hp
    · exact .of_forall fun p k => absurd k nc
  refine all.mono fun p hp R hR μ ν hμ hν cμ same => ?_
  refine determined hb hm hp hμ hν cμ fun B hB => ?_
  rcases hR with rfl | rfl
  · exact (lost_agree hμ hν (same.chances hw hB)).free
  · exact pooled_agree hμ hν (same.chances hw hB)

end ChangingBlocks
