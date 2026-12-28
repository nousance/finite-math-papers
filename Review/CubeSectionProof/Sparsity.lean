module

public import Review.CubeSectionProof.SectionCoordinates
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
/-!
# Almost all cube section sizes are missing

The union below ranges over all ambient dimensions. Allowing translations
also covers the linear sections in Groenland and Johnston, Conjecture C.
-/

noncomputable section
namespace CubeSections
open Module Finset Filter
open scoped Classical Topology

/-- All sizes for real affine k-planes in all finite dimensions. -/
def sizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ),
    finrank ℝ V = k ∧ q = (sectionPoints V o).ncard}

/-- The linear special case, H(∞, k) in the arXiv version. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

theorem linear_subset (k : ℕ) : linearSizes k ⊆ sizes k := by
  rintro q ⟨n,V,h,rfl⟩
  exact ⟨n,V,0,h,by simp [sectionPoints]⟩

theorem sparse_cover (k M : ℕ) :
    {q ∈ sizes k | 2^k ≤ M*q} ⊆ (↑(sums k (length M)) : Set ℕ) := by
  rintro q ⟨⟨n,V,o,h,rfl⟩,hd⟩
  obtain ⟨I,f,c,e,he,hI⟩ := project V
  obtain ⟨a,b,ha⟩ := coordinates V o c e he
  have hu : #(univ : Finset I) = k := by rw [card_univ,hI,h]
  rw [ha,← hu] at hd ⊢
  exact sparse_sums a b hd

theorem polynomial_bound (k M : ℕ) :
    {q ∈ sizes k | 2^k ≤ M*q}.ncard ≤ (k+2)^length M := by
  apply le_trans (Set.ncard_le_ncard (sparse_cover k M))
  rw [Set.ncard_coe_finset]
  exact card_sums _ _

theorem cover {M : ℕ} (k : ℕ) (hM : 0 < M) :
    sizes k ⊆ (↑(range (2^k / M + 1) ∪ sums k (length M)) : Set ℕ) := by
  intro q hq
  apply mem_union.mpr
  rcases le_total (2^k) (M*q) with hd|hd
  · exact Or.inr (sparse_cover k M ⟨hq,hd⟩)
  · rw [mul_comm] at hd
    exact Or.inl (mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hM).mpr hd)))

theorem finite_sizes (k : ℕ) : (sizes k).Finite :=
  (Finset.finite_toSet _).subset (cover k (M := 1) (by decide))

theorem sizes_bound {M : ℕ} (k : ℕ) (hM : 0 < M) :
    (sizes k).ncard ≤ 2^k/M+1 + (k+2)^length M := by
  apply le_trans (Set.ncard_le_ncard (cover k hM))
  rw [Set.ncard_coe_finset]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (le_of_eq (card_range _)) (card_sums _ _))

lemma tail_small (l : ℕ) :
    Tendsto (fun k : ℕ => (1 + ((k:ℝ)+2)^l) / 2^k) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt l (show (1:ℝ) < 2 by norm_num)
  have ht := h.comp (tendsto_add_atTop_nat 2)
  have ht' : Tendsto (fun k : ℕ => ((k:ℝ)+2)^l / 2^k) atTop (𝓝 0) := by
    have aux := ht.const_mul 4
    rw [mul_zero] at aux
    apply aux.congr'
    filter_upwards with k
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat,pow_add]
    ring
  have hc := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1:ℝ) < 2 by norm_num)
  simp only [pow_zero] at hc
  simpa only [zero_add,add_div] using hc.add ht'

/-- A uniform little-o bound over all ambient dimensions, even for translates. -/
theorem density_zero :
    Tendsto (fun k : ℕ => ((sizes k).ncard : ℝ) / 2^k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
  let M := m+1
  have hM : 0 < M := Nat.succ_pos _
  have hδ : 1/(M:ℝ) < ε/2 := by simpa [M] using hm
  filter_upwards [(tail_small (length M)).eventually (gt_mem_nhds (half_pos hε))] with k hk
  have hh : (((2^k/M : ℕ) : ℝ)) / 2^k ≤ 1/(M:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast Nat.mul_div_le (2^k) M
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((((2^k/M : ℕ) : ℝ)) + (1 + ((k:ℝ)+2)^length M)) / 2^k := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← add_assoc]
      exact_mod_cast sizes_bound k hM
    _ < ε/2 + ε/2 := by
      rw [add_div]
      exact add_lt_add (hh.trans_lt hδ) hk
    _ = ε := add_halves ε


theorem linear_density_zero :
    Tendsto (fun k : ℕ => ((linearSizes k).ncard : ℝ) / 2^k) atTop (𝓝 0) := by
  apply squeeze_zero (fun k => by positivity) _ density_zero
  intro k
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_le_ncard (linear_subset k) (finite_sizes k)

/-- Any fixed positive interval length, even with the window allowed to move. -/
theorem any_window (S : ℕ → Set ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => ((S k ∩ sizes k).ncard : ℝ) / (δ * 2^k)) atTop (𝓝 0) := by
  have h := density_zero.div_const δ
  rw [zero_div] at h
  apply squeeze_zero (fun k => by positivity) _ h
  intro k
  rw [mul_comm δ, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hδ.le
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (finite_sizes k)

/-- Groenland and Johnston, Conjecture C, with ε = 1/2 for every M. -/
theorem conjecture_C (M : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ((Set.Icc 0 (2^(k-M)) ∩ linearSizes k).ncard : ℝ) ≤ (1-ε)*2^(k-M) := by
  have hε : 0 < (1 / (2:ℝ)) / 2^M := by positivity
  obtain ⟨k₁,hk₁⟩ := eventually_atTop.1 (linear_density_zero.eventually (gt_mem_nhds hε))
  refine ⟨1/2,by norm_num,max M k₁,?_⟩
  intro k hk
  obtain ⟨hM,hk'⟩ := max_le_iff.mp hk
  have h : ((linearSizes k).ncard : ℝ) / 2^k < 1/2 / 2^M := hk₁ k hk'
  have h' := (div_lt_iff₀ (by positivity : (0:ℝ)<2^k)).mp h
  have hf : (linearSizes k).Finite := (finite_sizes k).subset (linear_subset k)
  apply le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_right hf))
  apply h'.le.trans
  rw [show (2:ℝ)^k = 2^M * 2^(k-M) by rw [← pow_add, Nat.add_sub_of_le hM]]
  have ht : (2:ℝ)^M ≠ 0 := by positivity
  rw [← mul_assoc,div_mul_cancel₀ _ ht]
  norm_num

end CubeSections
