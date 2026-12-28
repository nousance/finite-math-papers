module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! # Covering a zonotope by one parallelepiped for each basis (Lemma 7.4)

Every point `∑ h_i v_i`, `0 ≤ h_i ≤ c`, lies in `c_I + ∑_{i ∈ I} [0,c] v_i` for some basis
`I ⊆ {v_i}`, with a single translate `c_I` for every `I`. For a generic cost the cheapest
representation of a generic point has a basis of free coordinates, and the signs of the reduced
costs, which depend on `I` only, fix the other coordinates. Other points follow by closure. -/

noncomputable section
namespace FiniteMath.SymmBox
open Finset Module Filter Topology
open scoped Classical

variable {s d : ℕ}

theorem poly_finite (a : Fin s → ℝ) (ha : ∃ i, a i ≠ 0) (C : ℝ) :
    {t : ℝ | ∑ i, a i * t ^ ((i:ℕ)+1) = C}.Finite := by
  let P : Polynomial ℝ := ∑ i, Polynomial.C (a i) * Polynomial.X ^ ((i:ℕ)+1) - Polynomial.C C
  have hP : P ≠ 0 := by
    obtain ⟨j, hj⟩ := ha
    intro h
    have h1 := congrArg (fun Q : Polynomial ℝ => Q.coeff ((j:ℕ)+1)) h
    simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_succ, Polynomial.coeff_zero, sub_zero] at h1
    rw [Finset.sum_eq_single j (fun i _ hi => by
      have : ¬ ((j:ℕ)+1 = (i:ℕ)+1) := fun h => hi (Fin.ext (by omega))
      rw [ite_eq_right this, mul_zero]) (by simp)] at h1
    simp at h1
    exact hj h1
  refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact sub_eq_zero.mpr ht

/-- A cost that is not zero on finitely many nonzero vectors. -/
theorem generic {κ : Type} [Finite κ] (a : κ → Fin s → ℝ) (ha : ∀ k, ∃ i, a k i ≠ 0) :
    ∃ w : Fin s → ℝ, ∀ k, ∑ i, a k i * w i ≠ 0 := by
  have h : (⋃ k, {t : ℝ | ∑ i, a k i * t ^ ((i:ℕ)+1) = 0}).Finite :=
    Set.finite_iUnion fun k => poly_finite (a k) (ha k) 0
  obtain ⟨t, ht⟩ := h.infinite_compl.nonempty
  refine ⟨fun i => t ^ ((i:ℕ)+1), fun k hk => ht (Set.mem_iUnion.mpr ⟨k, hk⟩)⟩

/-- Points with coordinates in `[0,c]`. -/
def Box (c : ℝ) (l : Fin s → ℝ) : Prop := ∀ i, 0 ≤ l i ∧ l i ≤ c

/-- A small step in an admissible direction. -/
theorem small_step {c : ℝ} (l δ : Fin s → ℝ) (hl : Box c l) (h1 : ∀ i, 0 < δ i → l i < c)
    (h2 : ∀ i, δ i < 0 → 0 < l i) : ∃ ε : ℝ, 0 < ε ∧ Box c (fun i => l i + ε * δ i) := by
  have key : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ l i + ε * δ i ∧ l i + ε * δ i ≤ c := by
    rw [eventually_all]
    intro i
    rcases lt_trichotomy (δ i) 0 with h | h | h
    · have hp : 0 < l i / (-δ i) := div_pos (h2 i h) (by linarith)
      filter_upwards [Ioo_mem_nhdsGT hp] with ε hε
      have := (lt_div_iff₀ (by linarith : 0 < -δ i)).mp hε.2
      have h3 : ε * δ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.1.le h.le
      exact ⟨by linarith, by linarith [(hl i).2]⟩
    · exact Eventually.of_forall fun ε => by rw [h, mul_zero, add_zero]; exact hl i
    · have hp : 0 < (c - l i) / δ i := div_pos (by linarith [h1 i h]) h
      filter_upwards [Ioo_mem_nhdsGT hp] with ε hε
      have := (lt_div_iff₀ h).mp hε.2
      have h3 : 0 ≤ ε * δ i := mul_nonneg hε.1.le h.le
      exact ⟨by linarith [(hl i).1], by linarith⟩
  have h0 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, h3, h4⟩ := (h0.and key).exists
  exact ⟨ε, h3, h4⟩

variable (v : Fin s → Fin d → ℝ)

/-- A basis among the `v_i`. -/
def IsBase (I : Finset (Fin s)) : Prop :=
  LinearIndepOn ℝ v (I : Set (Fin s)) ∧ Submodule.span ℝ (v '' (I : Set (Fin s))) = ⊤

theorem expand {I : Finset (Fin s)} (hI : Submodule.span ℝ (v '' (I : Set (Fin s))) = ⊤)
    (x : Fin d → ℝ) : ∃ k : Fin s → ℝ, (∀ i, i ∉ I → k i = 0) ∧ x = ∑ i, k i • v i := by
  have hx : x ∈ Submodule.span ℝ (v '' (I : Set (Fin s))) := by rw [hI]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hx
  refine ⟨fun i => if i ∈ I then c i else 0, fun i hi => by simp [hi], ?_⟩
  rw [← hc]
  simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]

/-- The cheapest representation of a point. -/
theorem cheapest {c : ℝ} (w h : Fin s → ℝ) (hh : Box c h) :
    ∃ l, Box c l ∧ ∑ i, l i • v i = ∑ i, h i • v i ∧
      ∀ l', Box c l' → ∑ i, l' i • v i = ∑ i, h i • v i → ∑ i, l i * w i ≤ ∑ i, l' i * w i := by
  let S : Set (Fin s → ℝ) := Set.Icc 0 (fun _ => c) ∩ {l | ∑ i, l i • v i = ∑ i, h i • v i}
  have hbox : ∀ l : Fin s → ℝ, l ∈ Set.Icc (0 : Fin s → ℝ) (fun _ => c) ↔ Box c l :=
    fun l => ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hS : IsCompact S := by
    refine isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hne : S.Nonempty := ⟨h, (hbox h).mpr hh, rfl⟩
  obtain ⟨l, hl, hmin⟩ := hS.exists_isMinOn (f := fun l => ∑ i, l i * w i) hne
    (Continuous.continuousOn (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const))
  exact ⟨l, (hbox l).mp hl.1, hl.2, fun l' h1 h2 => hmin ⟨(hbox l').mpr h1, h2⟩⟩

/-- The covering lemma. -/
theorem covering (hv : Submodule.span ℝ (Set.range v) = ⊤) {c : ℝ} (hc : 0 < c) :
    ∃ U : Finset (Fin s) → Finset (Fin s), ∀ h, Box c h → ∃ I, IsBase v I ∧ ∃ μ, Box c μ ∧
      ∑ i, h i • v i = (∑ i ∈ U I, c • v i) + ∑ i ∈ I, μ i • v i := by
  -- directions `e_j - κ_j`
  have hκ : ∀ q : Finset (Fin s) × Fin s, ∃ a : Fin s → ℝ, (∃ i, a i ≠ 0) ∧
      (IsBase v q.1 → q.2 ∉ q.1 → a q.2 = 1 ∧ (∀ i, i ∉ q.1 → i ≠ q.2 → a i = 0) ∧
        ∑ i, a i • v i = 0) := by
    rintro ⟨I, j⟩
    by_cases hI : IsBase v I ∧ j ∉ I
    · obtain ⟨k, hk1, hk2⟩ := expand v hI.1.2 (v j)
      have ha : (fun i => (if i = j then (1:ℝ) else 0) - k i) j = 1 := by simp [hk1 j hI.2]
      refine ⟨fun i => (if i = j then (1:ℝ) else 0) - k i, ⟨j, by rw [ha]; exact one_ne_zero⟩,
        fun _ _ => ⟨ha, fun i hi hij => by simp [hij, hk1 i hi], ?_⟩⟩
      simp only [sub_smul, Finset.sum_sub_distrib, ← hk2, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    · exact ⟨fun _ => 1, ⟨j, one_ne_zero⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hI⟩
  choose a ha0 ha using hκ
  obtain ⟨w, hw⟩ := generic a ha0
  let U : Finset (Fin s) → Finset (Fin s) := fun I =>
    univ.filter fun j => j ∉ I ∧ ∑ i, a (I, j) i * w i < 0
  let Good : (Fin d → ℝ) → Prop := fun r => ∃ I, IsBase v I ∧ ∃ μ, Box c μ ∧
      r = (∑ i ∈ U I, c • v i) + ∑ i ∈ I, μ i • v i
  refine ⟨U, ?_⟩
  -- generic points
  have hgen : ∀ h, Box c h → (∀ W F : Finset (Fin s),
      Submodule.span ℝ (v '' (F : Set (Fin s))) ≠ ⊤ →
      ∑ i, h i • v i - ∑ i ∈ W, c • v i ∉ Submodule.span ℝ (v '' (F : Set (Fin s)))) →
      Good (∑ i, h i • v i) := by
    intro h hh hnd
    obtain ⟨l, hl, hlr, hmin⟩ := cheapest v w h hh
    let F := univ.filter fun i => 0 < l i ∧ l i < c
    let W := univ.filter fun i => l i = c
    have hsplit : ∑ i, l i • v i = (∑ i ∈ W, c • v i) + ∑ i ∈ F, l i • v i := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : l i = c
      · simp [h1]
      · by_cases h2 : 0 < l i
        · have : l i < c := lt_of_le_of_ne (hl i).2 h1
          simp [h1, h2, this]
        · have : l i = 0 := le_antisymm (not_lt.mp h2) (hl i).1
          simp [this, hc.ne]
    have hF : Submodule.span ℝ (v '' (F : Set (Fin s))) = ⊤ := by
      by_contra hcon
      refine hnd W F hcon ?_
      rw [← hlr, hsplit, add_sub_cancel_left]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, hi, rfl⟩)
    obtain ⟨b, hbF, -, hbs, hbi⟩ := exists_linearIndepOn_extension
      (linearIndepOn_empty ℝ v) (Set.empty_subset (F : Set (Fin s)))
    let I := b.toFinite.toFinset
    have hIb : (I : Set (Fin s)) = b := by simp [I]
    have hI : IsBase v I := by
      refine ⟨by rw [hIb]; exact hbi, ?_⟩
      rw [hIb, eq_top_iff, ← hF, Submodule.span_le]
      exact hbs
    have hIF : ∀ i ∈ I, 0 < l i ∧ l i < c := by
      intro i hi
      have : i ∈ F := hbF (by rw [← hIb]; exact hi)
      exact (Finset.mem_filter.mp this).2
    -- the improvement step
    have himp : ∀ δ : Fin s → ℝ, ∑ i, δ i • v i = 0 → (∀ i, 0 < δ i → l i < c) →
        (∀ i, δ i < 0 → 0 < l i) → 0 ≤ ∑ i, δ i * w i := by
      intro δ h0 h1 h2
      obtain ⟨ε, he, hbox⟩ := small_step l δ hl h1 h2
      have h3 := hmin _ hbox (by
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, h0, smul_zero,
          add_zero]; exact hlr)
      have h4 : ∑ i, (l i + ε * δ i) * w i = ∑ i, l i * w i + ε * ∑ i, δ i * w i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h4] at h3
      exact nonneg_of_mul_nonneg_right (by linarith) he
    have hup : ∀ j ∉ I, l j < c → 0 ≤ ∑ i, a (I, j) i * w i := by
      intro j hj hlt
      obtain ⟨h1, h2, h3⟩ := ha (I, j) hI hj
      refine himp _ h3 (fun i hi => ?_) (fun i hi => ?_)
      · by_cases h4 : i ∈ I
        · exact (hIF i h4).2
        · by_cases h5 : i = j
          · rw [h5]; exact hlt
          · rw [h2 i h4 h5] at hi; exact absurd hi (lt_irrefl _)
      · by_cases h4 : i ∈ I
        · exact (hIF i h4).1
        · by_cases h5 : i = j
          · rw [h5, h1] at hi; linarith
          · rw [h2 i h4 h5] at hi; exact absurd hi (lt_irrefl _)
    have hdown : ∀ j ∉ I, 0 < l j → ∑ i, a (I, j) i * w i ≤ 0 := by
      intro j hj hlt
      obtain ⟨h1, h2, h3⟩ := ha (I, j) hI hj
      have := himp (fun i => -a (I, j) i) (by
          simp only [neg_smul, Finset.sum_neg_distrib, h3, neg_zero]) (fun i hi => ?_) (fun i hi => ?_)
      · simp only [neg_mul, Finset.sum_neg_distrib] at this; linarith
      · by_cases h4 : i ∈ I
        · exact (hIF i h4).2
        · by_cases h5 : i = j
          · rw [h5, h1] at hi; linarith
          · rw [h2 i h4 h5] at hi; simp at hi
      · by_cases h4 : i ∈ I
        · exact (hIF i h4).1
        · by_cases h5 : i = j
          · rw [h5]; exact hlt
          · rw [h2 i h4 h5] at hi; simp at hi
    have hFI : F = I := by
      ext j
      constructor
      · intro hj
        by_contra hjI
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        exact hw (I, j) (le_antisymm (hdown j hjI h1) (hup j hjI h2))
      · intro hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIF j hj⟩
    have hWU : W = U I := by
      ext j
      simp only [W, U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        have hjI : j ∉ I := fun h => by have := (hIF j h).2; linarith
        exact ⟨hjI, lt_of_le_of_ne (hdown j hjI (by linarith)) (hw (I, j))⟩
      · rintro ⟨hjI, hneg⟩
        by_contra hne
        have := hup j hjI (lt_of_le_of_ne (hl j).2 hne)
        linarith
    refine ⟨I, hI, l, hl, ?_⟩
    rw [← hlr, hsplit, hFI, hWU]
  -- closure
  intro h hh
  let g : Fin s → ℝ := fun i => if h i = 0 then c else 0
  have hg : ∀ i, g i - h i ≠ 0 := by
    intro i; simp only [g]; split_ifs with h0
    · rw [h0, sub_zero]; exact hc.ne'
    · simpa using h0
  have hg' : Box c g := by
    intro i; simp only [g]; split_ifs
    · exact ⟨hc.le, le_refl _⟩
    · exact ⟨le_refl _, hc.le⟩
  let path : ℝ → Fin s → ℝ := fun t i => h i + (g i - h i) * t ^ ((i:ℕ)+1)
  have hpath : Continuous fun t => ∑ i, path t i • v i := by
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun t : ℝ => h i + (g i - h i) * t ^ ((i:ℕ)+1) :=
      continuous_const.add (continuous_const.mul (continuous_id.pow _))
    exact h1.smul continuous_const
  have hclosed : IsClosed {r | Good r} := by
    have e : {r | Good r} = ⋃ I ∈ {I : Finset (Fin s) | IsBase v I},
        (fun μ : Fin s → ℝ => (∑ i ∈ U I, c • v i) + ∑ i ∈ I, μ i • v i) ''
          Set.Icc 0 (fun _ => c) := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop, Good]
      constructor
      · rintro ⟨I, hI, μ, hμ, rfl⟩
        exact ⟨I, hI, μ, ⟨fun i => (hμ i).1, fun i => (hμ i).2⟩, rfl⟩
      · rintro ⟨I, hI, μ, hμ, rfl⟩
        exact ⟨I, hI, μ, fun i => ⟨hμ.1 i, hμ.2 i⟩, rfl⟩
    rw [e]
    refine (Set.toFinite _).isClosed_biUnion fun I _ => ?_
    refine (isCompact_Icc.image ?_).isClosed
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const)
  -- the exceptional parameters
  have hbad : ∀ q : Finset (Fin s) × Finset (Fin s), ∃ B : Set ℝ, B.Finite ∧
      (Submodule.span ℝ (v '' (q.2 : Set (Fin s))) ≠ ⊤ → ∀ t, t ∉ B →
        ∑ i, path t i • v i - ∑ i ∈ q.1, c • v i ∉ Submodule.span ℝ (v '' (q.2 : Set (Fin s)))) := by
    rintro ⟨W, F⟩
    by_cases hF : Submodule.span ℝ (v '' (F : Set (Fin s))) = ⊤
    · exact ⟨∅, Set.finite_empty, fun h => absurd hF h⟩
    · obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hF)
      have hex : ∃ i, (g i - h i) * φ (v i) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hφ
        have h1 : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact (mul_eq_zero.mp (hcon i)).resolve_left (hg i)
        rw [hv] at h1
        exact LinearMap.ker_eq_top.mp (top_le_iff.mp h1)
      refine ⟨_, poly_finite (fun i => (g i - h i) * φ (v i)) hex
        (φ (∑ i ∈ W, c • v i) - φ (∑ i, h i • v i)), fun _ t ht hmem => ht ?_⟩
      have h1 : φ (∑ i, path t i • v i - ∑ i ∈ W, c • v i) = 0 := hle hmem
      have h2 : φ (∑ i, path t i • v i) = φ (∑ i, h i • v i) +
          ∑ i, (g i - h i) * φ (v i) * t ^ ((i:ℕ)+1) := by
        simp only [path, map_sum, map_smul, smul_eq_mul]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [map_sub, h2] at h1
      change ∑ i, (g i - h i) * φ (v i) * t ^ ((i:ℕ)+1) = _
      linarith
  choose Bad hBad1 hBad2 using hbad
  have hBfin : (⋃ q, Bad q).Finite := Set.finite_iUnion hBad1
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), Good (∑ i, path t i • v i) := by
    have h1 : ((⋃ q, Bad q) \ {0})ᶜ ∈ 𝓝 (0:ℝ) :=
      (hBfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), mem_nhdsWithin_of_mem_nhds h1] with t ht1 ht2
    have ht3 : t ∉ ⋃ q, Bad q := fun h => ht2 ⟨h, ht1.1.ne'⟩
    refine hgen (path t) (fun i => ?_) fun W F hF =>
      hBad2 (W, F) hF t fun h => ht3 (Set.mem_iUnion.mpr ⟨_, h⟩)
    have h2 : 0 ≤ t ^ ((i:ℕ)+1) := pow_nonneg ht1.1.le _
    have h3 : t ^ ((i:ℕ)+1) ≤ 1 := pow_le_one₀ ht1.1.le ht1.2.le
    have h4 := hh i
    have h5 := hg' i
    have e : path t i = (1 - t ^ ((i:ℕ)+1)) * h i + t ^ ((i:ℕ)+1) * g i := by
      simp only [path]; ring
    rw [e]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) h4.1) (mul_nonneg h2 h5.1)
    · nlinarith
  have hlim : Tendsto (fun t => ∑ i, path t i • v i) (𝓝[>] (0:ℝ)) (𝓝 (∑ i, h i • v i)) := by
    have := (hpath.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa [path] using this
  exact hclosed.mem_of_tendsto hlim hev

end FiniteMath.SymmBox
