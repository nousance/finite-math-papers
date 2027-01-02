module

public import FiniteMath.ExactWalk.PairEnergySharp
public import FiniteMath.ExactWalk.Counting
public import FiniteMath.ExactWalk.RealQuotRank
public import FiniteMath.ExactWalk.RealQuotBases
public import FiniteMath.ExactWalk.Cond
public import Review.WalkRangeProof.Rational
public import Review.WalkRangeProof.Packing

@[expose] public section

/-!
# Two copies of the columns outside a subspace

The columns outside a subspace split into three independent sets in the quotient. Two
bases of the quotient then differ in at least as many columns as there are free signs.
Parity bounds the number of masks for two copies of a hit. The energy estimate for the
two bases and the count of masks bound the atoms of the sign law from below.
-/

noncomputable section
namespace LazyWalk.Range

open Finset Matrix Submodule
open scoped Classical

/-- Reduction modulo two of an integer lattice has at most two to its rank elements. -/
lemma card_parity {J : Type} [Fintype J] (K : Submodule ℤ (J → ℤ)) (S : Finset (J → Bit))
    (hS : ∀ s ∈ S, ∃ z ∈ K, ∀ j, ((z j : ℤ) : Bit) = s j) :
    S.card ≤ 2 ^ Module.finrank ℤ K := by
  let b := Module.finBasis ℤ K
  let φ : (Fin (Module.finrank ℤ K) → Bit) → J → Bit :=
    fun c j => ∑ i, c i * (((b i : J → ℤ) j : ℤ) : Bit)
  have hsub : S ⊆ univ.image φ := by
    intro s hs
    obtain ⟨z, hz, hzs⟩ := hS s hs
    refine mem_image.mpr ⟨fun i => ((b.repr ⟨z, hz⟩ i : ℤ) : Bit), mem_univ _, ?_⟩
    funext j
    have h₁ := congrArg ((LinearMap.proj j : (J → ℤ) →ₗ[ℤ] ℤ) ∘ₗ K.subtype) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at h₁
    have h₂ : ∑ i, b.repr ⟨z, hz⟩ i * (b i : J → ℤ) j = z j := by
      refine Eq.trans (sum_congr rfl fun i _ => ?_) h₁
      rw [map_smul]
      rfl
    rw [← hzs j, ← h₂]
    push_cast
    rfl
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, show Fintype.card Bit = 2 from ZMod.card 2]

/-- An integer lattice of relations has rank at most the nullity of the rational matrix. -/
lemma relation_rank {J : Type} [Fintype J] {t : ℕ} (D : Matrix (Fin t) J ℚ) (h : D.rank = t)
    (K : Submodule ℤ (J → ℤ)) (hK : ∀ z ∈ K, D *ᵥ (fun j => (z j : ℚ)) = 0) :
    Module.finrank ℤ K + t ≤ Fintype.card J := by
  let b := Module.finBasis ℤ K
  let cast : (J → ℤ) →ₗ[ℤ] (J → ℚ) :=
    { toFun := fun z j => (z j : ℚ)
      map_add' := by intro x y; funext j; simp
      map_smul' := by intro c x; funext j; simp }
  have hc : Function.Injective cast := by
    intro x y hxy
    funext j
    exact Int.cast_injective (α := ℚ) (congrFun hxy j)
  let w : Fin (Module.finrank ℤ K) → LinearMap.ker D.mulVecLin :=
    fun i => ⟨cast (b i), by rw [LinearMap.mem_ker]; exact hK _ (b i).2⟩
  have hi : LinearIndependent ℤ fun i => cast (b i : J → ℤ) := by
    have h₁ := b.linearIndependent.map' (cast.comp K.subtype)
      (LinearMap.ker_eq_bot.mpr (hc.comp K.subtype_injective))
    exact h₁
  have hq : LinearIndependent ℚ fun i => cast (b i : J → ℤ) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp hi
  have hw : LinearIndependent ℚ w := by
    refine LinearIndependent.of_comp (LinearMap.ker D.mulVecLin).subtype ?_
    exact hq
  have h₂ := hw.fintype_card_le_finrank
  rw [Fintype.card_fin] at h₂
  have h₃ := D.mulVecLin.finrank_range_add_finrank_ker
  rw [D.finrank_range_mulVecLin, h, Module.finrank_pi] at h₃
  omega

variable {J : Type} [Fintype J] {t : ℕ}

private lemma ordered_basis {V : J → Fin t → ℚ} {S : Set J} (hs : LinearIndepOn ℚ V S)
    (ht : span ℚ (V '' S) = ⊤) :
    ∃ u : Fin t ↪ J, Set.range u = S ∧ LinearIndependent ℚ (V ∘ u) := by
  have hc : Fintype.card S = t := by
    have h := finrank_span_eq_card hs
    rw [← Set.image_eq_range, ht, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩, ?_, ?_⟩
  · ext i
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).2
    · intro hi
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  · exact hs.comp e e.injective

/-- A spanning family covered by three independent sets has two bases that differ in at
least as many members as the family has beyond its rank. -/
theorem exposed_bases (V : J → Fin t → ℚ) (S : Fin 3 → Finset J)
    (hS : ∀ a, LinearIndepOn ℚ V (S a : Set J)) (hcov : ∀ j, ∃ a, j ∈ S a)
    (htop : span ℚ (Set.range V) = ⊤) :
    ∃ u w : Fin t ↪ J, LinearIndependent ℚ (V ∘ u) ∧ LinearIndependent ℚ (V ∘ w) ∧
      Fintype.card J ≤ (Exact.exposed u w).card + t := by
  have full {s : Set J} (hs : LinearIndepOn ℚ V s) :
      span ℚ (V '' hs.extend (Set.subset_univ s)) = ⊤ := by
    rw [hs.span_image_extend_eq_span_image, Set.image_univ, htop]
  obtain ⟨u, hu, hui⟩ := ordered_basis ((hS 0).linearIndepOn_extend _) (full (hS 0))
  have hu₀ : ∀ j ∈ S 0, j ∈ Set.range u := by
    intro j hj
    rw [hu]
    exact (hS 0).subset_extend _ hj
  let R := univ.map u
  have hR (j) : j ∈ R ↔ j ∈ Set.range u := by simp [R, Set.mem_range]
  have hRc : R.card = t := by simp [R]
  have hcover : univ \ R ⊆ (S 1 \ R) ∪ (S 2 \ R) := by
    intro j hj
    have hj' := (mem_sdiff.mp hj).2
    obtain ⟨a, ha⟩ := hcov j
    fin_cases a
    · exact absurd ((hR j).mpr (hu₀ j ha)) hj'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hj'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha, hj'⟩)
  have hcount : Fintype.card J ≤ t + ((S 1 \ R).card + (S 2 \ R).card) := by
    have h₁ := (card_le_card hcover).trans (card_union_le _ _)
    have h₂ := card_sdiff_add_card_eq_card (subset_univ R)
    rw [card_univ, hRc] at h₂
    omega
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card J ≤ t + 2 * (S a \ R).card := by
    rcases le_total (S 1 \ R).card (S 2 \ R).card with h | h
    · exact ⟨2, by omega⟩
    · exact ⟨1, by omega⟩
  have hT : LinearIndepOn ℚ V ((S a \ R : Finset J) : Set J) :=
    (hS a).mono (coe_subset.mpr sdiff_subset)
  obtain ⟨w, hw, hwi⟩ := ordered_basis (hT.linearIndepOn_extend _) (full hT)
  have hex := Exact.exposed_lower_of_subset u w ((S a \ R : Finset J) : Set J)
    (by rw [hw]; exact hT.subset_extend _) (by
      rw [Set.disjoint_left]
      intro j hj hj'
      exact (mem_sdiff.mp (mem_coe.mp hj)).2 ((hR j).mpr hj'))
  refine ⟨u, w, hui, hwi, ?_⟩
  have hc : 2 * (S a \ R).card ≤ (Exact.exposed u w).card := by
    refine le_of_eq_of_le ?_ hex
    congr 1
    rw [← Set.toFinset_card, toFinset_coe]
  omega

/-- The count of masks and the energy of two bases bound the atoms from below. -/
theorem atoms_lower {h : ℕ} (D : Matrix (Fin t) J ℚ) (S : Fin 3 → Finset J)
    (hS : ∀ a, LinearIndepOn ℚ D.col (S a : Set J)) (hcov : ∀ j, ∃ a, j ∈ S a)
    (htop : span ℚ (Set.range D.col) = ⊤) (μ : (J → Bit) → ℝ) (hn : ∀ x, 0 ≤ μ x)
    (hone : (∑ x, μ x) = 1) (hcard : Fintype.card J = t + h) {q ρ : ℝ} (hq : 0 < q)
    (hatom : ∀ x, μ x ≤ q / 2 ^ h)
    (haff : ∃ z : Fin t → ℚ, ∀ x, 0 < μ x → D *ᵥ (fun j => (sign (x j) : ℚ)) = z)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hc : ∀ i j, i ≠ j → |Exact.corr μ i j| ≤ ρ) :
    Real.log 2 * ((1 - ρ ^ 2) * h / 4) ≤ 2 * Real.log q := by
  obtain ⟨u, w, hu, hw, hex⟩ := exposed_bases D.col S hS hcov htop
  have hu' := basis_real D u hu
  have hw' := basis_real D w hw
  have hrank : D.rank = t := by
    rw [← D.finrank_span_range_col, htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨z, hz⟩ := haff
  have hvec (x : J → Bit) : Exact.vec x = Rat.castHom ℝ ∘ fun j => (sign (x j) : ℚ) := by
    funext j; simp [Exact.vec]
  have haff' : ∃ z, ∀ x, 0 < μ x → (D.map (Rat.castHom ℝ)) *ᵥ Exact.vec x = z := by
    refine ⟨fun i => (z i : ℝ), fun x hx => ?_⟩
    funext i
    rw [hvec, ← RingHom.map_mulVec, hz x hx]
    rfl
  -- masks are reductions of integer relations
  let K : Submodule ℤ (J → ℤ) :=
    { carrier := {y | D *ᵥ (fun j => (y j : ℚ)) = 0}
      zero_mem' := by
        change D *ᵥ (fun j => (((0 : J → ℤ) j : ℤ) : ℚ)) = 0
        simp only [Pi.zero_apply, Int.cast_zero]
        exact D.mulVec_zero
      add_mem' := by
        intro x y hx hy
        change D *ᵥ (fun j => (((x + y) j : ℤ) : ℚ)) = 0
        have : (fun j => (((x + y) j : ℤ) : ℚ)) = (fun j => (x j : ℚ)) + fun j => (y j : ℚ) := by
          funext j; simp
        rw [this, mulVec_add, hx, hy, add_zero]
      smul_mem' := by
        intro c x hx
        change D *ᵥ (fun j => (((c • x) j : ℤ) : ℚ)) = 0
        have : (fun j => (((c • x) j : ℤ) : ℚ)) = (c : ℚ) • fun j => (x j : ℚ) := by
          funext j; simp
        rw [this, mulVec_smul, hx, smul_zero] }
  have hmasks : (Exact.masks μ).card ≤ 2 ^ h := by
    refine (card_parity K _ ?_).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    · intro s hs
      simp only [Exact.masks, mem_image, Prod.exists, mem_product, mem_filter, mem_univ,
        true_and] at hs
      obtain ⟨x, y, ⟨hx, hy⟩, rfl⟩ := hs
      refine ⟨fun j => ((x j).val : ℤ) - (y j).val, ?_, fun j => ?_⟩
      · change D *ᵥ (fun j => ((((x j).val : ℤ) - (y j).val : ℤ) : ℚ)) = 0
        have h₁ : (fun j => ((((x j).val : ℤ) - (y j).val : ℤ) : ℚ)) =
            (1 / 2 : ℚ) • ((fun j => (sign (x j) : ℚ)) - fun j => (sign (y j) : ℚ)) := by
          funext j
          simp only [sign, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          push_cast
          ring
        rw [h₁, mulVec_smul, mulVec_sub, hz x hx, hz y hy, sub_self, smul_zero]
      · push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_add_neg,
          ZMod.neg_eq_self_mod_two]
        rfl
    · have := relation_rank D hrank K fun z hz => hz
      omega
  have h₁ := Exact.counting_bound (D.map (Rat.castHom ℝ)) μ q hq hcard
    (Exact.rank_eq_of_goodBasis _ hu') hn hone hatom haff' hmasks
  have h₂ := Exact.pair_energy_sharp (D.map (Rat.castHom ℝ)) u w μ hu' hw' hn hone hρ hρ' hc
  have h₃ : (h : ℝ) ≤ (Exact.exposed u w).card := by
    have : h ≤ (Exact.exposed u w).card := by omega
    exact_mod_cast this
  have h₄ : (1 - ρ ^ 2) * h / 4 ≤ (1 - ρ ^ 2) * ((Exact.exposed u w).card : ℝ) / 4 := by
    have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ this) (by norm_num)
  have h₅ := mul_le_mul_of_nonneg_left (h₄.trans h₂) (Real.log_nonneg one_le_two)
  linarith

end LazyWalk.Range
