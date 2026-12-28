module

public import Review.SymmPrimeProof.Pieces
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Spread sets, peeling at several primes, and biased pairings of spread laws -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmPrime
open FiniteMath.SymmCount Finset Module
open scoped Classical

/-- The direction of the affine span of the image of `I`. -/
def direction (p : ℕ) {ι V : Type} [AddCommGroup V] [Module (ZMod p) V] (l : ι → V) (I : Finset ι) :
    Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {v | ∃ x ∈ I, ∃ y ∈ I, v = l x - l y}

/-- `K`-spread sets. -/
def SpreadOn (p : ℕ) {ι V : Type} [AddCommGroup V] [Module (ZMod p) V] (K : ℝ) (l : ι → V)
    (I : Finset ι) : Prop :=
  ∀ (H : Submodule (ZMod p) V) (a : V), ((I.filter fun x => l x - a ∈ H).card : ℝ) ≤
    (2:ℝ)^(-((finrank (ZMod p) (direction p l I) : ℝ) -
      finrank (ZMod p) (H ⊓ direction p l I : Submodule (ZMod p) V)) / K) * I.card

theorem direction_mono {p : ℕ} {ι V : Type} [AddCommGroup V] [Module (ZMod p) V] (l : ι → V)
    {I J : Finset ι} (h : I ⊆ J) : direction p l I ≤ direction p l J :=
  Submodule.span_mono fun _ ⟨x, hx, y, hy, e⟩ => ⟨x, h hx, y, h hy, e⟩

theorem peeling {ι : Type} (I : Finset ι) (hI : I.Nonempty) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ → ℕ) (l : (p : ℕ) → ι → Fin (r p) → ZMod p) (K : ℝ) (hK : 1 ≤ K) :
    ∃ J ⊆ I, J.Nonempty ∧ (∀ p ∈ P, SpreadOn p K (l p) J) ∧
      Real.logb 2 ((I.card : ℝ)/J.card) ≤
        ∑ p ∈ P, ((finrank (ZMod p) (direction p (l p) I) : ℝ) -
          finrank (ZMod p) (direction p (l p) J)) / K ∧
      ∑ p ∈ P, ((finrank (ZMod p) (direction p (l p) I) : ℝ) -
          finrank (ZMod p) (direction p (l p) J)) / K ≤ ∑ p ∈ P, (r p : ℝ) / K := by
  have K0 : 0 < K := by linarith
  let A : Finset ι → ℝ := fun J => ∑ p ∈ P, (finrank (ZMod p) (direction p (l p) J) : ℝ) / K
  let Φ : Finset ι → ℝ := fun J => (J.card : ℝ) * (2:ℝ)^(-A J)
  obtain ⟨J, hJ, hmax⟩ := exists_max_image (I.powerset.filter Finset.Nonempty) Φ
    ⟨I, mem_filter.2 ⟨mem_powerset_self I, hI⟩⟩
  obtain ⟨hJI, hne⟩ := mem_filter.1 hJ
  rw [mem_powerset] at hJI
  have J0 : (0:ℝ) < J.card := by exact_mod_cast hne.card_pos
  have I0 : (0:ℝ) < I.card := by exact_mod_cast hI.card_pos
  have e : ∀ J : Finset ι, ∑ p ∈ P, ((finrank (ZMod p) (direction p (l p) I) : ℝ) -
          finrank (ZMod p) (direction p (l p) J)) / K = A I - A J := by
    intro J; simp only [A, ← sum_sub_distrib, sub_div]
  refine ⟨J, hJI, hne, fun p hp H a => ?_, ?_, ?_⟩
  · have := Fact.mk (hP p hp)
    set J' := J.filter fun x => l p x - a ∈ H with hJ'
    set D := direction p (l p) J with hD
    rcases J'.eq_empty_or_nonempty with h0 | hne'
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    have JJ : J' ⊆ J := filter_subset _ _
    have h1 := hmax J' (mem_filter.2 ⟨mem_powerset.2 (JJ.trans hJI), hne'⟩)
    have h2 : direction p (l p) J' ≤ H ⊓ D := by
      refine le_inf (Submodule.span_le.2 ?_) (direction_mono _ JJ)
      rintro v ⟨x, hx, y, hy, rfl⟩
      have := H.sub_mem (mem_filter.1 hx).2 (mem_filter.1 hy).2
      rwa [sub_sub_sub_cancel_right] at this
    have h3 : A J' ≤ A J - ((finrank (ZMod p) D : ℝ) - finrank (ZMod p) (H ⊓ D : Submodule _ _)) / K := by
      have h4 : A J - A J' = ∑ p ∈ P, ((finrank (ZMod p) (direction p (l p) J) : ℝ) -
          finrank (ZMod p) (direction p (l p) J')) / K := by
        simp only [A, ← sum_sub_distrib, sub_div]
      have h5 : ((finrank (ZMod p) D : ℝ) - finrank (ZMod p) (direction p (l p) J')) / K ≤ A J - A J' := by
        rw [h4]
        refine single_le_sum (f := fun p => ((finrank (ZMod p) (direction p (l p) J) : ℝ) -
          finrank (ZMod p) (direction p (l p) J')) / K) (fun p' hp' => ?_) hp
        have := Fact.mk (hP p' hp')
        have : (finrank (ZMod p') (direction p' (l p') J') : ℝ) ≤ finrank (ZMod p') (direction p' (l p') J) := by
          exact_mod_cast Submodule.finrank_mono (direction_mono _ JJ)
        exact div_nonneg (by linarith) K0.le
      have h6 : (finrank (ZMod p) (direction p (l p) J') : ℝ) ≤ finrank (ZMod p) (H ⊓ D : Submodule _ _) := by
        exact_mod_cast Submodule.finrank_mono h2
      have h7 : ((finrank (ZMod p) D : ℝ) - finrank (ZMod p) (H ⊓ D : Submodule _ _)) / K ≤
          ((finrank (ZMod p) D : ℝ) - finrank (ZMod p) (direction p (l p) J')) / K := by gcongr
      linarith
    set c := ((finrank (ZMod p) D : ℝ) - finrank (ZMod p) (H ⊓ D : Submodule _ _)) / K with hc
    have h8 : (J'.card : ℝ) * (2:ℝ)^(-A J') ≤ J.card * (2:ℝ)^(-A J) := h1
    have h9 : (2:ℝ)^(-A J) * (2:ℝ)^c ≤ (2:ℝ)^(-A J') := by
      rw [← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have a0 : (0:ℝ) < (2:ℝ)^(-A J) := by positivity
    have c0 : (0:ℝ) < (2:ℝ)^c := by positivity
    have h10 : (J'.card : ℝ) * (2:ℝ)^c ≤ J.card := by
      refine le_of_mul_le_mul_right ?_ a0
      calc (J'.card : ℝ) * (2:ℝ)^c * (2:ℝ)^(-A J) = J'.card * ((2:ℝ)^(-A J) * (2:ℝ)^c) := by ring
        _ ≤ J'.card * (2:ℝ)^(-A J') := by gcongr
        _ ≤ _ := h8
    rw [neg_div, Real.rpow_neg two_pos.le, inv_mul_eq_div, le_div_iff₀ c0]
    exact h10
  · rw [e, Real.logb_le_iff_le_rpow one_lt_two (by positivity), div_le_iff₀ J0]
    have h1 : (I.card : ℝ) * (2:ℝ)^(-A I) ≤ J.card * (2:ℝ)^(-A J) :=
      hmax I (mem_filter.2 ⟨mem_powerset_self I, hI⟩)
    have h2 : (2:ℝ)^(A I - A J) = (2:ℝ)^(-A J) * (2:ℝ)^(A I) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [h2]
    have a0 : (0:ℝ) < (2:ℝ)^(A I) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 a0.le
    rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h3
    linarith
  · refine sum_le_sum fun p hp => ?_
    have := Fact.mk (hP p hp)
    have h1 : finrank (ZMod p) (direction p (l p) I) ≤ r p :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    have h2 : (finrank (ZMod p) (direction p (l p) I) : ℝ) ≤ r p := by exact_mod_cast h1
    have h3 : (0:ℝ) ≤ finrank (ZMod p) (direction p (l p) J) := Nat.cast_nonneg _
    gcongr; linarith

variable {p : ℕ} [Fact p.Prime]

/-- Spreadness in the affine span gives the spreadness used for character sums. -/
theorem spreadMod_of {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] {I : Type}
    [Fintype I] (P : I → ℝ) (u : I → V) (K : ℝ) (D : Submodule (ZMod p) V)
    (h : ∀ (H : Submodule (ZMod p) V) (a : V), ∑ i ∈ univ.filter (fun i => u i - a ∈ H), P i ≤
      (2:ℝ)^(-((finrank (ZMod p) D : ℝ) - finrank (ZMod p) (H ⊓ D : Submodule (ZMod p) V)) / K))
    (a : V) (ha : ∀ i, u i - a ∈ D.toAddSubgroup) :
    SpreadMod p K (labelLaw (fun i => (⟨u i - a, ha i⟩ : D.toAddSubgroup)) P) := by
  intro H' _ z
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let H : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (H'.map D.toAddSubgroup.subtype)
  have mH : ∀ (y : V) (hy : y ∈ D.toAddSubgroup), y ∈ H ↔ (⟨y, hy⟩ : D.toAddSubgroup) ∈ H' := by
    intro y hy
    constructor
    · rintro ⟨w, hw, e⟩
      have : w = ⟨y, hy⟩ := Subtype.ext e
      rwa [← this]
    · intro hw; exact ⟨_, hw, rfl⟩
  have HD : H ≤ D := by
    rintro y ⟨w, -, rfl⟩; exact w.2
  have cV : ∀ B : Submodule (ZMod p) V, Nat.card B = p ^ finrank (ZMod p) B :=
    fun B => by rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have c1 : Nat.card H' = Nat.card H :=
    Nat.card_congr (H'.equivMapOfInjective _ Subtype.val_injective).toEquiv
  have hle : finrank (ZMod p) H ≤ finrank (ZMod p) D := Submodule.finrank_mono HD
  have hi : H'.index = p ^ (finrank (ZMod p) D - finrank (ZMod p) H) := by
    have h1 := H'.card_mul_index
    have h2 : Nat.card D.toAddSubgroup = p ^ finrank (ZMod p) D := cV D
    rw [h2, c1, cV H] at h1
    refine Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos (finrank (ZMod p) H)) ?_
    rw [h1, ← pow_add]; congr 1; omega
  rw [hi, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one p1, mul_one, Nat.cast_sub hle, labelLaw_sum]
  have := h H (a + z.1)
  rw [inf_eq_left.2 HD] at this
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) this
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rw [← sub_sub, mH _ (D.sub_mem (ha i) z.2)]
  rfl

/-- The direction of the affine span of a law. -/
def lawDirection (p : ℕ) {V : Type} [AddCommGroup V] [Module (ZMod p) V] (μ : V → ℝ) :
    Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {v | ∃ x y, μ x ≠ 0 ∧ μ y ≠ 0 ∧ v = x - y}

/-- `K`-spread laws. -/
def SpreadLaw (p : ℕ) {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] (K : ℝ)
    (μ : V → ℝ) : Prop :=
  ∀ (H : Submodule (ZMod p) V) (a : V), ∑ x ∈ univ.filter (fun x => x - a ∈ H), μ x ≤
    (2:ℝ)^(-((finrank (ZMod p) (lawDirection p μ) : ℝ) -
      finrank (ZMod p) (H ⊓ lawDirection p μ : Submodule (ZMod p) V)) / K)

variable {E₁ E₂ : Type} [AddCommGroup E₁] [Module (ZMod p) E₁] [Fintype E₁]
  [AddCommGroup E₂] [Module (ZMod p) E₂] [Fintype E₂]

/-- The number of values of a form on two subspaces is a power of `p`. -/
theorem restrict_card (b : E₁ →ₗ[ZMod p] E₂ →ₗ[ZMod p] ZMod p) (B : E₁ →+ E₂ →+ ZMod p)
    (hB : ∀ x y, B x y = b x y) (D₁ : Submodule (ZMod p) E₁) (D₂ : Submodule (ZMod p) E₂) :
    Nat.card (restrict B D₁.toAddSubgroup D₂.toAddSubgroup).range =
      p ^ finrank (ZMod p) (LinearMap.range (b.domRestrict₁₂ D₁ D₂)) := by
  have c : ∀ W : Submodule (ZMod p) (D₂ →ₗ[ZMod p] ZMod p), Nat.card W = p ^ finrank (ZMod p) W :=
    fun W => by
      have : Finite W := Module.finite_of_finite (ZMod p)
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [← c]
  refine Nat.card_congr (Equiv.symm (Equiv.ofBijective (fun f => ⟨f.1.toAddMonoidHom, ?_⟩) ⟨?_, ?_⟩))
  · obtain ⟨_, x, rfl⟩ := f
    exact ⟨x, AddMonoidHom.ext fun y => hB _ _⟩
  · intro f g h
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    exact DFunLike.congr_fun (congrArg Subtype.val h) y
  · rintro ⟨_, x, rfl⟩
    exact ⟨⟨_, x, rfl⟩, Subtype.ext (AddMonoidHom.ext fun y => (hB _ _).symm)⟩

/-- Lemma 5.4 for one number `m` of summands. -/
theorem pairing_rank {K : ℝ} {m : ℕ} (hm : GrowthAt p K m) (μ : E₁ → ℝ) (ν : E₂ → ℝ)
    (hμ : IsLaw μ) (hν : IsLaw ν) (sμ : SpreadLaw p K μ) (sν : SpreadLaw p K ν)
    (b : E₁ →ₗ[ZMod p] E₂ →ₗ[ZMod p] ZMod p) (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) (γ : ℝ)
    (h0 : 0 < γ) (hγ : γ ≤ ‖∑ u, ∑ v, (μ u : ℂ) * ν v * ψ (b u v)‖) :
    (finrank (ZMod p) (LinearMap.range
      (b.domRestrict₁₂ (lawDirection p μ) (lawDirection p ν))) : ℝ) ≤ cost m γ / Real.logb 2 p := by
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0 < Real.logb 2 p := logp_pos
  let B : E₁ →+ E₂ →+ ZMod p := AddMonoidHom.mk' (fun x => (b x).toAddMonoidHom)
    (fun x y => by ext z; simp)
  have ex : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] {μ : V → ℝ}, IsLaw μ →
      ∃ u, μ u ≠ 0 := by
    intro V _ _ _ μ h
    by_contra hcon
    push Not at hcon
    have := h.total
    rw [sum_eq_zero fun x _ => hcon x] at this
    exact zero_ne_one this
  obtain ⟨u₀, hu₀⟩ := ex hμ
  obtain ⟨v₀, hv₀⟩ := ex hν
  have sub : ∀ {V : Type} [Fintype V] (μ : V → ℝ) {M : Type} [AddCommMonoid M] (f : V → M)
      (_ : ∀ x, μ x = 0 → f x = 0), ∑ x : {x // μ x ≠ 0}, f x.1 = ∑ x, f x := by
    intro V _ μ M _ f hf
    rw [← sum_subtype (univ.filter fun x => μ x ≠ 0) (fun x => by simp) f, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rfl
    · exact (hf x (not_not.1 h)).symm
  have sp : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] {μ : V → ℝ} {u₀ : V}
      (_ : μ u₀ ≠ 0) (_ : SpreadLaw p K μ),
      ∃ h : ∀ i : {x // μ x ≠ 0}, i.1 - u₀ ∈ (lawDirection p μ).toAddSubgroup,
      SpreadMod p K (labelLaw (fun i : {x // μ x ≠ 0} =>
        (⟨i.1 - u₀, h i⟩ : (lawDirection p μ).toAddSubgroup)) (fun i => μ i.1)) := by
    intro V _ _ _ μ u₀ hu₀ s
    have h : ∀ i : {x // μ x ≠ 0}, i.1 - u₀ ∈ (lawDirection p μ).toAddSubgroup :=
      fun i => Submodule.subset_span ⟨i.1, u₀, i.2, hu₀, rfl⟩
    refine ⟨h, spreadMod_of (fun i : {x // μ x ≠ 0} => μ i.1) (fun i => i.1) K (lawDirection p μ)
      (fun H a => ?_) u₀ h⟩
    refine le_trans (le_of_eq ?_) (s H a)
    rw [sum_filter, sum_filter]
    exact sub μ (fun x => if x - a ∈ H then μ x else 0) (fun x hx => by simp [hx])
  obtain ⟨hu, s1⟩ := sp hu₀ sμ
  obtain ⟨hv, s2⟩ := sp hv₀ sν
  have key := affine_image hm B ψ hψ (fun i : {x // μ x ≠ 0} => μ i.1) (fun j : {x // ν x ≠ 0} => ν j.1)
    (fun i => hμ.nonneg _) (by rw [sub μ μ fun _ h => h]; exact hμ.total)
    (fun i => hν.nonneg _) (by rw [sub ν ν fun _ h => h]; exact hν.total)
    (fun i => i.1) (fun j => j.1) _ u₀ hu s1 _ v₀ hv s2 γ h0 (hγ.trans (le_of_eq (by
      congr 1
      rw [← sub μ (fun u => ∑ v, (μ u : ℂ) * ν v * ψ (b u v)) (fun x h => by simp [h])]
      refine sum_congr rfl fun u _ => ?_
      exact (sub ν (fun v => (μ u.1 : ℂ) * ν v * ψ (b u.1 v)) (fun x h => by simp [h])).symm)))
  rw [restrict_card b B (fun _ _ => rfl), Nat.cast_pow, Real.logb_pow] at key
  rwa [le_div_iff₀ lp]

/-- The matrix of the pairing on the supports. -/
theorem pairing_matrix (μ : E₁ → ℝ) (ν : E₂ → ℝ) (hμ : ∃ u, μ u ≠ 0) (hν : ∃ v, ν v ≠ 0)
    (b : E₁ →ₗ[ZMod p] E₂ →ₗ[ZMod p] ZMod p) :
    (Matrix.of fun (u : {u // μ u ≠ 0}) (v : {v // ν v ≠ 0}) => b u.1 v.1).rank ≤
      finrank (ZMod p) (LinearMap.range
        (b.domRestrict₁₂ (lawDirection p μ) (lawDirection p ν))) + 2 := by
  obtain ⟨u₀, hu₀⟩ := hμ
  obtain ⟨v₀, hv₀⟩ := hν
  set R := LinearMap.range (b.domRestrict₁₂ (lawDirection p μ) (lawDirection p ν)) with hR
  let ev : (lawDirection p ν →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] ({v // ν v ≠ 0} → ZMod p) :=
    { toFun := fun f v => f ⟨v.1 - v₀, Submodule.subset_span ⟨v.1, v₀, v.2, hv₀, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g₁ : {v // ν v ≠ 0} → ZMod p := fun v => b u₀ v.1
  let g₂ : {v // ν v ≠ 0} → ZMod p := fun _ => 1
  let W := R.map ev ⊔ Submodule.span (ZMod p) {g₁, g₂}
  have hW : finrank (ZMod p) W ≤ finrank (ZMod p) R + 2 := by
    have h2 : finrank (ZMod p) (Submodule.span (ZMod p) {g₁, g₂}) ≤ 2 := by
      have := finrank_span_finset_le_card (R := ZMod p) ({g₁, g₂} : Finset ({v // ν v ≠ 0} → ZMod p))
      rw [coe_insert, coe_singleton] at this
      exact this.trans card_le_two
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (add_le_add (Submodule.finrank_map_le _ _) h2)
  refine le_trans ?_ hW
  rw [← Matrix.finrank_span_range_row]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨u, rfl⟩
  have hu : u.1 - u₀ ∈ lawDirection p μ := Submodule.subset_span ⟨u.1, u₀, u.2, hu₀, rfl⟩
  have e : (Matrix.of fun (u : {u // μ u ≠ 0}) (v : {v // ν v ≠ 0}) => b u.1 v.1).row u =
      ev (b.domRestrict₁₂ (lawDirection p μ) (lawDirection p ν) ⟨_, hu⟩) +
        (g₁ + (b u.1 v₀ - b u₀ v₀) • g₂) := by
    funext v
    change b u.1 v.1 = b (u.1 - u₀) (v.1 - v₀) + (b u₀ v.1 + (b u.1 v₀ - b u₀ v₀) * 1)
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]; ring
  rw [e]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ⟨_, rfl⟩) (Submodule.add_mem _
    (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

end FiniteMath.SymmPrime
