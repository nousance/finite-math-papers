module

public import Review.SymmNamingPeelingProof.Gram
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Intrinsic peeling (Lemma 7.2) -/

noncomputable section
namespace FiniteMath.SymmPeeling
open Finset Module FiniteMath.SymmNaming
open scoped Classical Pointwise

variable {s d : ℕ}

/-- The lattice `L_X`, the integer span of the differences of `X`. -/
def diffLattice (X : Finset (Fin s → ℤ)) : Submodule ℤ (Fin s → ℤ) :=
  Submodule.span ℤ ((X : Set (Fin s → ℤ)) - (X : Set (Fin s → ℤ)))

/-- `d_X`, the dimension of the rational span of the differences of `X`. -/
def diffDim (X : Finset (Fin s → ℤ)) : ℕ :=
  finrank ℚ (Submodule.span ℚ ((fun v : Fin s → ℤ => fun i => (v i : ℚ)) ''
    ((X : Set (Fin s → ℤ)) - (X : Set (Fin s → ℤ)))))

/-- The covolume `Δ_X` of `L_X`: the square root of the Gram determinant of a basis. -/
def covol (X : Finset (Fin s → ℤ)) : ℝ :=
  let b := Module.Free.chooseBasis ℤ (diffLattice X)
  Real.sqrt (Matrix.det (Matrix.of fun k l => ∑ i, ((b k : Fin s → ℤ) i * (b l : Fin s → ℤ) i : ℝ)))

/-- The uniform law of `y - y₀` (`y ∈ Y`) on `L_Y / p L_Y` is `K`-spread. -/
def Spread (p : ℕ) (K : ℝ) (Y : Finset (Fin s → ℤ)) (y₀ : Fin s → ℤ) : Prop :=
  ∀ (H : AddSubgroup (diffLattice Y)), (∀ x, p • x ∈ H) → ∀ x : diffLattice Y,
    ((Y.filter fun y => ∃ v ∈ H, (v : Fin s → ℤ) = y - y₀ - x).card : ℝ) / Y.card ≤
      (2:ℝ) ^ (-(Real.logb p H.index) / K)

/-- Coordinates of the differences of `X`. -/
def diffCoords {X : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice X) :
    Set (Fin d → ℤ) := {v | ∃ y ∈ X, ∃ y' ∈ X, (e v).1 = y - y'}

theorem diffCoords_span {X : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice X) :
    Submodule.span ℤ (diffCoords e) = ⊤ := by
  let φ : (Fin d → ℤ) →ₗ[ℤ] (Fin s → ℤ) := (diffLattice X).subtype ∘ₗ e.toLinearMap
  have h1 : diffLattice X ≤ (Submodule.span ℤ (diffCoords e)).map φ := by
    unfold diffLattice
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, y', hy', rfl⟩
    have hm : y - y' ∈ diffLattice X := Submodule.subset_span ⟨y, hy, y', hy', rfl⟩
    have he : (e (e.symm ⟨y - y', hm⟩)).1 = y - y' := by rw [LinearEquiv.apply_symm_apply]
    exact ⟨e.symm ⟨y - y', hm⟩, Submodule.subset_span ⟨y, hy, y', hy', he⟩, he⟩
  rw [eq_top_iff]
  intro v _
  obtain ⟨w, hw, hwv⟩ := h1 (e v).2
  have : e w = e v := Subtype.ext hwv
  rwa [e.injective this] at hw

theorem diffCoords_small {X : Finset (Fin s → ℤ)} (hX : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1)
    (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice X) : ∀ w ∈ diffCoords e, ∀ i, |(e w).1 i| ≤ 1 := by
  rintro w ⟨y, hy, y', hy', h⟩ i
  rw [h, Pi.sub_apply]
  rcases hX y hy i with h1 | h1 <;> rcases hX y' hy' i with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- The order of the chosen lattice basis. -/
abbrev latDim (X : Finset (Fin s → ℤ)) : ℕ :=
  Fintype.card (Module.Free.ChooseBasisIndex ℤ (diffLattice X))

/-- The chosen lattice basis as coordinates. -/
def frame (X : Finset (Fin s → ℤ)) : (Fin (latDim X) → ℤ) ≃ₗ[ℤ] diffLattice X :=
  ((Module.Free.chooseBasis ℤ (diffLattice X)).reindex (Fintype.equivFin _)).equivFun.symm

theorem equivFun_symm_single {n : ℕ} {L : Submodule ℤ (Fin s → ℤ)} (b : Basis (Fin n) ℤ L)
    (k : Fin n) : b.equivFun.symm (Pi.single k 1) = b k := by
  rw [Basis.equivFun_symm_apply]
  simp [Pi.single_apply]

theorem covol_eq (X : Finset (Fin s → ℤ)) : covol X = Real.sqrt (gram (vecs (frame X))) := by
  change Real.sqrt (Matrix.det (Matrix.of fun k l => ∑ i,
    (((Module.Free.chooseBasis ℤ (diffLattice X) k : Fin s → ℤ) i : ℝ) *
      (Module.Free.chooseBasis ℤ (diffLattice X) l : Fin s → ℤ) i))) = Real.sqrt (Matrix.det _)
  congr 1
  refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self
    (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (diffLattice X)))
    (rowsR (vecs (frame X)) * (rowsR (vecs (frame X))).transpose))
  congr 1
  have h : ∀ k, vecs (frame X) (Fintype.equivFin _ k) =
      (Module.Free.chooseBasis ℤ (diffLattice X) k : Fin s → ℤ) := by
    intro k
    unfold vecs frame
    rw [equivFun_symm_single, Basis.reindex_apply, Equiv.symm_apply_apply]
  ext k l
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply, rowsR, Matrix.transpose_apply, h]

theorem latDim_le (X : Finset (Fin s → ℤ)) : latDim X ≤ s := card_le_of_li _ (vecs_liQ (frame X))

theorem latDim_le_diffDim (X : Finset (Fin s → ℤ)) : latDim X ≤ diffDim X := by
  unfold diffDim
  set D := Submodule.span ℚ ((fun v : Fin s → ℤ => fun i => (v i : ℚ)) ''
    ((X : Set (Fin s → ℤ)) - (X : Set (Fin s → ℤ))))
  have hmem : ∀ v ∈ diffLattice X, (fun i => (v i : ℚ)) ∈ D := by
    intro v hv
    unfold diffLattice at hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => convert Submodule.zero_mem _ using 1
    | add x y _ _ hx hy => convert Submodule.add_mem _ hx hy using 1; funext k; simp
    | smul c x _ hx => convert Submodule.smul_mem _ (c:ℚ) hx using 1; funext k; simp
  have h1 : LinearIndependent ℚ fun k =>
      (⟨_, hmem _ ((frame X) (Pi.single k 1)).2⟩ : D) :=
    LinearIndependent.of_comp D.subtype (vecs_liQ (frame X))
  simpa using h1.fintype_card_le_finrank

/-- The part of `X` in a coset of a subgroup of the difference lattice. -/
def part {X : Finset (Fin s → ℤ)} (H : AddSubgroup (diffLattice X)) (y₀ : Fin s → ℤ)
    (x : diffLattice X) : Finset (Fin s → ℤ) :=
  X.filter fun y => ∃ v ∈ H, (v : Fin s → ℤ) = y - y₀ - x

theorem part_step {X : Finset (Fin s → ℤ)} (hX : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) {p : ℕ} (hp : 0 < p)
    (H : AddSubgroup (diffLattice X)) (hH : ∀ x, p • x ∈ H) (y₀ : Fin s → ℤ) (x : diffLattice X) :
    latDim (part H y₀ x) ≤ latDim X ∧ (H.index:ℝ)^2 * gram (vecs (frame X)) ≤
      ((p:ℝ)^2 * (max s 1 : ℕ)) ^ (latDim X - latDim (part H y₀ x)) *
        gram (vecs (frame (part H y₀ x))) := by
  set X' := part H y₀ x
  have hsub : diffLattice X' ≤ (AddSubgroup.toIntSubmodule H).map (diffLattice X).subtype := by
    unfold diffLattice
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, y', hy', rfl⟩
    obtain ⟨-, v, hv, ev⟩ := Finset.mem_filter.mp hy
    obtain ⟨-, v', hv', ev'⟩ := Finset.mem_filter.mp hy'
    refine ⟨v - v', H.sub_mem hv hv', ?_⟩
    change v.1 - v'.1 = y - y'
    rw [ev, ev']; simp
  let e := frame X
  let e' := frame X'
  have h0 : ∀ k, ∃ c : Fin (latDim X) → ℤ, e c ∈ H ∧ (e c).1 = vecs e' k := by
    intro k
    obtain ⟨u, hu, hu'⟩ := hsub (e' (Pi.single k 1)).2
    exact ⟨e.symm u, by rw [LinearEquiv.apply_symm_apply]; exact hu,
      by rw [LinearEquiv.apply_symm_apply]; exact hu'⟩
  choose c hc1 hc2 using h0
  have hli : LinearIndependent ℤ c := by
    refine LinearIndependent.of_comp ((diffLattice X).subtype ∘ₗ e.toLinearMap) ?_
    have : (((diffLattice X).subtype ∘ₗ e.toLinearMap) ∘ c) = vecs e' := funext hc2
    rw [this]; exact vecs_li e'
  have := gram_step e p hp (diffCoords e) (span_rat_of_int _ (diffCoords_span _))
    (diffCoords_small hX _) (H.comap e.toAddEquiv.toAddMonoidHom)
    (fun v => by
      rw [AddSubgroup.mem_comap, map_nsmul]; exact hH _)
    c (cast_li c hli) hc1 (max s 1) (le_max_left _ _)
  rw [AddSubgroup.index_comap_of_surjective _ e.surjective] at this
  have h2 : (fun k => (e (c k)).1) = vecs e' := funext hc2
  rw [h2] at this
  exact this

theorem covol_pos (X : Finset (Fin s → ℤ)) : 0 < covol X := by
  rw [covol_eq]; exact Real.sqrt_pos.mpr (gram_pos _ (vecs_liQ _))

/-- The root of the previous bound. -/
theorem covol_step {X : Finset (Fin s → ℤ)} (hX : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) {p : ℕ}
    (hp : 0 < p) (H : AddSubgroup (diffLattice X)) (hH : ∀ x, p • x ∈ H) (y₀ : Fin s → ℤ)
    (x : diffLattice X) : latDim (part H y₀ x) ≤ latDim X ∧ (H.index:ℝ) * covol X ≤
      (p * Real.sqrt (max s 1 : ℕ)) ^ (latDim X - latDim (part H y₀ x)) *
        covol (part H y₀ x) := by
  obtain ⟨h1, h2⟩ := part_step hX hp H hH y₀ x
  refine ⟨h1, ?_⟩
  have h3 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), ← covol_eq, ← covol_eq] at h3
  have h4 : ((p:ℝ)^2 * (max s 1 : ℕ)) = (p * Real.sqrt (max s 1 : ℕ))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [h4, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)] at h3
  exact h3

/-- The covolume of the difference lattice is at most `(p √s)^d`. -/
theorem covol_le {X : Finset (Fin s → ℤ)} (hX : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) {p : ℕ}
    (hp : 0 < p) : covol X ≤ (p * Real.sqrt (max s 1 : ℕ)) ^ latDim X := by
  have := (gram_step (frame X) p hp (diffCoords (frame X))
    (span_rat_of_int _ (diffCoords_span _)) (diffCoords_small hX _) ⊤ (fun _ => trivial)
    (d' := 0) (fun k => k.elim0) linearIndependent_empty_type (fun k => k.elim0) (max s 1)
    (le_max_left _ _)).2
  rw [gram_zero, AddSubgroup.index_top, Nat.sub_zero, mul_one, Nat.cast_one, one_pow, one_mul] at this
  rw [covol_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, this.trans (le_of_eq ?_)⟩
  rw [← pow_mul, mul_comm (latDim X) 2, pow_mul]
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- The potential. -/
def pot (p : ℕ) (X : Finset (Fin s → ℤ)) : ℝ :=
  latDim X * Real.logb 2 (p * Real.sqrt (max s 1 : ℕ)) - Real.logb 2 (covol X)

theorem base_pos {p : ℕ} (hp : 0 < p) : (0:ℝ) < p * Real.sqrt (max s 1 : ℕ) := by
  have : (0:ℝ) < p := by exact_mod_cast hp
  have h2 : (0:ℝ) < (max s 1 : ℕ) := by exact_mod_cast (by omega : 0 < max s 1)
  have := Real.sqrt_pos.mpr h2
  positivity

theorem pot_nonneg {X : Finset (Fin s → ℤ)} (hX : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) {p : ℕ}
    (hp : 0 < p) : 0 ≤ pot p X := by
  unfold pot
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (covol_pos X) (covol_le hX hp)
  rw [Real.logb_pow] at this
  linarith

theorem pot_step {X : Finset (Fin s → ℤ)} (hX : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) {p : ℕ}
    (hp : 0 < p) (H : AddSubgroup (diffLattice X)) (hH : ∀ x, p • x ∈ H) (h0 : H.index ≠ 0)
    (y₀ : Fin s → ℤ) (x : diffLattice X) :
    Real.logb 2 H.index ≤ pot p X - pot p (part H y₀ x) := by
  obtain ⟨h1, h2⟩ := covol_step hX hp H hH y₀ x
  have ha := covol_pos X
  have hb := covol_pos (part H y₀ x)
  have hi : (0:ℝ) < H.index := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hps := base_pos (s := s) hp
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
  rw [Real.logb_mul hi.ne' ha.ne', Real.logb_mul (by positivity) hb.ne', Real.logb_pow,
    Nat.cast_sub h1] at this
  unfold pot
  linarith

/-- Lemma 7.2 for every prime (indeed every integer `p ≥ 2`). -/
theorem peeling (p : ℕ) (hp : 2 ≤ p) (K : ℝ) (hK : 1 ≤ K) (X : Finset (Fin s → ℤ))
    (hX : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) (hne : X.Nonempty) :
    ∃ Y ⊆ X, Y.Nonempty ∧ (∀ y₀ ∈ Y, Spread p K Y y₀) ∧
      Real.logb 2 (X.card / Y.card) ≤
        (diffDim X * Real.logb 2 (p * Real.sqrt s) - Real.logb 2 (covol X)) /
          (K * Real.logb 2 p) := by
  have hp0 : 0 < p := by omega
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlp : 0 < Real.logb 2 (p:ℝ) := Real.logb_pos (by norm_num) hp1
  have hK0 : 0 < K * Real.logb 2 p := by positivity
  let F := X.powerset.filter Finset.Nonempty
  have hF : F.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self X, hne⟩⟩
  obtain ⟨Y, hY, hmax⟩ := F.exists_max_image (fun Y => K * Real.logb 2 p * Real.logb 2 (Y.card : ℝ) - pot p Y) hF
  obtain ⟨hYX, hYne⟩ := Finset.mem_filter.mp hY
  rw [Finset.mem_powerset] at hYX
  have hYc : ∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1 := fun y hy => hX y (hYX hy)
  have cX : (0:ℝ) < X.card := by exact_mod_cast hne.card_pos
  have cY : (0:ℝ) < Y.card := by exact_mod_cast hYne.card_pos
  refine ⟨Y, hYX, hYne, ?_, ?_⟩
  · intro y₀ _ H hH x
    by_contra hcon
    rw [not_le] at hcon
    change _ < ((part H y₀ x).card : ℝ) / _ at hcon
    have hle : ((part H y₀ x).card : ℝ) / Y.card ≤ 1 := by
      rw [div_le_one cY]; exact_mod_cast Finset.card_filter_le _ _
    have hpos : (0:ℝ) < (part H y₀ x).card := by
      have h1 : (0:ℝ) < ((part H y₀ x).card : ℝ) / Y.card := lt_trans (by positivity) hcon
      by_contra h2
      have : ((part H y₀ x).card : ℝ) = 0 := le_antisymm (not_lt.mp h2) (by positivity)
      rw [this, zero_div] at h1; exact lt_irrefl _ h1
    have h0 : H.index ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, Real.logb_zero, neg_zero, zero_div, Real.rpow_zero] at hcon
      linarith
    have hstep := pot_step hYc hp0 H hH h0 y₀ x
    have hm := hmax (part H y₀ x) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hYX), by
        rw [← Finset.card_pos]; exact_mod_cast hpos⟩)
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hcon
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_div hpos.ne' cY.ne'] at hlog
    have hpr : Real.logb p H.index * Real.logb 2 p = Real.logb 2 H.index := by
      unfold Real.logb
      have : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
      field_simp
    have h5 : -(Real.logb p H.index) <
        K * (Real.logb 2 (part H y₀ x).card - Real.logb 2 Y.card) := by
      rw [div_lt_iff₀ (by linarith : 0 < K)] at hlog; linarith
    have h6 := mul_lt_mul_of_pos_right h5 hlp
    have h7 : K * Real.logb 2 p * Real.logb 2 (part H y₀ x).card - pot p (part H y₀ x) ≤
      K * Real.logb 2 p * Real.logb 2 Y.card - pot p Y := hm
    nlinarith
  · have hm : K * Real.logb 2 p * Real.logb 2 (X.card:ℝ) - pot p X ≤
        K * Real.logb 2 p * Real.logb 2 (Y.card:ℝ) - pot p Y :=
      hmax X (Finset.mem_filter.mpr ⟨Finset.mem_powerset_self X, hne⟩)
    rw [Real.logb_div cX.ne' cY.ne', le_div_iff₀ hK0]
    have h1 := pot_nonneg hYc hp0
    have h2 : pot p X ≤ diffDim X * Real.logb 2 (p * Real.sqrt s) - Real.logb 2 (covol X) := by
      unfold pot
      have h3 : (latDim X : ℝ) ≤ diffDim X := by exact_mod_cast latDim_le_diffDim X
      rcases Nat.eq_zero_or_pos s with hs | hs
      · have h4 : latDim X = 0 := by have := latDim_le X; omega
        rw [h4]
        subst hs
        simp
      · have h5 : max s 1 = s := by omega
        rw [h5]
        have h6 : 0 ≤ Real.logb 2 ((p:ℝ) * Real.sqrt s) := by
          refine Real.logb_nonneg (by norm_num) ?_
          have : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
          nlinarith
        have := mul_le_mul_of_nonneg_right h3 h6
        linarith
    linarith

end FiniteMath.SymmPeeling
