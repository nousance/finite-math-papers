module

public import Review.SymmNamingProof.Lattice
public import Review.SymmCatalogueProof.Interface

@[expose] public section

/-! # Peeling with the largest maximal minor (input for Theorem 10.1)

The variant of Lemma 7.2 with potential `d log₂ (p s) - log₂ a`, where `a` is the largest
`d × d` minor of a basis of the difference lattice. The loss is `O(s T_s / K)` bits. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset Module
open scoped Classical Pointwise

variable {s d : ℕ}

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

theorem diffCoords_small {X : Finset (Fin s → ℤ)} (hX : IsCube X)
    (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice X) : ∀ w ∈ diffCoords e, ∀ i, |(e w).1 i| ≤ 1 := by
  rintro w ⟨y, hy, y', hy', h⟩ i
  rw [h, Pi.sub_apply]
  rcases hX y hy i with h1 | h1 <;> rcases hX y' hy' i with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- The rank of the difference lattice. -/
def latDim (X : Finset (Fin s → ℤ)) : ℕ := (exists_frame (diffLattice X)).choose

/-- A choice of coordinates of the difference lattice. -/
def frame (X : Finset (Fin s → ℤ)) : (Fin (latDim X) → ℤ) ≃ₗ[ℤ] diffLattice X :=
  (exists_frame (diffLattice X)).choose_spec.some

/-- The largest maximal minor of the difference lattice. -/
def latMinor (X : Finset (Fin s → ℤ)) : ℕ := topMinor (vecs (frame X))

theorem latMinor_pos (X : Finset (Fin s → ℤ)) : 1 ≤ latMinor X := topMinor_pos _ (vecs_liQ _)

theorem latDim_le (X : Finset (Fin s → ℤ)) : latDim X ≤ s := card_le_of_li _ (vecs_liQ (frame X))

theorem latMinor_le {X : Finset (Fin s → ℤ)} (hX : IsCube X) {p : ℕ} (hp : 0 < p) :
    latMinor X ≤ (p * s) ^ latDim X := by
  have := (minor_step (frame X) p hp (diffCoords (frame X))
    (span_rat_of_int _ (diffCoords_span _)) (diffCoords_small hX _) ⊤ (fun _ => trivial)
    (d' := 0) (fun k => k.elim0) linearIndependent_empty_type (fun k => k.elim0) s (latDim_le X)).2
  rw [topMinor_zero, AddSubgroup.index_top] at this
  rw [one_mul, mul_one, Nat.sub_zero] at this
  exact this

/-- The part of `X` in a coset of a subgroup of the difference lattice. -/
def part {X : Finset (Fin s → ℤ)} (H : AddSubgroup (diffLattice X)) (y₀ : Fin s → ℤ)
    (x : diffLattice X) : Finset (Fin s → ℤ) :=
  X.filter fun y => ∃ v ∈ H, (v : Fin s → ℤ) = y - y₀ - x

theorem part_step {X : Finset (Fin s → ℤ)} (hX : IsCube X) {p : ℕ} (hp : 0 < p)
    (H : AddSubgroup (diffLattice X)) (hH : ∀ x, p • x ∈ H) (y₀ : Fin s → ℤ) (x : diffLattice X) :
    latDim (part H y₀ x) ≤ latDim X ∧ H.index * latMinor X ≤
      (p * s) ^ (latDim X - latDim (part H y₀ x)) * latMinor (part H y₀ x) := by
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
  have := minor_step e p hp (diffCoords e) (span_rat_of_int _ (diffCoords_span _))
    (diffCoords_small hX _) (H.comap e.toAddEquiv.toAddMonoidHom)
    (fun v => by
      rw [AddSubgroup.mem_comap, map_nsmul]; exact hH _)
    c (cast_li c hli) hc1 s (latDim_le X)
  rw [AddSubgroup.index_comap_of_surjective _ e.surjective] at this
  have h2 : (fun k => (e (c k)).1) = vecs e' := funext hc2
  rw [h2] at this
  exact this

/-- The potential. -/
def pot (p : ℕ) (X : Finset (Fin s → ℤ)) : ℝ :=
  latDim X * Real.logb 2 (p * s) - Real.logb 2 (latMinor X)

theorem pot_nonneg {X : Finset (Fin s → ℤ)} (hX : IsCube X) {p : ℕ} (hp : 0 < p) :
    0 ≤ pot p X := by
  unfold pot
  have h := latMinor_le hX hp
  have h1 : (latMinor X : ℝ) ≤ ((p:ℝ) * s) ^ latDim X := by exact_mod_cast h
  have h2 : (0:ℝ) < latMinor X := by exact_mod_cast latMinor_pos X
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) h2 h1
  rw [Real.logb_pow] at this
  linarith

theorem pot_step {X : Finset (Fin s → ℤ)} (hX : IsCube X) {p : ℕ} (hp : 0 < p) (hs : 1 ≤ s)
    (H : AddSubgroup (diffLattice X)) (hH : ∀ x, p • x ∈ H) (h0 : H.index ≠ 0) (y₀ : Fin s → ℤ)
    (x : diffLattice X) : Real.logb 2 H.index ≤ pot p X - pot p (part H y₀ x) := by
  obtain ⟨h1, h2⟩ := part_step hX hp H hH y₀ x
  have ha : (0:ℝ) < latMinor X := by exact_mod_cast latMinor_pos X
  have hb : (0:ℝ) < latMinor (part H y₀ x) := by exact_mod_cast latMinor_pos _
  have hi : (0:ℝ) < H.index := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hps : (0:ℝ) < (p:ℝ) * s := by positivity
  have h3 : (H.index : ℝ) * latMinor X ≤
      ((p:ℝ) * s) ^ (latDim X - latDim (part H y₀ x)) * latMinor (part H y₀ x) := by
    exact_mod_cast h2
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h3
  rw [Real.logb_mul hi.ne' ha.ne', Real.logb_mul (by positivity) hb.ne', Real.logb_pow,
    Nat.cast_sub h1] at this
  unfold pot
  linarith

/-- Input 1 of the naming theorem. -/
theorem peeling_input (p : ℕ) (hp : 2 ≤ p) : PeelingInput p := by
  refine ⟨Real.logb 2 p + 1, ?_, ?_⟩
  · have : 0 ≤ Real.logb 2 (p:ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ p))
    linarith
  intro s K hs hK X hX hne
  have hK0 : 0 < K := by linarith
  let F := X.powerset.filter Finset.Nonempty
  have hF : F.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self X, hne⟩⟩
  obtain ⟨Y, hY, hmax⟩ := F.exists_max_image (fun Y => K * Real.logb 2 (Y.card : ℝ) - pot p Y) hF
  obtain ⟨hYX, hYne⟩ := Finset.mem_filter.mp hY
  rw [Finset.mem_powerset] at hYX
  have hYc : IsCube Y := fun y hy => hX y (hYX hy)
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
    have hstep := pot_step hYc (by omega) hs H hH h0 y₀ x
    have hm := hmax (part H y₀ x) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hYX), by
        rw [← Finset.card_pos]; exact_mod_cast hpos⟩)
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hcon
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_div hpos.ne' cY.ne'] at hlog
    have hi1 : (1:ℝ) ≤ H.index := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hpr : Real.logb p H.index ≤ Real.logb 2 H.index := by
      unfold Real.logb
      apply div_le_div_of_nonneg_left (Real.log_nonneg hi1) (Real.log_pos (by norm_num))
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hp)
    have h5 : -(Real.logb p H.index) <
        K * (Real.logb 2 (part H y₀ x).card - Real.logb 2 Y.card) := by
      rw [div_lt_iff₀ hK0] at hlog; linarith
    nlinarith
  · have hm := hmax X (Finset.mem_filter.mpr ⟨Finset.mem_powerset_self X, hne⟩)
    change K * Real.logb 2 (X.card:ℝ) - pot p X ≤ K * Real.logb 2 (Y.card:ℝ) - pot p Y at hm
    rw [Real.logb_div cX.ne' cY.ne', le_div_iff₀ hK0]
    have h1 := pot_nonneg hYc (by omega : 0 < p)
    have h2 : pot p X ≤ (Real.logb 2 p + 1) * (s * bigT s) := by
      have a1 : 0 ≤ Real.logb 2 (latMinor X : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast latMinor_pos X)
      have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
      have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
      have a2 : Real.logb 2 ((p:ℝ) * s) = Real.logb 2 p + Real.logb 2 s :=
        Real.logb_mul (by positivity) (by positivity)
      have a3 : Real.logb 2 (s:ℝ) ≤ bigT s :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      have a4 : 1 ≤ bigT s := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
          (by linarith : (2:ℝ) ≤ s + 2)
        rwa [Real.logb_self_eq_one (by norm_num)] at this
      have a5 : 0 ≤ Real.logb 2 (p:ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
      have a6 : 0 ≤ Real.logb 2 (s:ℝ) := Real.logb_nonneg (by norm_num) hs'
      have a7 : (latDim X : ℝ) ≤ s := by exact_mod_cast latDim_le X
      have a8 : Real.logb 2 ((p:ℝ) * s) ≤ (Real.logb 2 p + 1) * bigT s := by
        rw [a2]; nlinarith
      have a9 : (0:ℝ) ≤ Real.logb 2 ((p:ℝ) * s) := by rw [a2]; linarith
      unfold pot
      calc _ ≤ (latDim X : ℝ) * Real.logb 2 ((p:ℝ) * s) := by linarith
        _ ≤ s * ((Real.logb 2 p + 1) * bigT s) := mul_le_mul a7 a8 a9 (by linarith)
        _ = _ := by ring
    linarith

end FiniteMath.SymmNaming
