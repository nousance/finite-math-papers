module

public import Review.SymmNamingProof.Lattice
public import Review.SymmNamingProof.Fibre
public import Review.SymmNamingProof.Sums
public import Review.SymmNamingBoxProof.Tiling
public import Review.SymmNamingBoxProof.Floor

@[expose] public section

/-! # The box inequality (Lemma 7.4) -/

noncomputable section
namespace FiniteMath.SymmBox
open Finset Module FiniteMath.SymmNaming
open scoped Classical Pointwise

variable {s d : ℕ}

/-- A set of points of the cube, as integer vectors. -/
def IsCube (Y : Finset (Fin s → ℤ)) : Prop := ∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1

/-- The same points as rational vectors. -/
def toRat (Y : Finset (Fin s → ℤ)) : Finset (Fin s → ℚ) := Y.image fun y i => (y i : ℚ)

/-- The lattice `L_Y`, the integer span of the differences of `Y`. -/
def diffLattice (Y : Finset (Fin s → ℤ)) : Submodule ℤ (Fin s → ℤ) :=
  Submodule.span ℤ ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))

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

/-- All sums of `m` members of `Z`. -/
def sums {V : Type} [AddCommMonoid V] (m : ℕ) (Z : Finset V) : Finset V :=
  (Fintype.piFinset fun _ : Fin m => Z).image fun f => ∑ i, f i

theorem card_image_mono {α β γ : Type} [DecidableEq β] [DecidableEq γ] (P : Finset α) (φ : α → β) (ψ : α → γ)
    (h : ∀ x ∈ P, ∀ y ∈ P, ψ x = ψ y → φ x = φ y) : (P.image φ).card ≤ (P.image ψ).card := by
  have h0 : ∀ b : β, ∃ x : Option α, b ∈ P.image φ → ∃ a ∈ P, x = some a ∧ φ a = b := by
    intro b
    by_cases hb : b ∈ P.image φ
    · obtain ⟨a, ha, e⟩ := Finset.mem_image.mp hb
      exact ⟨some a, fun _ => ⟨a, ha, rfl, e⟩⟩
    · exact ⟨none, fun h => absurd h hb⟩
  choose r hr using h0
  have : (P.image φ).card ≤ ((P.image ψ).image some).card := by
    refine Finset.card_le_card_of_injOn (fun b => (r b).map ψ) ?_ ?_
    · intro b hb
      obtain ⟨a, ha, e, -⟩ := hr b hb
      simp only [e, Option.map_some]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
    · intro b hb b' hb' he
      obtain ⟨a, ha, e, rfl⟩ := hr b hb
      obtain ⟨a', ha', e', rfl⟩ := hr b' hb'
      simp only [e, e', Option.map_some, Option.some.injEq] at he
      exact h a ha a' ha' he
  rwa [Finset.card_image_of_injective _ (Option.some_injective _)] at this

theorem mem_sums {V : Type} [AddCommMonoid V] {m : ℕ} {Z : Finset V} {t : V} :
    t ∈ sums m Z ↔ ∃ g : Fin m → V, (∀ j, g j ∈ Z) ∧ ∑ i, g i = t := by
  unfold sums
  rw [Finset.mem_image]
  simp only [Fintype.mem_piFinset]

/-- Restrictions of cube words to `D_Y` are determined by the sums of lattice rows. -/
theorem restrictions_le_image {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y)
    (B : ℕ) : restrictions B (toRat Y) ≤
      ((Fintype.piFinset fun _ : Fin s => Finset.range B).image
        fun h => ∑ i, (h i : ℤ) • (fun k => vecs e k i)).card := by
  have h2 : (cubeF s B) = (Fintype.piFinset fun _ : Fin s => Finset.range B).image
      fun h i => (h i : ℚ) := by
    ext w
    rw [mem_cubeF, Finset.mem_image]
    constructor
    · intro h; choose n hn hn' using h
      exact ⟨n, by simpa using hn, funext hn'⟩
    · rintro ⟨n, hn, rfl⟩ i
      exact ⟨n i, by simpa using Fintype.mem_piFinset.mp hn i, rfl⟩
  unfold restrictions
  rw [h2, Finset.image_image]
  refine card_image_mono _ _ _ fun x _ y _ hxy => ?_
  simp only [Function.comp, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  have h3 : ∀ k, ∑ i, ((x i : ℚ) - y i) * vecs e k i = 0 := by
    intro k
    have := congrFun hxy k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    have h4 : ∑ i, (x i : ℚ) * vecs e k i = ∑ i, (y i : ℚ) * vecs e k i := by exact_mod_cast this
    simp only [sub_mul, Finset.sum_sub_distrib, h4, sub_self]
  intro w hw
  unfold diffSpan at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a', ha', b', hb', rfl⟩ := hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha')
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have hm : a - b ∈ diffLattice Y := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
    have h5 : ∀ i, (a i : ℚ) - b i = ∑ k, ((e.symm ⟨a - b, hm⟩) k : ℚ) * vecs e k i := by
      intro i
      have := frame_coord e (e.symm ⟨a - b, hm⟩) i
      rw [LinearEquiv.apply_symm_apply] at this
      have h6 : a i - b i = _ := this
      exact_mod_cast h6
    simp only [dotProduct, Pi.sub_apply]
    calc _ = ∑ i, ∑ k, ((e.symm ⟨a - b, hm⟩) k : ℚ) * (((x i : ℚ) - y i) * vecs e k i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h5, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [← Finset.mul_sum, h3, mul_zero]
  | zero => exact dotProduct_zero _
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]

/-- Anchored coordinates: `Z` is `Y - y₀` in the coordinates `e`. -/
structure Coords {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y) (y₀ : Fin s → ℤ)
    (z : (Fin s → ℤ) → (Fin d → ℤ)) : Prop where
  eq : ∀ y ∈ Y, (e (z y)).1 = y - y₀

theorem exists_coords {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y)
    {y₀ : Fin s → ℤ} (h0 : y₀ ∈ Y) : ∃ z, Coords e y₀ z := by
  have : ∀ y, ∃ z, y ∈ Y → (e z).1 = y - y₀ := by
    intro y
    by_cases hy : y ∈ Y
    · exact ⟨e.symm ⟨y - y₀, Submodule.subset_span ⟨y, hy, y₀, h0, rfl⟩⟩, fun _ => by
        rw [LinearEquiv.apply_symm_apply]⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose z hz using this
  exact ⟨z, ⟨hz⟩⟩

theorem coords_span {Y : Finset (Fin s → ℤ)} {e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y} {y₀ : Fin s → ℤ}
    {z : (Fin s → ℤ) → (Fin d → ℤ)} (hz : Coords e y₀ z) :
    Submodule.span ℤ ((Y.image z : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) = ⊤ := by
  rw [eq_top_iff, ← diffCoords_span e, Submodule.span_le]
  rintro w ⟨y, hy, y', hy', h⟩
  have : w = z y - z y' := by
    apply e.injective
    apply Subtype.ext
    rw [h, map_sub]
    change _ = (e (z y)).1 - (e (z y')).1
    rw [hz.eq y hy, hz.eq y' hy']; abel
  rw [this]
  exact Submodule.sub_mem _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy')))

theorem sub_mulVec {L : Submodule ℤ (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] L) (f : Fin d → Fin s)
    (v : Fin d → ℤ) (i : Fin d) : (sub (vecs e) f).mulVec v i = (e v).1 (f i) := by
  rw [frame_coord]
  simp only [Matrix.mulVec, dotProduct, sub, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm (vecs e k (f i)) (v k)

/-- The sums half of the box inequality. -/
theorem sums_le {Y : Finset (Fin s → ℤ)} (hY : IsCube Y) (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y)
    {y₀ : Fin s → ℤ} (h0 : y₀ ∈ Y) {z : (Fin s → ℤ) → (Fin d → ℤ)} (hz : Coords e y₀ z) (m : ℕ) :
    (sums m (Y.image z)).card * topMinor (vecs e) ≤ (m + d) ^ d := by
  have hpos := topMinor_pos _ (vecs_liQ e)
  obtain ⟨f, hf⟩ := topMinor_attained _ hpos
  set M := sub (vecs e) f
  have hM : M.det ≠ 0 := by intro h; rw [h] at hf; simp at hf; omega
  obtain ⟨E, hE, -, hS⟩ := extend_fin (d := 0) _ (span_rat_of_int _ (coords_span hz))
    (fun k => k.elim0) linearIndependent_empty_type d (by simp)
  choose w hw hw' using hS
  have hwY : ∀ k, ∃ y ∈ Y, z y = w k := fun k => Finset.mem_image.mp (Finset.mem_coe.mp (hw k))
  let W : Fin d → Fin d → ℤ := fun k => M.mulVec (w k)
  let z₀ : Fin d → ℤ := fun i => m * y₀ (f i)
  let Λ := (Submodule.span ℤ (Set.range fun k i => M i k)).toAddSubgroup
  have hmem : ∀ v, M.mulVec v ∈ Λ := by
    intro v
    have : M.mulVec v = ∑ k, v k • fun i => M i k := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hinj : Function.Injective fun t => M.mulVec t + z₀ := by
    intro t t' h
    have h1 : M.mulVec t = M.mulVec t' := add_right_cancel h
    have h2 : M.mulVec (t - t') = 0 := by rw [Matrix.mulVec_sub, h1, sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hM h2)
  have hidx : Λ.index = topMinor (vecs e) := by rw [← hf]; exact index_cols M hM
  have key := sums_count (m := m) Λ ⟨by rw [hidx]; omega⟩ W (by
      intro k i
      obtain ⟨y, hy, e1⟩ := hwY k
      have : W k i = y (f i) - y₀ (f i) := by
        change M.mulVec (w k) i = _
        rw [sub_mulVec, ← e1, hz.eq y hy]; rfl
      rw [this]
      rcases hY y hy (f i) with h1 | h1 <;> rcases hY y₀ h0 (f i) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num)
    (fun k => hmem _) (by
      have hMQ : (M.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
        have := (Int.castRingHom ℚ).map_det M
        have h2 : (M.map (Int.cast : ℤ → ℚ)).det = ((M.det : ℤ) : ℚ) := by simpa using this.symm
        rw [h2]; exact_mod_cast hM
      have h1 : LinearIndependent ℚ fun k i => (W k i : ℚ) := by
        have h2 := hE.comp (Fin.natAdd 0) (Fin.natAdd_injective _ _)
        have h3 := h2.map' (M.map (Int.cast : ℤ → ℚ)).mulVecLin (LinearMap.ker_eq_bot'.mpr
          fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hMQ hv)
        convert h3 using 1
        funext k i
        have h4 := hw' k
        simp only [Function.comp, ← h4, Matrix.mulVecLin_apply]
        simp [W, Matrix.mulVec, dotProduct]
      exact h1.span_eq_top_of_card_eq_finrank' (by simp))
    ((sums m (Y.image z)).image fun t => M.mulVec t + z₀) z₀ (by
      intro x hx i
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨g, hg, rfl⟩ := mem_sums.mp ht
      have hg' : ∀ j, ∃ y ∈ Y, z y = g j := fun j => Finset.mem_image.mp (hg j)
      choose y hy hyz using hg'
      have : (M.mulVec (∑ j, g j) + z₀) i = ∑ j, y j (f i) := by
        rw [Pi.add_apply, sub_mulVec, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        have : ∀ j, (e (g j)).1 (f i) = y j (f i) - y₀ (f i) := by
          intro j; rw [← hyz j, hz.eq _ (hy j)]; rfl
        simp only [this, Finset.sum_sub_distrib, z₀]
        simp
      rw [this]
      constructor
      · exact Finset.sum_nonneg fun j _ => by rcases hY _ (hy j) (f i) with h | h <;> rw [h] <;> norm_num
      · calc _ ≤ ∑ _j : Fin m, (1:ℤ) := Finset.sum_le_sum fun j _ => by
              rcases hY _ (hy j) (f i) with h | h <;> rw [h]; norm_num
          _ = m := by simp)
    (by
      intro x hx
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
      rw [add_sub_cancel_right]; exact hmem t)
  rw [Finset.card_image_of_injective _ hinj, hidx] at key
  exact key

theorem dim_le_diffSpan {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y) :
    d ≤ finrank ℚ (diffSpan (toRat Y)) := by
  have hmem : ∀ k, (fun i => (vecs e k i : ℚ)) ∈ diffSpan (toRat Y) := by
    intro k
    have : ∀ v ∈ diffLattice Y, (fun i => (v i : ℚ)) ∈ diffSpan (toRat Y) := by
      intro v hv
      unfold diffLattice at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        refine Submodule.subset_span ⟨fun i => (a i : ℚ), ?_, fun i => (b i : ℚ), ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha))
        · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hb))
        · funext i; simp
      | zero => convert Submodule.zero_mem _ using 1
      | add x y _ _ hx hy => convert Submodule.add_mem _ hx hy using 1; funext k; simp
      | smul c x _ hx => convert Submodule.smul_mem _ (c:ℚ) hx using 1; funext k; simp
    exact this _ (e (Pi.single k 1)).2
  have h1 : LinearIndependent ℚ fun k => (⟨_, hmem k⟩ : diffSpan (toRat Y)) :=
    LinearIndependent.of_comp (diffSpan (toRat Y)).subtype (vecs_liQ e)
  simpa using h1.fintype_card_le_finrank

theorem diffSpan_le_dim {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y) :
    finrank ℚ (diffSpan (toRat Y)) ≤ d := by
  have h1 : diffSpan (toRat Y) ≤ Submodule.span ℚ (Set.range fun k i => (vecs e k i : ℚ)) := by
    unfold diffSpan
    rw [Submodule.span_le]
    rintro _ ⟨a', ha', b', hb', rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha')
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have hm : a - b ∈ diffLattice Y := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
      ⟨fun k => ((e.symm ⟨a - b, hm⟩) k : ℚ), ?_⟩
    funext i
    have := frame_coord e (e.symm ⟨a - b, hm⟩) i
    rw [LinearEquiv.apply_symm_apply] at this
    have h6 : a i - b i = _ := this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change _ = (a i : ℚ) - b i
    exact_mod_cast h6.symm
  refine (Submodule.finrank_mono h1).trans ?_
  have := finrank_range_le_card (R := ℚ) (fun k i => (vecs e k i : ℚ))
  rw [Fintype.card_fin] at this
  exact this

theorem det_ne_of_liR (M : Matrix (Fin d) (Fin d) ℤ)
    (h : LinearIndependent ℝ fun i k => (M i k : ℝ)) : M.det ≠ 0 := by
  have h1 : IsUnit (M.map (Int.cast : ℤ → ℝ)) :=
    Matrix.linearIndependent_row_iff_isUnit.mp h
  rw [Matrix.isUnit_iff_isUnit_det] at h1
  intro h0
  have : (M.map (Int.cast : ℤ → ℝ)).det = ((M.det : ℤ) : ℝ) := by
    have := (Int.castRingHom ℝ).map_det M
    simpa using this.symm
  rw [this, h0] at h1
  simp at h1

theorem rows_spanR (A : Fin d → Fin s → ℤ)
    (hA : LinearIndependent ℚ fun k i => (A k i : ℚ)) :
    Submodule.span ℝ (Set.range fun i k => (A k i : ℝ)) = ⊤ := by
  obtain ⟨f, hf⟩ := topMinor_attained A (topMinor_pos A hA)
  have hdet : (sub A f).det ≠ 0 := by
    intro h; rw [h] at hf; have := topMinor_pos A hA; simp at hf; omega
  have h1 : IsUnit ((sub A f).map (Int.cast : ℤ → ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have := (Int.castRingHom ℝ).map_det (sub A f)
    have h2 : ((sub A f).map (Int.cast : ℤ → ℝ)).det = (((sub A f).det : ℤ) : ℝ) := by
      simpa using this.symm
    rw [h2]; exact_mod_cast hdet
  have h3 : LinearIndependent ℝ fun (j : Fin d) k => (A k (f j) : ℝ) :=
    Matrix.linearIndependent_row_iff_isUnit.mpr h1
  rw [eq_top_iff, ← h3.span_eq_top_of_card_eq_finrank' (by simp)]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨f j, rfl⟩

/-- The exact restriction count: at most `binom(s,d) B^d a`. -/
theorem restr_exact (A : Fin d → Fin s → ℤ) (hA : LinearIndependent ℚ fun k i => (A k i : ℚ))
    {B : ℕ} (hB : 2 ≤ B) :
    ((Fintype.piFinset fun _ : Fin s => Finset.range B).image
        fun h => ∑ i, (h i : ℤ) • (fun k => A k i)).card ≤ s.choose d * (B^d * topMinor A) := by
  set v : Fin s → Fin d → ℝ := fun i k => (A k i : ℝ)
  set c : ℝ := (B:ℝ) - 1
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hc : 0 < c := by simp only [c]; linarith
  obtain ⟨U, hU⟩ := covering v (rows_spanR A hA) hc
  set R := (Fintype.piFinset fun _ : Fin s => Finset.range B).image
        fun h => ∑ i, (h i : ℤ) • (fun k => A k i)
  have hcast : ∀ h : Fin s → ℕ, (fun k => (((∑ i, (h i : ℤ) • (fun k => A k i)) k : ℤ) : ℝ)) =
      ∑ i, (h i : ℝ) • v i := by
    intro h; funext k; simp [v, Finset.sum_apply]
  let inTile : Finset (Fin s) → (Fin d → ℤ) → Prop := fun I x => ∃ μ, Box c μ ∧
    (fun k => (x k : ℝ)) = (∑ i ∈ U I, c • v i) + ∑ i ∈ I, μ i • v i
  let P := (Finset.powersetCard d (univ : Finset (Fin s))).filter (IsBase v)
  have hbase : ∀ I, IsBase v I → I.card = d := by
    intro I hI
    have := finrank_span_eq_card (R := ℝ) (b := fun i : I => v i) hI.1
    have e1 : Set.range (fun i : I => v i) = v '' (I : Set (Fin s)) := by ext x; simp
    rw [e1, hI.2, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at this
    exact this.symm
  have hcover : R ⊆ P.biUnion fun I => R.filter (inTile I) := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨I, hI, μ, hμ, e⟩ := hU (fun i => (h i : ℝ)) (fun i => by
      have h1 : h i < B := Finset.mem_range.mp (Fintype.mem_piFinset.mp hh i)
      have h2 : ((h i : ℕ) : ℝ) + 1 ≤ B := by exact_mod_cast h1
      exact ⟨by positivity, by simp only [c]; linarith⟩)
    refine Finset.mem_biUnion.mpr ⟨I, ?_, Finset.mem_filter.mpr ⟨hx, μ, hμ, (hcast h).trans e⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hbase I hI⟩, hI⟩
  have htile : ∀ I ∈ P, (R.filter (inTile I)).card ≤ B^d * topMinor A := by
    intro I hI
    have hI2 := (Finset.mem_filter.mp hI).2
    have hcard : Fintype.card I = d := by rw [Fintype.card_coe]; exact hbase I hI2
    let q := Fintype.equivFinOfCardEq hcard
    let f : Fin d → Fin s := fun i => (q.symm i).1
    have e2 : Set.range (fun i : I => fun k => A k i) = Set.range fun i => (sub A f) i := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨q i, by funext k; simp [sub, f]⟩
      · rintro ⟨i, rfl⟩; exact ⟨q.symm i, rfl⟩
    have hli : LinearIndependent ℝ fun i : I => v i := hI2.1
    have hdet : (sub A f).det ≠ 0 :=
      det_ne_of_liR _ (hli.comp q.symm q.symm.injective)
    let μ : (Fin d → ℤ) → I → ℝ := fun x k =>
      if hx : inTile I x then Classical.choose hx k else 0
    have := floor_count (fun k : I => fun j => A j k) hli
      (by rw [e2]; exact finiteIndex_rows _ hdet) (R.filter (inTile I)) (∑ i ∈ U I, c • v i) B μ
      (fun x hx => by
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [μ, dite_eq_left hx']
        refine (Classical.choose_spec hx').2.trans (congrArg _ ?_)
        exact (Finset.sum_coe_sort I (fun i => Classical.choose hx' i • v i)).symm)
      (fun x hx k => by
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [μ, dite_eq_left hx']
        have h1 := (Classical.choose_spec hx').1 k
        exact ⟨h1.1, lt_of_le_of_lt h1.2 (by simp only [c]; linarith)⟩)
    rw [hcard, e2, index_rows _ hdet] at this
    exact this.trans (Nat.mul_le_mul_left _ (le_topMinor _ f))
  calc R.card ≤ _ := Finset.card_le_card hcover
    _ ≤ ∑ I ∈ P, (R.filter (inTile I)).card := Finset.card_biUnion_le
    _ ≤ ∑ _I ∈ P, B^d * topMinor A := Finset.sum_le_sum htile
    _ = P.card * (B^d * topMinor A) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := by
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Lemma 7.4. -/
theorem box (Y : Finset (Fin s → ℚ)) (hY : ∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1)
    (B : ℕ) (hB : 2 ≤ B) (m : ℕ) (hm : 1 ≤ m) :
    B ^ excess B Y * (sumset m Y).card ≤
      s.choose (finrank ℚ (diffSpan Y)) * (m + finrank ℚ (diffSpan Y)) ^ finrank ℚ (diffSpan Y) := by
  rcases Y.eq_empty_or_nonempty with h0 | ⟨y₁, hy₁⟩
  · have : sumset m Y = ∅ := by
      unfold sumset
      rw [Finset.image_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have := Fintype.mem_piFinset.mp hf ⟨0, by omega⟩
      rw [h0] at this
      simp at this
    rw [this, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  -- integer points
  let Y' : Finset (Fin s → ℤ) := Y.image fun y i => ⌊y i⌋
  have hfl : ∀ y ∈ Y, (fun i => ((⌊y i⌋ : ℤ) : ℚ)) = y := by
    intro y hy; funext i; rcases hY y hy i with h | h <;> rw [h] <;> simp
  have hYY : toRat Y' = Y := by
    ext y
    unfold toRat
    simp only [Y', Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hfl x hx]; exact hx
    · intro hy; exact ⟨y, hy, hfl y hy⟩
  have hcube : IsCube Y' := by
    intro y hy i
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rcases hY x hx i with h | h
    · left; simp [h]
    · right; simp [h]
  let y₀ : Fin s → ℤ := fun i => ⌊y₁ i⌋
  have hy₀ : y₀ ∈ Y' := Finset.mem_image_of_mem _ hy₁
  obtain ⟨d, ⟨e⟩⟩ := exists_frame (diffLattice Y')
  obtain ⟨z, hz⟩ := exists_coords e hy₀
  have hd : finrank ℚ (diffSpan Y) = d := by
    rw [← hYY]; exact le_antisymm (diffSpan_le_dim e) (dim_le_diffSpan e)
  have hds : d ≤ s := card_le_of_li _ (vecs_liQ e)
  have hsum := sums_le hcube e hy₀ hz m
  have hS : (sumset m Y).card ≤ (sums m (Y'.image z)).card := by
    have : sumset m Y ⊆ (sums m (Y'.image z)).image
        fun t => fun i => (((e t).1 i + m * y₀ i : ℤ) : ℚ) := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      have hf' : ∀ j, f j ∈ Y := fun j => Fintype.mem_piFinset.mp hf j
      let g : Fin m → Fin s → ℤ := fun j i => ⌊f j i⌋
      have hg : ∀ j, g j ∈ Y' := fun j => Finset.mem_image_of_mem _ (hf' j)
      refine Finset.mem_image.mpr ⟨∑ j, z (g j),
        mem_sums.mpr ⟨fun j => z (g j), fun j => Finset.mem_image_of_mem _ (hg j), rfl⟩, ?_⟩
      funext i
      have h1 : (e (∑ j, z (g j))).1 i + m * y₀ i = ∑ j, g j i := by
        rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        have : ∀ j, (e (z (g j))).1 i = g j i - y₀ i := by
          intro j; rw [hz.eq _ (hg j)]; rfl
        simp only [this, Finset.sum_sub_distrib]
        simp
      rw [h1, Finset.sum_apply]
      push_cast
      exact Finset.sum_congr rfl fun j _ => congrFun (hfl _ (hf' j)) i
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have hN : B ^ (s - finrank ℚ (shortSpan B Y)) ≤ s.choose d * (B^d * topMinor (vecs e)) := by
    have h1 := restrictions_ge (by omega : 1 ≤ B) Y
    have h2 := restrictions_le_image e B
    rw [hYY] at h2
    exact h1.trans (h2.trans (restr_exact (vecs e) (vecs_liQ e) hB))
  have hpos := topMinor_pos _ (vecs_liQ e)
  rw [hd]
  have hexc : excess B Y = s - d - finrank ℚ (shortSpan B Y) := by unfold excess; rw [hd]
  rcases Nat.eq_zero_or_pos (excess B Y) with h0 | hpos'
  · rw [h0, pow_zero, one_mul]
    have h3 := Nat.choose_pos hds
    calc (sumset m Y).card ≤ (sums m (Y'.image z)).card * 1 := by rw [mul_one]; exact hS
      _ ≤ (sums m (Y'.image z)).card * topMinor (vecs e) := Nat.mul_le_mul_left _ hpos
      _ ≤ 1 * (m+d)^d := by rw [one_mul]; exact hsum
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  · have h4 : s - finrank ℚ (shortSpan B Y) = d + excess B Y := by omega
    rw [h4, pow_add] at hN
    have h5 : B ^ excess B Y ≤ s.choose d * topMinor (vecs e) := by
      refine Nat.le_of_mul_le_mul_left (?_ : B^d * _ ≤ B^d * _) (pow_pos (by omega) d)
      calc _ ≤ _ := hN
        _ = _ := by ring
    calc _ ≤ (s.choose d * topMinor (vecs e)) * (sums m (Y'.image z)).card := Nat.mul_le_mul h5 hS
      _ = s.choose d * ((sums m (Y'.image z)).card * topMinor (vecs e)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsum

end FiniteMath.SymmBox
