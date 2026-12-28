module

public import Review.SymmNamingProof.Peeling
public import Review.SymmNamingProof.Fibre
public import Review.SymmNamingProof.Sums
public import Review.SymmNamingProof.Restrict

@[expose] public section

/-! # The weak box inequality (for the proof of Theorem 10.1)

`B^(s - dim C_B) |m Z| ≤ 4^s B^d (m+d)^d`, where `Z ⊆ ℤ^d` is `Y - y₀` in the coordinates of its
difference lattice. Lemma 7.4 has `binom(s,d)` in place of `4^s`. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset Module
open scoped Classical Pointwise

variable {s d : ℕ}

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

/-- The restrictions of the cube words to `D_Y` number at most `4^s B^d a`. -/
theorem restrictions_le {Y : Finset (Fin s → ℤ)} (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y)
    {B : ℕ} (hB : 1 ≤ B) : restrictions B (toRat Y) ≤ 4^s * B^d * topMinor (vecs e) := by
  let v : Fin s → Fin d → ℤ := fun i k => vecs e k i
  have h1 := restr_count v (rows_span (vecs e) (vecs_liQ e)) B hB (topMinor (vecs e)) (by
    intro I hI hIs
    have hcard : Fintype.card I = d := by
      have := finrank_span_eq_card (R := ℚ) (b := fun i : I => fun j => (v i j : ℚ)) hI
      have e1 : Set.range (fun i : I => fun j => (v i j : ℚ)) =
          (fun i j => (v i j : ℚ)) '' (I : Set (Fin s)) := by
        ext x; simp
      rw [e1, hIs, finrank_top, Module.finrank_fin_fun] at this
      exact this.symm
    let q := Fintype.equivFinOfCardEq hcard
    let f : Fin d → Fin s := fun i => (q.symm i).1
    have e2 : Set.range (fun i : I => v i) = Set.range fun i => (sub (vecs e) f) i := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨q i, by funext k; simp [sub, f, v]⟩
      · rintro ⟨i, rfl⟩; exact ⟨q.symm i, rfl⟩
    have hdet : (sub (vecs e) f).det ≠ 0 := by
      apply det_ne_of_li
      exact LinearIndependent.comp (R := ℚ) hI q.symm q.symm.injective
    rw [e2]
    exact ⟨finiteIndex_rows _ hdet, by rw [index_rows _ hdet]; exact le_topMinor _ f⟩)
  refine le_trans ?_ h1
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
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at this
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

/-- The weak box inequality. -/
theorem weak_box {Y : Finset (Fin s → ℤ)} (hY : IsCube Y) (e : (Fin d → ℤ) ≃ₗ[ℤ] diffLattice Y)
    {y₀ : Fin s → ℤ} (h0 : y₀ ∈ Y) {z : (Fin s → ℤ) → (Fin d → ℤ)} (hz : Coords e y₀ z) (m : ℕ)
    {B : ℕ} (hB : 1 ≤ B) :
    B ^ (s - finrank ℚ (shortSpan B (toRat Y))) * (sums m (Y.image z)).card ≤
      4 ^ s * B ^ d * (m + d) ^ d := by
  calc _ ≤ (4^s * B^d * topMinor (vecs e)) * (sums m (Y.image z)).card :=
        Nat.mul_le_mul_right _ ((restrictions_ge hB _).trans (restrictions_le e hB))
    _ = 4^s * B^d * ((sums m (Y.image z)).card * topMinor (vecs e)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sums_le hY e h0 hz m)

end FiniteMath.SymmNaming
