module

public import Review.SymmNamingProof.Floor
public import Review.SymmNamingProof.Vertex

@[expose] public section

/-! # A weak restriction count (for the Lean proof of Theorem 10.1)

The points `∑ h_i v_i`, `h ∈ {0,…,B-1}^s`, of a spanning family of integer vectors in `ℤ^d`
number at most `4^s B^d a`, when every spanning independent subfamily generates a subgroup of
index at most `a`. Fewest free coordinates put each point in a tile `c_U + ∑_{i∈I} [0,B) v_i`
with `I` an independent spanning set and `U` disjoint from `I`; `floor_count` counts a tile.
The paper's Lemma 7.4 has `binom(s,d) B^d a` (zonotope volume) instead of `4^s B^d a`. -/

noncomputable section
namespace FiniteMath.SymmNaming
open Finset
open scoped Classical

theorem restr_count {s d : ℕ} (v : Fin s → (Fin d → ℤ))
    (hspan : Submodule.span ℚ (Set.range fun i j => (v i j : ℚ)) = ⊤) (B : ℕ) (hB : 1 ≤ B)
    (a : ℕ)
    (hidx : ∀ I : Finset (Fin s), LinearIndepOn ℚ (fun i j => (v i j : ℚ)) (I : Set (Fin s)) →
      Submodule.span ℚ ((fun i j => (v i j : ℚ)) '' (I : Set (Fin s))) = ⊤ →
      (Submodule.span ℤ (Set.range fun i : I => v i)).toAddSubgroup.FiniteIndex ∧
      (Submodule.span ℤ (Set.range fun i : I => v i)).toAddSubgroup.index ≤ a) :
    ((Fintype.piFinset fun _ : Fin s => Finset.range B).image
      fun h => ∑ i, (h i : ℤ) • v i).card ≤ 4 ^ s * B ^ d * a := by
  set vq : Fin s → (Fin d → ℚ) := fun i j => (v i j : ℚ)
  set R := (Fintype.piFinset fun _ : Fin s => Finset.range B).image fun h => ∑ i, (h i : ℤ) • v i
  set c : ℚ := (B : ℚ) - 1
  let cast : (Fin d → ℤ) → (Fin d → ℚ) := fun x j => (x j : ℚ)
  let good : Finset (Fin s) × Finset (Fin s) → Prop := fun p =>
    LinearIndepOn ℚ vq (p.1 : Set (Fin s)) ∧ Submodule.span ℚ (vq '' (p.1 : Set (Fin s))) = ⊤
  let P := (univ.powerset ×ˢ univ.powerset).filter good
  let inTile : Finset (Fin s) × Finset (Fin s) → (Fin d → ℤ) → Prop := fun p x =>
    ∃ μ : p.1 → ℚ, (∀ k, 0 ≤ μ k ∧ μ k < B) ∧
      cast x = (∑ i ∈ p.2, c • vq i) + ∑ k, μ k • vq k
  let tile : Finset (Fin s) × Finset (Fin s) → Finset (Fin d → ℤ) := fun p => R.filter (inTile p)
  -- every point lies in a tile
  have hcover : R ⊆ P.biUnion tile := by
    intro r hr
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hr
    have hh' : ∀ i, h i < B := fun i => Finset.mem_range.mp (Fintype.mem_piFinset.mp hh i)
    obtain ⟨l, hl, hls, hind⟩ := vertex vq c (fun i => (h i : ℚ)) (fun i => by
      have := hh' i
      refine ⟨by positivity, ?_⟩
      simp only [c]
      have : ((h i : ℕ) : ℚ) + 1 ≤ B := by exact_mod_cast this
      linarith)
    have hF : LinearIndepOn ℚ vq (free c l : Set (Fin s)) := hind
    obtain ⟨b, -, hFb, hbspan, hbind⟩ :=
      exists_linearIndepOn_extension hF (Set.subset_univ _)
    set I := b.toFinite.toFinset
    have hIb : (I : Set (Fin s)) = b := by simp [I]
    let U := univ.filter fun i => i ∉ I ∧ l i = c
    have hgood : good (I, U) := by
      refine ⟨by rw [hIb]; exact hbind, ?_⟩
      rw [hIb, eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hbspan ⟨i, Set.mem_univ _, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨(I, U), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, hgood⟩
      simp
    · refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      refine ⟨fun k => l k, fun k => ⟨(hl k).1, by have := (hl k).2; simp only [c] at this; linarith⟩, ?_⟩
      have hcast : cast (∑ i, (h i : ℤ) • v i) = ∑ i, l i • vq i := by
        rw [hls]; funext j; simp [cast, vq, Finset.sum_apply]
      rw [hcast, ← Finset.sum_add_sum_compl I, Finset.sum_coe_sort I (fun i => l i • vq i), add_comm]
      congr 1
      have hU : U = Iᶜ.filter fun i => l i = c := by ext i; simp [U]
      rw [hU, ← Finset.sum_filter_add_sum_filter_not Iᶜ (fun i => l i = c)]
      have h0 : ∑ i ∈ Iᶜ.filter (fun i => ¬ l i = c), l i • vq i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        obtain ⟨hi1, hc⟩ := Finset.mem_filter.mp hi
        have hiI : i ∉ I := Finset.mem_compl.mp hi1
        have hiF : i ∉ free c l := fun h' => hiI (by
          have : i ∈ b := hFb h'
          rw [← hIb] at this; exact this)
        have hnf : ¬ (0 < l i ∧ l i < c) := fun h' =>
          hiF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        have : l i = 0 := by
          have := hl i
          by_contra h0
          exact hnf ⟨lt_of_le_of_ne this.1 (Ne.symm h0), lt_of_le_of_ne this.2 hc⟩
        rw [this, zero_smul]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  -- each tile is small
  have htile : ∀ p ∈ P, (tile p).card ≤ B ^ d * a := by
    rintro ⟨I, U⟩ hp
    obtain ⟨hind, hsp⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨hfin, hle⟩ := hidx I hind hsp
    have hcard : I.card ≤ d := by
      have := LinearIndependent.fintype_card_le_finrank (R := ℚ) (M := Fin d → ℚ) hind
      simpa using this
    let μ : (Fin d → ℤ) → I → ℚ := fun x =>
      if hx : inTile (I, U) x then Classical.choose hx else fun _ => 0
    have := floor_count (fun k : I => v k) hind hfin (tile (I, U)) (∑ i ∈ U, c • vq i) B μ
      (fun x hx => by
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [μ, dif_pos hx']
        exact (Classical.choose_spec hx').2)
      (fun x hx => by
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [μ, dif_pos hx']
        exact (Classical.choose_spec hx').1)
    calc (tile (I, U)).card ≤ B ^ Fintype.card I * _ := this
      _ ≤ B ^ d * a := by
        apply Nat.mul_le_mul _ hle
        exact Nat.pow_le_pow_right hB (by simpa using hcard)
  have hP : P.card ≤ 4 ^ s := by
    calc P.card ≤ (univ.powerset ×ˢ univ.powerset : Finset (Finset (Fin s) × Finset (Fin s))).card :=
          Finset.card_filter_le _ _
      _ = 4 ^ s := by
          rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
            ← mul_pow]; norm_num
  calc R.card ≤ (P.biUnion tile).card := Finset.card_le_card hcover
    _ ≤ ∑ p ∈ P, (tile p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, B ^ d * a := Finset.sum_le_sum htile
    _ = P.card * (B ^ d * a) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 ^ s * (B ^ d * a) := Nat.mul_le_mul_right _ hP
    _ = 4 ^ s * B ^ d * a := by ring

end FiniteMath.SymmNaming
