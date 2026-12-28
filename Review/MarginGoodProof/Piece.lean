module

public import Review.MarginGoodProof.Datum
public import Review.MarginGoodProof.Suitable

@[expose] public section

/-! # One choice of short relations and coordinates

The layouts are few, so all of them are allowed: a layout costs a factor exp(ε m). -/

noncomputable section
namespace MarginGood
open Finset MarginCost MarginLowRank
open scoped Classical

/-- The tables with given short relations and given coordinates for the long ones. -/
def piece {m k₁ r : ℕ} (n a c k W : ℕ) (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) (i₀ : Fin m) (ι : Fin r ↪ Fin m)
    (w : Fin k₁ → Fin m → ZMod 2) (q : Fin k₁ → ZMod 2) : Finset (Fin m → Fin n → Bool) :=
  {X | Reg a c X ∧ (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) ∧
    ∃ V : Fin m → Fin r → OddQ, (∀ l, (∀ b, V (P b) l = 0) ∧ V i₀ l = 0 ∧ ∀ l', V (ι l') l = if l' = l then 1 else 0) ∧
      (∀ l, ∃ q, ∀ j, ∑ i, (if X i j then V i l else 0) = q) ∧
      ∀ z : Fin r → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W < #{i | i ∉ U ∧ ∑ l, par (V i l) * z l = u} + k}

/-- A table of the piece has a suitable layout. -/
lemma piece_layout {m M n a c k k₁ r W W' h f : ℕ} {U : Finset (Fin m)} {P : Fin k₁ ↪ Fin m} {i₀ : Fin m} {ι : Fin r ↪ Fin m}
    {w : Fin k₁ → Fin m → ZMod 2} {q : Fin k₁ → ZMod 2} (σ : Fin M ≃ {i // i ∉ U}) (hi₀ : i₀ ∉ U)
    (hι : ∀ l, ι l ∉ U ∧ ι l ≠ i₀) (hf : f + k + r + 1 ≤ W + 1) (hW : 4 * W' * M ≤ h * f) (h1 : 1 ≤ h) (hM : r + 1 + 2 * h ≤ M)
    (hfM : f + r + 1 ≤ M)
    (few : (2 : ℝ) ^ (r + 1) * Real.exp (-((h * f / M : ℝ) / 4)) < 1)
    {X : Fin m → Fin n → Bool} (hX : X ∈ piece n a c k W U P i₀ ι w q) :
    ∃ I₁ I₂ I₃ : Finset (Fin M), Disjoint I₁ I₂ ∧ Disjoint I₁ I₃ ∧ Disjoint I₂ I₃ ∧ #I₂ = h ∧ #I₃ = h ∧
      #I₁ + #I₂ + #I₃ + (r + 1) = M ∧ I₁ = (univ.image (fun l => σ.symm ⟨ι l, (hι l).1⟩) ∪ {σ.symm ⟨i₀, hi₀⟩} ∪ I₂ ∪ I₃)ᶜ ∧
      X ∈ datum (r := r) (I₁ ∪ I₂ ∪ I₃)ᶜ I₂ (fun i l => if (σ i : Fin m) = ι l then 1 else 0) n a c P σ w q W' := by
  obtain ⟨-, reg, sh, V, v0, vc, both⟩ := mem_filter.1 hX
  obtain ⟨R, hR⟩ : ∃ R, R = univ.image (fun l => σ.symm ⟨ι l, (hι l).1⟩) ∪ {σ.symm ⟨i₀, hi₀⟩} := ⟨_, rfl⟩
  rw [← hR]
  have cR : #R = r + 1 := by
    rw [hR, card_union_of_disjoint, card_singleton, card_image_of_injective, card_univ, Fintype.card_fin]
    · intro l l' e
      exact ι.injective (congrArg Subtype.val (σ.symm.injective e))
    · rw [disjoint_singleton_right, mem_image]
      rintro ⟨l, -, e⟩
      exact (hι l).2 (congrArg Subtype.val (σ.symm.injective e))
  let F : (Fin r → ZMod 2) × ZMod 2 → Finset (Fin M) := fun zu =>
    if zu.1 = 0 then univ else univ.filter fun i => ∑ l, par (V (σ i) l) * zu.1 l = zu.2
  obtain ⟨I₂, d2, c2, s2⟩ := exists_block (h := h) (f := f) (w := W') R (by omega) (by omega) F (by
      rintro ⟨z, u⟩
      have e1 := le_card_sdiff R (F (z, u))
      by_cases hz : z = 0
      · have : F (z, u) = univ := by simp [F, hz]
        rw [this, card_univ, Fintype.card_fin] at e1
        rw [this]; omega
      · have b := both z hz u
        have : #{i | i ∉ U ∧ ∑ l, par (V i l) * z l = u} ≤ #(F (z, u)) := by
          simp only [F, hz, ite_false]
          apply card_le_card_of_surjOn (fun i => (σ i : Fin m))
          intro i hi
          obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hi)
          exact ⟨σ.symm ⟨i, h1⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, by simpa using h2⟩), by simp⟩
        omega) hW (by
      have : Fintype.card ((Fin r → ZMod 2) × ZMod 2) = 2 ^ (r + 1) := by simp [pow_succ, ZMod.card]
      rw [this]; exact_mod_cast few)
  have c4 : #(R ∪ I₂) = r + 1 + h := by rw [card_union_of_disjoint d2, cR, c2]
  obtain ⟨I₃, h3, c3⟩ := exists_subset_card_eq (s := (R ∪ I₂)ᶜ) (n := h) (by
    rw [card_compl, Fintype.card_fin, c4]; omega)
  have d3 : Disjoint (R ∪ I₂) I₃ := by
    rw [disjoint_right]; intro i hi; exact mem_compl.1 (h3 hi)
  have back : ((R ∪ I₂ ∪ I₃)ᶜ ∪ I₂ ∪ I₃)ᶜ = R := by
    ext i
    have x1 : i ∈ R → i ∉ I₂ := fun h => disjoint_left.1 d2 h
    have x2 : i ∈ R → i ∉ I₃ := fun h => disjoint_left.1 d3 (mem_union_left _ h)
    simp only [mem_compl, mem_union]
    tauto
  refine ⟨(R ∪ I₂ ∪ I₃)ᶜ, I₂, I₃, ?_, ?_, ?_, c2, c3, ?_, rfl, ?_⟩
  · rw [disjoint_left]; intro i hi h; exact mem_compl.1 hi (by simp [h])
  · rw [disjoint_left]; intro i hi h; exact mem_compl.1 hi (by simp [h])
  · exact disjoint_of_subset_left subset_union_right d3
  · rw [card_compl, Fintype.card_fin, card_union_of_disjoint d3, c4, c2, c3]; omega
  · rw [back]
    refine mem_filter.2 ⟨mem_univ _, reg, sh, V, fun b l => (v0 l).1 b, ?_, vc, ?_⟩
    · intro i hi l
      rw [hR, mem_union, mem_singleton] at hi
      rcases hi with hi | rfl
      · obtain ⟨l', -, rfl⟩ := mem_image.1 hi
        simp only [Equiv.apply_symm_apply]
        rw [(v0 l).2.2 l']
        by_cases e : l' = l
        · simp [e]
        · simp [e, ι.injective.eq_iff]
      · simp only [Equiv.apply_symm_apply]
        rw [(v0 l).2.1, ite_eq_right (hι l).2.symm]; simp
    · intro z hz u
      refine (s2 (z, u)).trans (card_le_card fun i hi => ?_)
      obtain ⟨h1, h2⟩ := mem_inter.1 hi
      simp only [F, hz, ite_false] at h2
      exact mem_filter.2 ⟨h1, (mem_filter.1 h2).2⟩

end MarginGood
