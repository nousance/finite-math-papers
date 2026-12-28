module

public import Review.CubeSectionRateProof.Families
public import Review.CubeSectionRateProof.KeyCount

@[expose] public section
/-! # Counting for fixed parameters -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

/-- Among ten steps one raises the dimension by at most a tenth. -/
lemma pigeon (f : ℕ → ℕ) (r : ℕ) (h1 : ∀ i, f i ≤ f (i+1)) (h2 : f 10 ≤ r + 1) :
    ∃ i < 10, f (i+1) ≤ f i + (r+1)/10 := by
  by_contra h
  push Not at h
  have a0 := h 0 (by norm_num)
  have a1 := h 1 (by norm_num)
  have a2 := h 2 (by norm_num)
  have a3 := h 3 (by norm_num)
  have a4 := h 4 (by norm_num)
  have a5 := h 5 (by norm_num)
  have a6 := h 6 (by norm_num)
  have a7 := h 7 (by norm_num)
  have a8 := h 8 (by norm_num)
  have a9 := h 9 (by norm_num)
  norm_num at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  omega

/-- The matrix that lists `S`. -/
def matOf {g : ℕ} (d : ℕ) (S : Finset (Fin g → ℤ)) : Fin d → Fin g → ℤ :=
  if h : #S = d then fun j => (S.equivFin.symm (Fin.cast h.symm j) : Fin g → ℤ) else 0

/-- The set of values of a family. -/
def rng {κ G : Type*} [Fintype κ] (w : κ → G) : Finset G := univ.image w

lemma mem_rng {κ G : Type*} [Fintype κ] (w : κ → G) (e : κ) : w e ∈ rng w :=
  mem_image_of_mem _ (mem_univ e)

lemma Lists.elim {G : Type} [AddCommGroup G] {g : ℕ} {S : Finset (Fin g → ℤ)} {W : Finset G}
    (h : Lists S W) : ∃ γ : Fin g → G, (∀ w ∈ W, ∃ c ∈ S, lin γ c = w) ∧ #W ≤ #S := by
  obtain ⟨γ, rfl⟩ := h
  exact ⟨γ, fun w hw => mem_image.mp hw, card_image_le⟩

/-- Counts whose normal form has the given parameters. -/
def Vals (s h r n d q Q Δ : ℕ) (P : ℝ) : Set ℕ :=
  {a | ∃ D : Core s h r n, D.count = a ∧ D.F.Nonempty ∧ #(rng D.w) = d ∧
    2^d ≤ P * setHits (rng D.w) ∧ D.dimU q ≤ D.dimU Q + Δ}

theorem local_card {s h r n d g E q Q Δ : ℕ} {P Bd : ℝ} (hq : q ≤ Q) (hE : 1 ≤ E) (hn : 1 ≤ n)
    (hfam : Family g d E P Bd) :
    (Vals s h r n d q Q Δ P).Finite ∧ ∃ a : ℕ, (a : ℝ) ≤ Bd ∧
      (Vals s h r n d q Q Δ P).ncard ≤
        keyBound h r Δ d g (n*E) a ((r+1)*q) n * (2^(h+n) / 2^Q + 1) := by
  obtain ⟨ℱ, hℱ1, hℱ2, hℱ3⟩ := hfam
  let 𝒜 : Finset (Fin d → Fin g → ℤ) := ℱ.image (matOf d)
  let V' : Set ℕ := {v | ∃ (D : Core s h r n) (κ : Key h r Δ d g (n*E)), D.F.Nonempty ∧ v = D.aQ Q ∧
      Small 𝒜 ((r+1)*q) n κ ∧ Nonempty (Desc D Q κ)}
  obtain ⟨hV'f, hV'c⟩ := values_card 𝒜 ((r+1)*q) n Q V' (fun v hv => hv)
  have hsub : Vals s h r n d q Q Δ P ⊆
      ((hV'f.toFinset ×ˢ range (2^(h+n) / 2^Q + 1)).image fun p => p.1 + p.2 : Finset ℕ) := by
    rintro a ⟨D, rfl, hne, hd, hP, hΔ⟩
    obtain ⟨S, hS, hSL⟩ := hℱ3 (Fin s → ℚ) (rng D.w) hd hP
    obtain ⟨γ, hγ, hγc⟩ := hSL.elim
    have hSc : #S = d := by
      refine le_antisymm (hℱ2 S hS).1 ?_
      rw [← hd]; exact hγc
    let eS : Fin d ≃ S := (finCongr hSc.symm).trans S.equivFin.symm
    have hmat : ∀ j, matOf d S j = eS j := by
      intro j; unfold matOf; rw [dite_eq_left hSc]; rfl
    have hω : ∀ e, ∃ j, D.w e = lin γ (matOf d S j) := by
      intro e
      obtain ⟨c, hc, hce⟩ := hγ _ (mem_rng D.w e)
      refine ⟨eS.symm ⟨c, hc⟩, ?_⟩
      rw [hmat, Equiv.apply_symm_apply, hce]
    choose ω hω using hω
    have hent : ∀ j l, |matOf d S j l| ≤ E := by
      intro j l; rw [hmat]; exact (hℱ2 S hS).2 _ (eS j).2 l
    obtain ⟨κ, hκ, hκD⟩ := exists_desc (B := n*E) D hq hΔ (matOf d S) 𝒜 (mem_image_of_mem _ hS) ω γ
      (fun e => by
        rw [hω e]; unfold lin
        exact sum_congr rfl fun l _ => (Int.cast_smul_eq_zsmul ℚ _ _).symm)
      (fun y l => by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (E:ℤ) fun e _ => hent _ _).trans ?_)
        rw [nsmul_eq_mul]; push_cast
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (card_le_univ y).trans (by simp))
      (Nat.mul_pos hn hE)
    obtain ⟨h1, h2⟩ := D.aQ_near Q
    refine mem_coe.mpr (mem_image.mpr ⟨(D.aQ Q, D.count - D.aQ Q), mem_product.mpr ⟨?_, ?_⟩, ?_⟩)
    · exact hV'f.mem_toFinset.mpr ⟨D, κ, hne, rfl, hκ, hκD⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr h2))
    · dsimp only; omega
  refine ⟨(Finset.finite_toSet _).subset hsub, #𝒜, ?_, ?_⟩
  · refine le_trans ?_ hℱ1
    exact_mod_cast card_image_le
  · refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine card_image_le.trans ?_
    rw [card_product, card_range]
    refine Nat.mul_le_mul_right _ ?_
    rwa [← Set.ncard_eq_toFinset_card V' hV'f]

end CubeRate
