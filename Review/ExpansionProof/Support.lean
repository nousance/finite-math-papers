module

public import Review.ExpansionProof.SupportCount
public import Review.ExpansionProof.SupportPivot

@[expose] public section

/-! # Sharp and uniform support bounds for the finite expansion -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset
open scoped Classical

open Module Core

variable {m k h : ℕ} {V : Core.Space m}

theorem le_fair_iff :
    (1/2 : ℝ)^h ≤ fair V ↔ 2^m ≤ (accepted V).card * 2^h := by
  rw [fair, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast

/-- The pivot bound controls the codimension even without grid closure. -/
theorem codim_le_of_le_fair (hf : (1/2 : ℝ)^h ≤ fair V) :
    m - finrank ℝ V ≤ h := by
  have hc := (le_fair_iff.mp hf).trans (Nat.mul_le_mul_right _ (Core.card_le V))
  rw [← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hc
  omega

namespace Pivot

def pivots (P : Chart V k) : Finset (Fin m) := (univ.image P.idx)ᶜ

def support (P : Chart V k) (i : Fin m) : Finset (Fin m) :=
  insert i ((used (P.form i)).image P.idx)

theorem card_pivots (P : Chart V k) : (pivots P).card = m - k := by
  rw [pivots, card_compl, card_image_of_injective _ P.idx.injective, card_fin, Fintype.card_fin]

/-- Any free coordinate absent from all normalized pivot equations is
unconstrained. Its coordinate vector is recovered from the inverse chart. -/
theorem active_subset (P : Chart V k) : active V ⊆ (pivots P).biUnion (support P) := by
  intro t ht
  by_contra hn
  have hfree : t ∈ univ.image P.idx := by
    by_contra h
    exact hn (mem_biUnion.mpr ⟨t, mem_compl.mpr h, mem_insert_self ..⟩)
  obtain ⟨j, _, rfl⟩ := mem_image.mp hfree
  let y := P.read.symm (Pi.single j (1 : ℝ))
  have hy : y.val = Pi.single (P.idx j) 1 := by
    funext i
    change P.form i (Pi.single j 1) = _
    by_cases hi : i ∈ univ.image P.idx
    · obtain ⟨r, _, rfl⟩ := mem_image.mp hi
      rw [P.form_idx]
      simp [Pi.single_apply, P.idx.injective.eq_iff]
    have hne : i ≠ P.idx j := fun he => hi (mem_image.mpr ⟨j, mem_univ _, he.symm⟩)
    rw [Pi.single_eq_of_ne hne]
    by_contra h
    have hj : j ∈ used (P.form i) := mem_filter.mpr ⟨mem_univ _, h⟩
    exact hn (mem_biUnion.mpr ⟨i, mem_compl.mpr hi,
      mem_insert_of_mem (mem_image_of_mem _ hj)⟩)
  exact (mem_active.mp ht) (hy ▸ y.property)

private theorem length_bound {s n : ℕ} (hk : k ≤ m) (hd : m - k ≤ h) (hs : s ≤ k+1)
    (hf : 2^m ≤ n * 2^h) (hc : n ≤ s.choose (s/2) * 2^(k+1-s)) :
    (1/2 : ℝ)^(h+1-(m-k)) ≤ mu s := by
  apply le_mu_iff.mpr
  have he : k+1-s+h+s = h+1-(m-k)+m := by omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2 : ℕ)^m)
  calc
    2^s * 2^m ≤ 2^s * (n * 2^h) := Nat.mul_le_mul_left _ hf
    _ ≤ 2^s * (s.choose (s/2) * 2^(k+1-s) * 2^h) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = s.choose (s/2) * (2^(k+1-s) * 2^h * 2^s) := by ring
    _ = s.choose (s/2) * 2^(h+1-(m-k)) * 2^m := by
      rw [← pow_add, ← pow_add, he, pow_add, ← mul_assoc]

/-- After paying for the other pivots, a single normalized equation must
still have at least this central binomial fraction. -/
theorem le_mu_used (P : Chart V k) (hf : (1/2 : ℝ)^h ≤ fair V) (i : Fin m) :
    (1/2 : ℝ)^(h+1-(m-k)) ≤ mu ((used (P.form i)).card + 1) := by
  have hk : k ≤ m := by simpa using Fintype.card_le_of_embedding P.idx
  have hd := codim_le_of_le_fair hf
  rw [P.dim] at hd
  have hs : (used (P.form i)).card ≤ k := by simpa using card_le_univ (used (P.form i))
  exact length_bound hk hd (Nat.add_le_add_right hs 1) (le_fair_iff.mp hf) (chart_count P i)

theorem card_support_le (P : Chart V k) (hf : (1/2 : ℝ)^h ≤ fair V) (i : Fin m) :
    (support P i).card ≤ ell (h+1-(m-k)) := by
  refine (card_insert_le _ _).trans ?_
  rw [card_image_of_injective _ P.idx.injective]
  exact le_ell (Nat.succ_pos _) (le_mu_used P hf i)

end Pivot

/-- The active support bound in Theorem 2, with threshold `2^(-h)`.
The relation dimension is the codimension of the allowed space `V`. -/
theorem active_card_le (hf : (1/2 : ℝ)^h ≤ fair V) :
    (active V).card ≤ (m - finrank ℝ V) * ell (h+1-(m - finrank ℝ V)) := by
  obtain ⟨P⟩ := exists_chart V
  refine (card_le_card (Pivot.active_subset P)).trans ?_
  have hc := card_biUnion_le_card_mul (Pivot.pivots P) (Pivot.support P)
    (ell (h+1-(m - finrank ℝ V))) (fun i _ => Pivot.card_support_le P hf i)
  rwa [Pivot.card_pivots] at hc

theorem exists_active_bound (h : ℕ) :
    ∃ S : ℕ, ∀ (m : ℕ) (V : Core.Space m), (1/2 : ℝ)^h ≤ fair V → (active V).card ≤ S := by
  refine ⟨h * 4^(h+1), fun _ _ hf => (active_card_le hf).trans ?_⟩
  exact Nat.mul_le_mul (codim_le_of_le_fair hf) ((ell_lt_four_pow _).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

end FiniteMath.Boundary.Expansion
end
