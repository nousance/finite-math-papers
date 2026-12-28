module

public import Review.SymmRectProof.Primes

@[expose] public section

/-! # Finite sets of integer vectors and bits -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRect
open FiniteMath.SymmCount Finset Module
open scoped Classical

theorem bits_le {Z : Type} {S : Finset Z} {N : ℕ} {L : ℝ} (hS : S.Nonempty) (hN : 0 < N)
    (h : (2:ℝ)^(-L) * N ≤ S.card) : Real.logb 2 ((N:ℝ)/S.card) ≤ L := by
  have s0 : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have n0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), div_le_iff₀ s0]
  have : (N:ℝ) = (2:ℝ)^L * ((2:ℝ)^(-L) * N) := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
  rw [this]; gcongr

theorem truncation (δ ε : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (ε0 : 0 < ε) (hε : ε < δ/6)
    (p : ℕ) [Fact p.Prime] (l : ℕ) (hl : 1 ≤ l) (s : ℕ) (U : Matrix (Fin s) (Fin s) ℤ)
    (hU : U.det ≠ 0) (c : ℤ) (X Y : Finset (Fin s → ℤ)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (E : Finset ((Fin s → ℤ) × (Fin s → ℤ)))
    (hE : E ⊆ (X ×ˢ Y).filter (fun q => form U q.1 q.2 - c = 0)) (a : ℝ) (ha : δ/2 ≤ a)
    (hd : a * (X.card * Y.card) ≤ E.card) :
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.Nonempty ∧ Y'.Nonempty ∧
        (∀ x ∈ X', ∀ y ∈ Y', Local p (p^l * (form U x y - c))) ∧
        (a - 2*ε) * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) ∧
        Real.logb 2 ((X.card : ℝ)/X'.card) ≤ truncA δ ε * ((multiplicity (p:ℤ) U.det : ℝ)/l + 1) ∧
        Real.logb 2 ((Y.card : ℝ)/Y'.card) ≤ truncA δ ε * ((multiplicity (p:ℤ) U.det : ℝ)/l + 1) := by
  have hp := Fact.out (p := p.Prime)
  have hfin : FiniteMultiplicity (p:ℤ) U.det :=
    Int.finiteMultiplicity_iff.2 ⟨by simpa using hp.one_lt.ne', hU⟩
  obtain ⟨n, hn, hn'⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨S, -, R, -, hS, hR, h1, h2, h3, h4⟩ := truncate_rel (p := p) (X := X) (Y := Y)
    Subtype.val Subtype.val U hU c _ n hn' hn l hl (univ.filter fun q : X × Y => (q.1.1, q.2.1) ∈ E)
    univ univ (univ_nonempty_iff.2 hX.to_subtype) (univ_nonempty_iff.2 hY.to_subtype)
    (fun q hq => sub_eq_zero.1 (mem_filter.1 (hE (mem_filter.1 hq).2)).2) δ a ε δ0 δ1 ε0 hε ha
    (dense_univ _ _ (by
      rw [Fintype.card_coe, Fintype.card_coe]
      refine hd.trans ?_
      refine Nat.cast_le.2 (card_le_card_of_surjOn (fun q : X × Y => (q.1.1, q.2.1)) ?_)
      rintro ⟨x, y⟩ hq
      have hq := mem_coe.1 hq
      obtain ⟨hx, hy⟩ := mem_product.1 (mem_filter.1 (hE hq)).1
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_coe.2 (mem_filter.2 ⟨mem_univ _, hq⟩), rfl⟩))
  rw [card_univ, Fintype.card_coe] at h1 h2
  refine ⟨S.map (Function.Embedding.subtype _), ?_, R.map (Function.Embedding.subtype _), ?_,
    hS.map, hR.map, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · intro x hx; obtain ⟨x, _, rfl⟩ := mem_map.1 hx; exact x.2
  · intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    exact h3 x hx' y hy'
  · rw [card_map, card_map]
    unfold SymmCount.Dense at h4
    refine h4.trans ?_
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun q : X × Y => (q.1.1, q.2.1)) ?_ ?_)
    · intro q hq
      obtain ⟨h5, h6, h7⟩ := (mem_filter_any _).1 (mem_coe.1 hq)
      exact mem_coe.2 ((mem_filter_any _).2 ⟨((mem_filter_any _).1 h5).2,
        mem_map.2 ⟨_, h6, rfl⟩, mem_map.2 ⟨_, h7, rfl⟩⟩)
    · intro a _ b _ h
      exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  · exact bits_le hS.map hX.card_pos (by rwa [card_map])
  · exact bits_le hR.map hY.card_pos (by rwa [card_map])

end FiniteMath.SymmRect
