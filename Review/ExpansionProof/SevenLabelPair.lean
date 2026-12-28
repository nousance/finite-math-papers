module

public import Review.ExpansionProof.CoreHalf

@[expose] public section

/-!
# The isolated pair on seven active labels

In a nonternary chart, saturation leaves an unused free input. Its active
copy is the only other pivot. The corresponding coordinate vector in the
chart therefore gives a vector supported on precisely the copy pair.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth.Seven

open Module Finset Function Core
open scoped Classical

/-- A copy pair together with its own independent direction. -/
def Isolated (V : Space 7) (i j : Fin 7) (b : Bool) : Prop :=
  (∀ x ∈ V, x j = sign b * x i) ∧
    Pi.single i (1 : ℝ) + sign b • Pi.single j (1 : ℝ) ∈ V

theorem Isolated.symm {V : Space 7} {i j : Fin 7} {b : Bool}
    (h : Isolated V i j b) : Isolated V j i b := by
  constructor
  · intro x hx
    rw [h.1 x hx, ← mul_assoc, sign_mul_self, one_mul]
  · have h' := V.smul_mem (sign b) h.2
    rwa [smul_add, smul_smul, sign_mul_self, one_smul, add_comm] at h'

/-- The column of the inverse chart at the unused input has two nonzero
entries. This proves that the copy relation splits off a direct factor. -/
theorem isolated_of_nonternary {V : Space 7} (P : Chart V 5)
    (ha : active V = univ) (hs : signSpan V = V) (hc : (accepted V).card = 16)
    {r : Fin 7} {j : Fin 5} (h : ¬ ternary (coeff (P.form r) j)) :
    ∃ i t b, i ≠ t ∧ Isolated V i t b := by
  obtain ⟨he, ht⟩ := P.saturates h (by rw [hc]; decide)
  obtain ⟨l, -, hl⟩ := exists_mem_notMem_of_card_lt_card
    (show (Core.support (P.form r)).card < (univ : Finset (Fin 5)).card by
      rw [card_univ, Fintype.card_fin]; omega)
  have hz : coeff (P.form r) l = 0 := by simpa using hl
  have hn : P.inputs.Nonempty := by rw [← card_pos, P.card_inputs, hc]; decide
  obtain ⟨t, htr, b, hb⟩ := P.copied_outside he hs hn hl (by rw [ha]; exact mem_univ _)
  have hne := P.mem_pivots.mp (mem_erase.mp htr).2 l
  refine ⟨P.idx l, t, b, hne, hb, ?_⟩
  have hunique : (P.pivots.erase r).card ≤ 1 := by
    rw [card_erase_of_mem (P.pivot_of_bad h), P.card_pivots]
  let v := P.read.symm (Pi.single l 1)
  have hv : v.val (P.idx l) = 1 := by
    rw [← P.read_apply, show P.read v = _ from P.read.apply_symm_apply _, Pi.single_eq_same]
  have hvec : v.val = Pi.single (P.idx l) (1 : ℝ) + sign b • Pi.single t (1 : ℝ) := by
    funext a
    by_cases hat : a = t
    · subst a
      simp [hb v.val v.property, hv, hne.symm]
    by_cases hap : a ∈ P.pivots
    · have har : a = r := by
        by_contra ha'
        exact hat (card_le_one.mp hunique a (mem_erase.mpr ⟨ha', hap⟩) t htr)
      have hza : v.val a = 0 := har.symm ▸ hz
      simp [hza, (P.mem_pivots.mp hap l).symm, hat]
    rw [P.mem_pivots] at hap
    push Not at hap
    obtain ⟨k, rfl⟩ := hap
    rw [← P.read_apply, show P.read v = _ from P.read.apply_symm_apply _]
    simp [hat, Pi.single_apply, P.idx.injective.eq_iff]
  rw [← hvec]
  exact v.property

/-- On five labels a fully active hyperplane cannot itself have a copy.
Otherwise the single copy equation defines the whole hyperplane. -/
theorem no_copy {U : Space 5} (hd : finrank ℝ U = 4) (ha : active U = univ)
    {i j : Fin 5} (h : CopyAt U i j) : i = j := by
  by_contra hij
  obtain ⟨b, hb⟩ := h
  let f : Form 5 := LinearMap.proj i - sign b • LinearMap.proj j
  have hker (x : Fin 5 → ℝ) : x ∈ LinearMap.ker f ↔ x i = sign b * x j := by
    rw [LinearMap.mem_ker]
    exact sub_eq_zero
  have hr : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨Pi.single i a, ?_⟩
    change (Pi.single i a : Fin 5 → ℝ) i - sign b * (Pi.single i a : Fin 5 → ℝ) j = a
    simp [Ne.symm hij]
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, finrank_top, finrank_self, finrank_pi, Fintype.card_fin] at hdim
  have hu : U = LinearMap.ker f := Submodule.eq_of_le_of_finrank_le
    (fun x hx => (hker x).mpr (hb x hx)) (by omega)
  obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i, j} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card by
      rw [card_pair hij, card_univ, Fintype.card_fin]; decide)
  simp only [mem_insert, mem_singleton, not_or] at hk
  apply mem_active.mp (show k ∈ active U by rw [ha]; exact mem_univ _)
  rw [hu, hker]
  simp [Ne.symm hk.1, Ne.symm hk.2]

/-- The isolated factor is one of the two oriented lines in the two-cube. -/
def pair (b : Bool) : SignedCopy 2 1 where
  block _ := 0
  rep _ := 0
  orient i := if i = 0 then true else b
  block_rep _ := Subsingleton.elim _ _
  orient_rep _ := rfl

theorem mem_pair {x : Fin 2 → ℝ} {b : Bool} :
    x ∈ (pair b).space ↔ x 1 = sign b * x 0 := by
  rw [SignedCopy.mem_iff]
  constructor
  · exact fun h => h 1
  · intro h i
    fin_cases i
    · exact (one_mul (x 0)).symm
    · exact h

theorem active_pair (b : Bool) : active (pair b).space = univ := by
  apply eq_univ_of_forall
  intro i
  rw [mem_active, mem_pair]
  fin_cases i <;> simp [Ne.symm (sign_ne_zero b)]

theorem pair_injective : Injective (fun b => (pair b).space) := by
  intro b c h
  change (pair b).space = (pair c).space at h
  have hx : (![1, sign b] : Fin 2 → ℝ) ∈ (pair b).space := mem_pair.mpr (mul_one _).symm
  rw [h, mem_pair] at hx
  apply FiniteMath.Review.ExpansionGeometry.sign_injective
  exact hx.trans (mul_one _)

/-- The labels of the isolated factor, with neither an order nor a sign. -/
abbrev Labels := ↥(powersetCard 2 (univ : Finset (Fin 7)))

namespace Labels

theorem size (S : Labels) : S.val.card = 2 := (mem_powersetCard.mp S.property).2

theorem count : Fintype.card Labels = 21 := by
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  decide

variable (S : Labels)

def other : Fin 5 ≃ {i : Fin 7 // i ∉ S.val} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, S.size])).symm

def both : Fin 2 ≃ ↥(S.val) := (Finset.equivFinOfCardEq S.size).symm

/-- Choose arbitrary labellings within the pair and its complement once
for each unordered pair. The count is independent of these choices. -/
def axes : (Fin 5 ⊕ Fin 2) ≃ Fin 7 :=
  ((Equiv.sumCongr S.other S.both).trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCompl fun i => i ∈ S.val)

theorem inl (i : Fin 5) : S.axes (.inl i) ∉ S.val := (S.other i).property

theorem inr (i : Fin 2) : S.axes (.inr i) ∈ S.val := (S.both i).property

theorem distinct : S.axes (.inr 0) ≠ S.axes (.inr 1) :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj (S.axes.injective h))

theorem labels : S.val = {S.axes (.inr 0), S.axes (.inr 1)} := by
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact S.inr 0
    · exact S.inr 1
  rw [card_pair S.distinct, S.size]

end Labels

/-- The direction of a copy may be reversed without affecting its sign,
so it may be put in the order chosen for the unordered pair. -/
theorem isolate_labels {V : Space 7} {i j : Fin 7} {b : Bool}
    (hne : i ≠ j) (h : Isolated V i j b) :
    ∃ S : Labels, Isolated V (S.axes (.inr 0)) (S.axes (.inr 1)) b := by
  let S : Labels := ⟨{i,j}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hne⟩⟩
  refine ⟨S, ?_⟩
  have h₀ : S.axes (.inr 0) = i ∨ S.axes (.inr 0) = j :=
    (mem_insert.mp (S.inr 0)).imp_right mem_singleton.mp
  have h₁ : S.axes (.inr 1) = i ∨ S.axes (.inr 1) = j :=
    (mem_insert.mp (S.inr 1)).imp_right mem_singleton.mp
  rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁
  · exact False.elim (S.distinct (h₀.trans h₁.symm))
  · rwa [h₀, h₁]
  · rw [h₀, h₁]
    exact h.symm
  · exact False.elim (S.distinct (h₀.trans h₁.symm))

end FiniteMath.Boundary.Expansion.Sixth.Seven
end
