module

public import Review.ExpansionProof.ReducedLengths

@[expose] public section

/-!
# A saturating pair on six free inputs excludes every other pivot

The two five-forms determine a common orientation on all inputs. A
third form meets their common support, so its own orientations against
the two forms agree there and hence everywhere. A triple can then be
made positive on all three of its inputs. For a third five-form take
four positive inputs on its support, omitting one common input. Each
test succeeds on the original pair and fails on the proposed pivot.
-/

noncomputable section
namespace FiniteMath.Boundary.Core

open Finset
open scoped Classical

namespace Overlap

variable {A B C : Finset (Fin 6)}

private theorem common (hab : (A ∩ B).card = 4) (hc : 3 ≤ C.card) :
    ∃ i, i ∈ A ∧ i ∈ B ∧ i ∈ C := by
  have h := card_union_add_card_inter (A ∩ B) C
  have hle := card_le_univ (A ∩ B ∪ C)
  rw [Fintype.card_fin] at hle
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A ∩ B ∩ C).card from by omega)
  exact ⟨i,(mem_inter.mp (mem_inter.mp hi).1).1,(mem_inter.mp (mem_inter.mp hi).1).2,
    (mem_inter.mp hi).2⟩

private theorem three_hits (ha : A.card = 5) (hc : C.card = 3) :
    good A.card (A ∩ C).card := by
  have h := card_union_add_card_inter A C
  have hle := card_le_univ (A ∪ C)
  rw [Fintype.card_fin] at hle
  have hmax : (A ∩ C).card ≤ C.card := card_le_card inter_subset_right
  unfold good
  omega

private theorem four_hits (ha : A.card = 5) (hc : C.card = 5) (hne : A ≠ C)
    {i : Fin 6} (hi : i ∈ A) (hi' : i ∈ C) :
    good A.card (A ∩ C.erase i).card := by
  have h := card_union_add_card_inter A C
  have hle := card_le_univ (A ∪ C)
  rw [Fintype.card_fin] at hle
  have hlt : (A ∩ C).card < 5 := by
    by_contra! h'
    exact hne ((eq_of_subset_of_card_le inter_subset_left (ha.le.trans h')).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hc.le.trans h')))
  have he : A ∩ C.erase i = (A ∩ C).erase i := by ext; simp; tauto
  rw [he,card_erase_of_mem (mem_inter.mpr ⟨hi,hi'⟩)]
  unfold good
  omega

private theorem separating_set (ha : A.card = 5) (hb : B.card = 5) (hab : (A ∩ B).card = 4)
    (hc : C.card = 3 ∨ C.card = 5) (hac : A ≠ C) (hbc : B ≠ C) :
    ∃ T, good A.card (A ∩ T).card ∧ good B.card (B ∩ T).card ∧ ¬good C.card (C ∩ T).card := by
  rcases hc with h|h
  · exact ⟨C,three_hits ha h,three_hits hb h,by simp [h,good]⟩
  · obtain ⟨i,hi,hj,hk⟩ := common (C := C) hab (by omega)
    refine ⟨C.erase i,four_hits ha h hac hi hk,four_hits hb h hbc hj hk,?_⟩
    rw [inter_eq_right.mpr (erase_subset _ _),card_erase_of_mem hk,h]
    decide

private theorem orient_third {f g h : Form 6} {b : Fin 6 → Bool} {e : Bool}
    (hf : Oriented f b true) (hg : Oriented g b e)
    (hf' : Aligned f h) (hg' : Aligned g h)
    (hu : support f ∪ support g = univ) (hfg : (support f ∩ support g).card = 4)
    (hh : 3 ≤ (support h).card) : ∃ d, Oriented h b d := by
  obtain ⟨d,hd⟩ := hf'
  obtain ⟨r,hr⟩ := hg'
  have hf'' (i) (hi : i ∈ support f) (hi' : i ∈ support h) :
      sign d * coeff h i = sign (b i) := by
    rw [hd i (mem_support.mp hi) (mem_support.mp hi'),← mul_assoc,sign_mul_self]
    exact hf i hi
  obtain ⟨i,hi,hj,hk⟩ := common hfg hh
  have he : sign d * sign r = sign e := by
    apply mul_right_cancel₀ (mem_support.mp hj)
    rw [mul_assoc,← hr i (mem_support.mp hj) (mem_support.mp hk),hf'' i hi hk,hg i hj]
  refine ⟨d,fun j hj => ?_⟩
  rcases mem_union.mp (show j ∈ support f ∪ support g by rw [hu]; exact mem_univ _) with h'|h'
  · exact hf'' j h' hj
  · rw [hr j (mem_support.mp h') (mem_support.mp hj),← mul_assoc,he,hg j h']

theorem separates_third {f g h : Form 6} (ht : ∀ i, ternary (coeff f i))
    (ht' : ∀ i, ternary (coeff g i)) (h₁ : Aligned f g) (h₂ : Aligned f h) (h₃ : Aligned g h)
    (hu : support f ∪ support g = univ) (ha : (support f).card = 5)
    (hb : (support g).card = 5) (hab : (support f ∩ support g).card = 4)
    (hc : (support h).card = 3 ∨ (support h).card = 5)
    (hac : support f ≠ support h) (hbc : support g ≠ support h) :
    ∃ x ∈ valid f ∩ valid g, x ∉ valid h := by
  obtain ⟨b,e,hf,hg⟩ := orient_pair ht ht' h₁
  obtain ⟨d,hh⟩ := orient_third hf hg h₂ h₃ hu hab (by omega)
  obtain ⟨T,ht₁,ht₂,ht₃⟩ := separating_set ha hb hab hc hac hbc
  let x := fun i => if i ∈ T then b i else !(b i)
  have he (S) : hits b x S = S ∩ T := by
    ext i
    by_cases hi : i ∈ T <;> simp [hits,x,hi]
  refine ⟨x,?_⟩
  rw [mem_inter,valid_iff hf,valid_iff hg,valid_iff hh,he,he,he]
  exact ⟨⟨ht₁,ht₂⟩,ht₃⟩

end Overlap

namespace Chart

variable {m : ℕ} {V : Space m} (P : Chart V 6)

theorem no_more_pivots (hr : Reduced V) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ 6) {p q : Fin m}
    (hp : p ∈ P.pivots) (hq : q ∈ P.pivots)
    (ha : (support (P.form p)).card = 5) (hb : (support (P.form q)).card = 5)
    (hab : (support (P.form p) ∩ support (P.form q)).card = 4)
    (he : P.inputs = valid (P.form p) ∩ valid (P.form q)) : P.pivots = {p,q} := by
  have hk : 5 ≤ 6 := by decide
  have ht (Q : Chart V 6) := Q.ternary_of_reduced hc.ge hs hr hk
  have hu := P.covers_pair hr hs hc p q (by rw [← he,P.card_inputs,hc])
  refine Subset.antisymm ?_ (insert_subset hp (singleton_subset_iff.mpr hq))
  intro r hmem
  by_contra hn
  have hne : p ≠ r ∧ q ≠ r := by simpa [eq_comm] using hn
  have hc' := P.three_or_five hr hs hc hk hmem
  obtain ⟨x,hx,hx'⟩ := Overlap.separates_third (ht P p) (ht P q)
    (P.aligned hp q ht) (P.aligned hp r ht) (P.aligned hq r ht) hu ha hb hab hc'
    (fun h => hne.1 (P.eq_of_support hr hs hc hk hp h))
    (fun h => hne.2 (P.eq_of_support hr hs hc hk hq h))
  exact hx' (P.subset_valid r (he.symm ▸ hx))

end Chart

end FiniteMath.Boundary.Core
end
