module

public import Review.BinaryProductProof.SplitTrace

@[expose] public section

/-!
# Width and closest-pair distance above the four-term product

Use the deletion scale whose threshold is the four-term product.
The common deletion set at this scale witnesses a short pair. Every
closest pair therefore loses at most the same number of rows, and
the agreement projection has the expected rank.
-/

noncomputable section
namespace SignProjection.Split

open Finset Length
open scoped Classical

variable {S : System} {h : ℕ} {D : Cut}

private lemma pos (h : ℕ) : 1 ≤ u h := le_max_left _ _

private lemma room (hs : 5 ≤ h) : u h + 2 ≤ h := by
  unfold u
  omega

private lemma Above.strict (a : Above S h) : limit h (u h) < S.a*S.b := by
  rw [crossing a.size (pos h) (room a.size),
    ite_eq_right (show ¬ 2*u h+6 ≤ h by unfold u; omega),mul_assoc]
  exact a.product

private lemma Above.candidate (a : Above S h) : Candidate S h (u h) :=
  ⟨a.size,pos h,by unfold u last; omega,a.rank,a.order,
    strong_width a.size a.rank a.large (room a.size) a.strict,a.strict.le⟩

/-- The small scales have width twice h. Larger scales use the
hierarchy bound at the corresponding active level. -/
lemma Above.width (a : Above S h) : S.b ≤ B h := by
  by_cases active : 3 ≤ u h
  · exact (a.candidate.active active).cap a.candidate
  have size := a.size
  have small : scale (u h) = 1 := by unfold scale; have := pos h; omega
  rw [B,Length.width,small,pow_one,Nat.sub_add_cancel (by omega)]
  by_contra! wide
  have upper := Boundary.above S size a.rank (wide.trans_le a.order) wide
  have gap := last_below size
  rw [show last h = 2 by unfold last; unfold u at active; omega,
    show 2*h-2 = 2*(h-1) by omega,mul_assoc (h+2)] at gap
  exact (upper.trans_lt gap).not_ge a.product.le

/-- The closest signed distance, measured in projective rows, is at most
the deletion budget at the chosen scale. -/
lemma Above.near (a : Above D.S h) : D.a₁ ≤ L h := by
  have cap := room a.size
  obtain ⟨E,small,few⟩ := all_scales h D.S (u h) a.size (pos h) cap
    a.rank a.order a.large a.strict
  have many := a.large
  obtain ⟨f,hf,g,hg,ne,off⟩ := exists_mate few (by omega)
  have sub : disagreements g f ⊆ E := by
    intro i hi
    by_contra outside
    exact (mem_disagreements i g f).mp hi (congrFun off ⟨i,mem_compl.mpr outside⟩)
  have bound := (D.minimal.least g hg f hf ne).trans ((card_le_card sub).trans small)
  rw [D.a₁_count,Hierarchy.pow_step (pos h)] at bound
  unfold L
  omega

/-- Restricting to the agreement rows drops the rank to exactly h. -/
lemma Above.rank_step (a : Above D.S h) : D.agree.rank = h :=
  a.candidate.projection

end SignProjection.Split
