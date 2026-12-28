module

public import Review.ExpansionProof.LinkRatioBase
public import Review.ExpansionProof.LinkFixedCore

@[expose] public section

/-! # Rank probability and conditioning for proper rectangular fair signs -/

noncomputable section
namespace FiniteMath.Boundary.Links

open Filter Finset Expansion
open scoped Classical

variable {m n k : ℕ}

/-- When the target rank is positive, a copy system exists. Use the first
`m-k` coordinates as representatives and attach every extra coordinate to
the first representative. -/
theorem family_pos (hkm : k < m) : 1 ≤ ((Partition.family m k).card : ℝ) := by
  let C : Core.SignedCopy m (m-k) :=
    { block := fun i => if h : i.val < m-k then ⟨i.val,h⟩ else ⟨0,by omega⟩
      rep := Fin.castLE (Nat.sub_le m k)
      orient := fun _ => true
      block_rep := by intro j; simp [j.isLt]
      orient_rep := fun _ => rfl }
  have hn : (Partition.family m k).Nonempty :=
    ⟨C.space, Partition.mem_family.mpr ⟨_,C,Nat.sub_add_cancel hkm.le,rfl⟩⟩
  exact_mod_cast (show 1 ≤ (Partition.family m k).card from card_pos.mpr hn)

/-- Every maximal row witness can be realized exactly as the column span of
a sign array once there is room for a basis. Repeated basis columns suffice
to fill the remaining slots. -/
theorem sign_realization {V : Core.Space m} (hV : V ∈ Partition.family m k)
    (hkm : k < m) (hn : m-k ≤ n) :
    ∃ x : SignArray m n, Submodule.span ℝ (Set.range (signMatrix x).col) = V := by
  obtain ⟨d,C,hd,rfl⟩ := Partition.mem_family.mp hV
  let f : ↥(Core.accepted C.space) → Fin m → ℝ := fun y => Core.signs y.val
  have hf : Submodule.span ℝ (Set.range f) = C.space := by
    have he : Set.range f =
        Core.signs '' (Core.accepted C.space : Set (Fin m → Bool)) := by
      ext y
      exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
    rw [he]
    exact C.span_eq
  obtain ⟨ι,e,he,hspan,hlin⟩ := exists_linearIndependent' ℝ f
  have : Finite ι := Finite.of_injective _ he
  let _ := Fintype.ofFinite ι
  have hi : Fintype.card ι = d := by
    rw [← finrank_span_eq_card hlin,hspan,hf,C.dim]
  let b := Fintype.equivFinOfCardEq hi
  let g : Fin n → ι := fun j =>
    b.symm (if h : j.val < d then ⟨j.val,h⟩ else ⟨0,by omega⟩)
  have hg : Function.Surjective g := by
    intro i
    refine ⟨Fin.castLE (by omega : d ≤ n) (b i),?_⟩
    simp [g,(b i).isLt]
  let x : SignArray m n := fun i j => (e (g j)).val i
  refine ⟨x,?_⟩
  change Submodule.span ℝ (Set.range ((f ∘ e) ∘ g)) = C.space
  rw [hg.range_comp,hspan,hf]

/-- Both rank events have positive fair probability for every feasible
positive target rank, even before passing to the asymptotic estimates. -/
theorem rank_event_pos (point : Bool) (hkm : k < m) (hn : m-k ≤ n) :
    0 < prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) point k) := by
  have hc : 1 ≤ (Partition.family m k).card := by exact_mod_cast family_pos hkm
  obtain ⟨V,hV⟩ := card_pos.mp hc
  obtain ⟨x,hx⟩ := sign_realization hV hkm hn
  have hr : (signMatrix x).rank + k = m := by
    rw [← Matrix.finrank_span_range_col,hx]
    obtain ⟨d,C,hd,rfl⟩ := Partition.mem_family.mp hV
    rw [C.dim,hd]
  rw [prob_fair_eq_card]
  refine div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩⟩))
    (by positivity)
  rw [rankEvent,realMat_signSample]
  split
  · exact hr
  · exact hr.le

/-- Fair-sign probability of `E` conditional on exact deficiency `k`
(`point = true`) or deficiency at least `k` (`point = false`). -/
def givenRowRank (point : Bool) (k : ℕ) {m n : ℕ} (E : Sample m n → Prop) : ℝ :=
  prob 0 (1/2) (1/2) (fun x => rankEvent point k x ∧ E x) /
    prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) point k)

theorem row_complement (point : Bool) (k : ℕ) (E : Sample m n → Prop)
    (hD : 0 < prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) point k)) :
    givenRowRank point k (fun x => ¬ E x) = 1 - givenRowRank point k E := by
  have hh : prob 0 (1/2) (1/2) (fun x => rankEvent point k x ∧ ¬ E x) =
      prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) point k) -
      prob 0 (1/2) (1/2) (fun x => rankEvent point k x ∧ E x) := by
    simp only [prob,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hr : rankEvent point k x <;> by_cases he : E x <;> simp [hr,he]
  rw [givenRowRank,givenRowRank,hh,sub_div,div_self hD.ne']

/-- The strict exponential gap for the denominator is uniform in the short
side and the choice of rank event. -/
theorem row_rank_errors (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ γ < (1/2 : ℝ)^k ∧
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, k < m → m < n → ∀ point : Bool,
      |prob 0 (1/2) (1/2) (rankEvent (m := m) (n := n) point k) -
        ((Partition.family m k).card : ℝ) * (1/2 : ℝ)^(k*n)| ≤ γ^n := by
  obtain ⟨γ,ε,hγ,hγ',hε,hw⟩ := all_top false (by simp) k hk 0
  refine ⟨γ,hγ,hγ',?_⟩
  filter_upwards [hw] with n hn m hkm hmn point
  have h := hn 0 0 le_rfl hε.le (by simp) m hkm.le hmn.le (Or.inr (Or.inr hmn)) point
  rw [show pos 0 0 = 1/2 by norm_num [pos], show neg 0 0 = 1/2 by norm_num [neg],
    multiplicity, ite_eq_right hmn.ne, one_mul, fair_Z_all, ← Partition.card_family] at h
  exact h

end FiniteMath.Boundary.Links
end
