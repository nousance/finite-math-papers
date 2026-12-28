module

public import Review.SymmWeightProof.Grid

@[expose] public section

/-! # The weight of a symmetric table splits over the parts of the encoding -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset FiniteMath.SymmCount
open scoped Classical

/-- Weights in `[0,1]` for the two values at each unordered pair, with sum at most `a` off the
diagonal. -/
structure IsSym {ι : Type} (a : ℝ) (σ : Sym2 ι → Bool → ℝ) : Prop where
  nonneg : ∀ z b, 0 ≤ σ z b
  le_one : ∀ z b, σ z b ≤ 1
  total : ∀ z, ¬ z.IsDiag → σ z true + σ z false ≤ a

/-- The entry of a symmetric table at an unordered pair. -/
def bitAt {ι : Type} (U : ι → ι → Bool) (z : Sym2 ι) : Bool := decide (∃ i j, z = s(i, j) ∧ U i j = true)

theorem bitAt_mk {ι : Type} {U : ι → ι → Bool} (hU : ∀ i j, U i j = U j i) (i j : ι) :
    bitAt U s(i, j) = U i j := by
  have : (∃ i' j', s(i, j) = s(i', j') ∧ U i' j' = true) ↔ U i j = true := by
    constructor
    · rintro ⟨i', j', h, hU'⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hU'
      · rw [hU]; exact hU'
    · exact fun h => ⟨i, j, rfl, h⟩
  unfold bitAt
  simp only [this, Bool.decide_eq_true]

/-- The product weight of a symmetric table. -/
def bwt {ι : Type} [Fintype ι] (σ : Sym2 ι → Bool → ℝ) (U : ι → ι → Bool) : ℝ := ∏ z, σ z (bitAt U z)

variable {a : ℝ}

theorem IsSym.bwt_nonneg {ι : Type} [Fintype ι] {σ : Sym2 ι → Bool → ℝ} (h : IsSym a σ)
    (U : ι → ι → Bool) : 0 ≤ bwt σ U := Finset.prod_nonneg fun z _ => h.nonneg z _

theorem IsSym.sum_le {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Sym2 ι → Bool → ℝ} (h : IsSym a σ) :
    ∑ f : Sym2 ι → Bool, ∏ z, σ z (f z) ≤ a^(Fintype.card ι).choose 2 * 2^Fintype.card ι := by
  rw [sum_prod_bool]
  have e1 : ∏ z : Sym2 ι, (σ z true + σ z false) ≤ ∏ z : Sym2 ι, if ¬ z.IsDiag then a else 2 :=
    prod_le_prod₀ (fun z _ => add_nonneg (h.nonneg _ _) (h.nonneg _ _)) fun z _ => by
      split
      · next hz => exact h.total z hz
      · linarith [h.le_one z true, h.le_one z false]
  refine e1.trans (le_of_eq ?_)
  rw [prod_ite, prod_const, prod_const]
  have c1 : (univ.filter fun z : Sym2 ι => ¬ z.IsDiag).card = (Fintype.card ι).choose 2 := by
    rw [← Sym2.card_subtype_not_diag, Fintype.card_subtype]
  have c2 : (univ.filter fun z : Sym2 ι => ¬¬ z.IsDiag).card = Fintype.card ι := by
    rw [← Sym2.card_subtype_diag, Fintype.card_subtype]
    congr 1; ext z; simp
  rw [c1, c2]

variable {s : ℕ}

theorem IsSym.sub {σ : Sym2 (Fin s) → Bool → ℝ} (h : IsSym a σ) (G : Finset (Fin s)) :
    IsSym a fun z : Sym2 ↥G => σ (z.map Subtype.val) :=
  ⟨fun _ => h.nonneg _, fun _ => h.le_one _, fun z hz => h.total _ fun h' => hz (by
    induction z with
    | _ i j =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h'
      rw [Sym2.mk_isDiag_iff]; exact Subtype.ext h')⟩

theorem IsSym.sub_sum {σ : Sym2 (Fin s) → Bool → ℝ} (h : IsSym a σ) (X : Finset (Fin s)) :
    ∑ f : Sym2 ↥X → Bool, ∏ z : Sym2 ↥X, σ (z.map Subtype.val) (f z) ≤ a^X.card.choose 2 * 2^X.card := by
  have := (h.sub X).sum_le
  rw [Fintype.card_coe] at this
  exact this

/-- The weights of the word of an index `c` outside `G`. -/
def rowGrid (σ : Sym2 (Fin s) → Bool → ℝ) (G : Finset (Fin s)) (c : Fin s) : ↥G → Bool → ℝ :=
  fun i => σ s(c, i.1)

theorem IsSym.row {σ : Sym2 (Fin s) → Bool → ℝ} (h : IsSym a σ) {G : Finset (Fin s)} {c : Fin s}
    (hc : c ∉ G) : IsGrid a (rowGrid σ G c) :=
  ⟨fun _ => h.nonneg _, fun _ => h.le_one _, fun i => h.total _ fun h' => hc (by
    rw [Sym2.mk_isDiag_iff] at h'; rw [h']; exact i.2)⟩

theorem prod_sub_le {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → ℝ} (h0 : ∀ z, 0 ≤ F z)
    (h1 : ∀ z, F z ≤ 1) (ψ : κ → ι) (hψ : Function.Injective ψ) : ∏ z, F z ≤ ∏ k, F (ψ k) := by
  rw [← prod_image (s := univ) (g := ψ) (f := F) fun x _ y _ h => hψ h]
  exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun z _ => h0 z) fun z _ _ => h1 z

theorem split_weight {σ : Sym2 (Fin s) → Bool → ℝ} (h : IsSym a σ) {U : Fin s → Fin s → Bool}
    (hU : ∀ i j, U i j = U j i) (G D E T : Finset (Fin s)) (gd : Disjoint G D) (ge : Disjoint G E)
    (gt : Disjoint G T) (de : Disjoint D E) (dt : Disjoint D T) (et : Disjoint E T) :
    bwt σ U ≤ (∏ z : Sym2 ↥G, σ (z.map Subtype.val) (block U G z)) *
      ((∏ c : ↥D, wgt (rowGrid σ G c) (word U G c)) * ((∏ c : ↥E, wgt (rowGrid σ G c) (word U G c)) *
        ((∏ z : Sym2 ↥D, σ (z.map Subtype.val) (block U D z)) *
          ((∏ z : Sym2 ↥E, σ (z.map Subtype.val) (block U E z)) *
            ∏ c : ↥T, wgt (rowGrid σ G c) (word U G c))))) := by
  let inn : ∀ X : Finset (Fin s), Sym2 ↥X → Sym2 (Fin s) := fun X => Sym2.map Subtype.val
  let out : ∀ X : Finset (Fin s), ↥X × ↥G → Sym2 (Fin s) := fun X q => s(q.1.1, q.2.1)
  let ψ : Sym2 ↥G ⊕ (↥D × ↥G) ⊕ (↥E × ↥G) ⊕ Sym2 ↥D ⊕ Sym2 ↥E ⊕ (↥T × ↥G) → Sym2 (Fin s) :=
    Sum.elim (inn G) (Sum.elim (out D) (Sum.elim (out E) (Sum.elim (inn D) (Sum.elim (inn E) (out T)))))
  have iinn : ∀ X, Function.Injective (inn X) := fun X => Sym2.map.injective Subtype.val_injective
  have iout : ∀ X, Disjoint G X → Function.Injective (out X) := by
    rintro X hX ⟨c, i⟩ ⟨c', i'⟩ h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · exact absurd c.2 (disjoint_left.1 hX (by simp only at h1; rw [h1]; exact i'.2))
  -- membership tests separate the parts
  have mi : ∀ (X : Finset (Fin s)) (z : Sym2 ↥X) x, x ∈ inn X z → x ∈ X := by
    intro X z x hx
    obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hx; exact y.2
  have ne : ∀ (X : Finset (Fin s)) (z : Sym2 ↥X), ∃ x, x ∈ inn X z := by
    intro X z
    induction z with
    | _ i j => exact ⟨i.1, Sym2.mem_mk_left _ _⟩
  have m1 : ∀ (X : Finset (Fin s)) (q : ↥X × ↥G), q.1.1 ∈ out X q := fun X q => Sym2.mem_mk_left _ _
  have m2 : ∀ (X : Finset (Fin s)) (q : ↥X × ↥G), q.2.1 ∈ out X q := fun X q => Sym2.mem_mk_right _ _
  have ii : ∀ X Y, Disjoint X Y → ∀ z w, inn X z ≠ inn Y w := by
    intro X Y hXY z w e
    obtain ⟨x, hx⟩ := ne X z
    exact disjoint_left.1 hXY (mi X z x hx) (mi Y w x (e ▸ hx))
  have go : ∀ X, Disjoint G X → ∀ z q, inn G z ≠ out X q := by
    intro X hX z q e
    exact disjoint_left.1 hX (mi G z _ (e ▸ m1 X q)) q.1.2
  have oi : ∀ X Y, Disjoint G Y → ∀ q w, out X q ≠ inn Y w := by
    intro X Y hY q w e
    exact disjoint_left.1 hY q.2.2 (mi Y w _ (e ▸ m2 X q))
  have oo : ∀ X Y, Disjoint X Y → Disjoint G X → ∀ q q', out X q ≠ out Y q' := by
    intro X Y hXY hX q q' e
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact disjoint_left.1 hXY q.1.2 (by rw [h1]; exact q'.1.2)
    · exact disjoint_left.1 hX q'.2.2 (by rw [← h1]; exact q.1.2)
  have hψ : Function.Injective ψ := by
    refine (iinn G).sumElim ((iout D gd).sumElim ((iout E ge).sumElim ((iinn D).sumElim
      ((iinn E).sumElim (iout T gt) fun z q => ?_) ?_) ?_) ?_) ?_
    · intro e; exact oi T E ge q z e.symm
    · rintro z (w | q)
      · exact ii D E de z w
      · intro e; exact oi T D gd q z e.symm
    · rintro q (w | w | q')
      · exact oi E D gd q w
      · exact oi E E ge q w
      · exact oo E T et ge q q'
    · rintro q (q' | w | w | q')
      · exact oo D E de gd q q'
      · exact oi D D gd q w
      · exact oi D E ge q w
      · exact oo D T dt gd q q'
    · rintro z (q | q | w | w | q)
      · exact go D gd z q
      · exact go E ge z q
      · exact ii G D gd z w
      · exact ii G E ge z w
      · exact go T gt z q
  refine (prod_sub_le (F := fun z => σ z (bitAt U z)) (fun z => h.nonneg _ _) (fun z => h.le_one _ _)
    ψ hψ).trans (le_of_eq ?_)
  have p1 : ∀ X : Finset (Fin s), ∏ z : Sym2 ↥X, σ (inn X z) (bitAt U (inn X z)) =
      ∏ z : Sym2 ↥X, σ (z.map Subtype.val) (block U X z) := by
    intro X
    refine prod_congr rfl fun z _ => ?_
    induction z with
    | _ i j =>
      rw [block_apply hU]
      change σ s(i.1, j.1) (bitAt U s(i.1, j.1)) = _
      rw [bitAt_mk hU]; rfl
  have p2 : ∀ X : Finset (Fin s), ∏ q : ↥X × ↥G, σ (out X q) (bitAt U (out X q)) =
      ∏ c : ↥X, wgt (rowGrid σ G c) (word U G c) := by
    intro X
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun c _ => prod_congr rfl fun i _ => ?_
    change σ s(c.1, i.1) (bitAt U s(c.1, i.1)) = _
    rw [bitAt_mk hU]; rfl
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_sum_type, ← p1, ← p1, ← p1, ← p2, ← p2, ← p2]
  rfl

end FiniteMath.SymmWeight
