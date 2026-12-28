module

public import FiniteMath.FiniteLaw.Moving.Terminal

/-! Keep every ratio on the fixed alphabet. For a proportional residue block
one observed nonzero column determines all the characteristic-zero ratios.
An entirely zero block is already covered by the zero labels. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Matrix Filter Finset JSS.Multiplicity JSS.Shannon.Residual
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {k n : ℕ}

def ratios (a : ι → F) : Finset F :=
  ((univ : Finset (ι × ι)).filter (fun p => a p.1 ≠ 0 ∧ a p.2 ≠ 0)).image
    (fun p => a p.1 / a p.2)

theorem mem_ratios {a : ι → F} {z : F} : z ∈ ratios a ↔
    ∃ x y, a x ≠ 0 ∧ a y ≠ 0 ∧ a x / a y = z := by
  simp [ratios, Prod.exists, and_assoc]

theorem excludes_zero (a : ι → F) : (0:F) ∉ ratios a := by
  intro h
  obtain ⟨x,y,hx,hy,e⟩ := mem_ratios.mp h
  exact div_ne_zero hx hy e

def occurs (a : ι → F) (k : ℕ) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  ∃ L : Label (ratios a) n k, labelEvent L (X.map a)

theorem flip_label (X : Matrix (Fin n) (Fin n) ι) (a : ι → F) (k : ℕ) :
    occurs a k Xᵀ ↔ occurs a k X := by
  constructor <;> rintro ⟨⟨b,L⟩,hit⟩ <;> refine ⟨(!b,L),?_⟩ <;>
    cases b <;> simpa [labelEvent,Matrix.transpose_map] using hit

variable {q : ℕ} [Fact q.Prime] {a : ι → F} {b : ι → ZMod q}

structure SameProducts (a : ι → F) (b : ι → ZMod q) : Prop where
  zero : ∀ i, b i = 0 ↔ a i = 0
  prod : ∀ i j l m, b i * b j = b l * b m ↔ a i * a j = a l * a m

theorem SameProducts.eq_base (ref : SameProducts a b) (w : ι → ℝ) (k : ℕ) :
    Exact.base b w k = Exact.base a w k := by
  rw [residue_base]
  unfold Exact.base
  simp only [ref.zero]

theorem SameProducts.transfer (ref : SameProducts a b) :
    ∃ f : ratios a → ratios b, Function.Injective f ∧
      ∀ g : ratios a, ∀ i j, a i = (g:F) * a j ↔ b i = (f g : ZMod q) * b j := by
  have avail (g : ratios a) : ∃ r : ratios b,
      ∀ i j, a i = (g:F) * a j ↔ b i = (r : ZMod q) * b j := by
    obtain ⟨x,y,hx,hy,hxy⟩ := mem_ratios.mp g.property
    have by0 := mt (ref.zero y).mp hy
    refine ⟨⟨b x/b y,mem_ratios.mpr ⟨x,y,mt (ref.zero x).mp hx,by0,rfl⟩⟩,?_⟩
    intro i j
    dsimp only
    rw [← hxy,div_mul_eq_mul_div,div_mul_eq_mul_div,
      eq_div_iff hy,eq_div_iff by0,ref.prod]
  choose f hf using avail
  refine ⟨f,?_,hf⟩
  intro g g' e
  obtain ⟨x,y,_,hy,r⟩ := mem_ratios.mp g.property
  have h : a x = (g:F) * a y := (div_eq_iff hy).mp r
  have hr := (hf g x y).mp h
  rw [e] at hr
  exact Subtype.ext (mul_right_cancel₀ hy (h.symm.trans ((hf g' x y).mpr hr)))

theorem SameProducts.row_hit {G : Set (ZMod q)} (ref : SameProducts a b)
    (X : Matrix (Fin n) (Fin n) ι) (h : rowDominant G k (X.map b)) :
    ∃ L : RowLabel (ratios a) n k, rowEvent L (X.map a) := by
  rcases h with ⟨S,hS,hz⟩ | ⟨S,hS,r,_,g,_,hg,hrel⟩
  · exact ⟨.inl ⟨S,hS⟩, fun j i hi => (ref.zero _).mp (hz i hi j)⟩
  let T : PropSupport n k := ⟨S,hS⟩
  let s := anchor T
  have hs : s ∈ S := anchor_mem T
  by_cases has : ∃ j, b (X r j) ≠ 0
  · obtain ⟨j₀,hj⟩ := has
    have ne (i) (hi : i ∈ S) : a (X i j₀) ≠ 0 := by
      apply mt (ref.zero _).mpr
      exact (hrel i hi j₀).trans_ne (mul_ne_zero (hg i hi).1 hj)
    let c : S.erase s → ratios a := fun i =>
      ⟨a (X i.val j₀)/a (X s j₀),mem_ratios.mpr
        ⟨_,_,ne i.val (mem_of_mem_erase i.property),ne s hs,rfl⟩⟩
    let P : PropLabel (ratios a) n k := ⟨T,c⟩
    refine ⟨.inr P, ?_⟩
    intro j i hi
    change a (X i j) = propMultiplier P i * a (X s j)
    by_cases ieq : i = s
    · subst i
      rw [show propMultiplier P s = 1 from propMultiplier_anchor P,one_mul]
    have hi' : i ∈ S.erase s := mem_erase.mpr ⟨ieq,hi⟩
    have cp : propMultiplier P i = a (X i j₀)/a (X s j₀) := propMultiplier_erase P ⟨i,hi'⟩
    rw [cp,div_mul_eq_mul_div,eq_div_iff (ne s hs),← ref.prod]
    change (X.map b) i j * (X.map b) s j₀ = (X.map b) i j₀ * (X.map b) s j
    rw [hrel i hi j,hrel s hs j₀,hrel i hi j₀,hrel s hs j]
    ring
  · push Not at has
    refine ⟨.inl ⟨S.erase s,card_erase_anchor T⟩,?_⟩
    intro j i hi
    apply (ref.zero _).mp
    exact (hrel i (mem_of_mem_erase hi) j).trans (by simp [has])

theorem SameProducts.force (ref : SameProducts a b) (w : ι → ℝ) (k n : ℕ) :
    ForcesEvent b (Extremizer.geometricExceptional (symbolMass w b) k)
      (fun X : Sparse.Square n ι => occurs a k X) := by
  intro R S X good cols
  rcases exceptional_subspace_forces_residue b (symbolMass w b) R S X good cols with h | h
  · obtain ⟨L,hL⟩ := ref.row_hit X h
    exact ⟨(false,L),hL⟩
  · obtain ⟨L,hL⟩ := ref.row_hit (G := lawScalars (symbolMass w b)) (k := k) Xᵀ (by simpa only [Matrix.transpose_map] using h)
    exact ⟨(true,L),hL⟩

end JSS.Moving
