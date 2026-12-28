module

public import Review.BinaryProductProof.DenseTests

@[expose] public section

/-!
# The unused assignments in a fibre

A bound on missing assignments replaces completion of the row set in
the handwritten proof. All positions, including their signs, are counted.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

namespace System
def opposite (S : System) (i : S.I) := Classical.choose (S.refl i)

lemma opposite_apply (S : System) (i : S.I) (f : S.I → ℝ) (hf : f ∈ S.B) :
    f (S.opposite i) = -f i := Classical.choose_spec (S.refl i) f hf

lemma opposite_inj (S : System) : Function.Injective S.opposite := by
  intro i j e
  exact S.sep i j fun f hf => neg_injective (by
    rw [← S.opposite_apply i f hf, ← S.opposite_apply j f hf, e])
end System

namespace Cut

variable (D : Cut)

/-- A fibre of the observations made by the paired columns. -/
def group (v : D.X → ℝ) :=
  univ.filter fun i : ↥(D.sᶜ : Finset D.S.I) => rowEval D.X i = v

@[simp] lemma mem_group {i : ↥(D.sᶜ : Finset D.S.I)} {v : D.X → ℝ} :
    i ∈ D.group v ↔ rowEval D.X i = v := by simp [group]

lemma opposite_group (v : D.X → ℝ) : #(D.group (-v)) ≤ #(D.group v) := by
  refine card_le_card_of_injOn D.agree.opposite ?_ D.agree.opposite_inj.injOn
  intro i hi
  apply (D.mem_group).mpr
  funext f
  have eq : f.val i = -v f := congrFun (D.mem_group.mp hi) f
  change f.val (D.agree.opposite i) = v f
  rw [D.agree.opposite_apply i f.val (D.X_subset f.property),eq,neg_neg]

lemma groups_size : ∑ v ∈ rows D.X, #(D.group v) = 2*D.a₀ := by
  unfold group
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun i hi =>
    show rowEval D.X i ∈ rows D.X from mem_image_of_mem _ hi), card_univ,
    Fintype.card_coe, D.a₀_count]

lemma group_nonempty {v : D.X → ℝ} (hv : v ∈ rows D.X) : (D.group v).Nonempty := by
  obtain ⟨i,_,e⟩ := mem_image.mp hv
  exact ⟨i,D.mem_group.mpr e⟩

namespace Frame
variable {D} (F : Frame D)

def fibre (v : D.X → ℝ) :=
  (D.group v).image (fun i => F.bits i.val)

lemma fibre_in (v : D.X → ℝ) : F.fibre v ⊆ cube F.E.U := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact F.bits_mem i.val

lemma fibre_size (v : D.X → ℝ) : #(F.fibre v) = #(D.group v) := by
  apply card_image_iff.mpr
  intro i hi j hj eq
  refine F.record_inj (Prod.ext ?_ eq)
  exact (D.mem_group.mp hi).trans (D.mem_group.mp hj).symm

def rich (v : D.X → ℝ) := 3 * #(cube F.E.U) < 4 * #(F.fibre v)

/-- Flip one basis entry inside the large set of paired restrictions.
Only the two opposite fibres can tell the resulting pair apart. -/
theorem rich_of_dense (h : D.pairs.Dense) (ha : 3 * 2^F.w < 4 * D.a₁)
    {v : D.X → ℝ} (hv : v ∈ rows D.X) : F.rich v := by
  obtain ⟨f,g,ne,differ⟩ := D.pairs.dense_witness h hv
  have diff := F.contrast_lower f.property g.property (fun e => ne (Subtype.ext e))
  have sub : disagreements f.val g.val ⊆ D.group v ∪ D.group (-v) := by
    intro i hi
    have e := differ (rowEval D.X i) (mem_image_of_mem (rowEval D.X) (mem_univ i))
      ((mem_disagreements _ _ _).mp hi)
    rwa [mem_union,D.mem_group,D.mem_group]
  have bound := (diff.trans (card_le_card sub)).trans (card_union_le _ _)
  rw [D.a₁_count] at bound
  have := D.opposite_group v
  unfold rich
  rw [F.fibre_size, card_cube, Fintype.card_coe]
  unfold w at ha
  omega

lemma no_rich (h : ∀ v ∈ rows D.X, ¬ F.rich v) :
    4 * D.a₀ ≤ 3 * D.M * 2^F.w := by
  have le : ∀ v ∈ rows D.X, 4 * #(D.group v) ≤ 3 * 2^F.w := by
    intro v hv
    have e := h v hv
    rw [rich,F.fibre_size,card_cube,Fintype.card_coe] at e
    exact not_lt.mp e
  have s := sum_le_sum le
  rw [← mul_sum, D.groups_size, sum_const, smul_eq_mul, D.M_count] at s
  nlinarith

/-- An extra single column has a linear part and a shift that is constant
on each fibre. -/
lemma inside {f : D.S.I → ℝ} {L : (F.E.U → ℝ) →ₗ[ℝ] ℝ}
    {g : ↥(D.sᶜ : Finset D.S.I) → ℝ} (hf : f ∈ D.S.B) (hg : g ∈ space D.X)
    (off : ∀ i : ↥(D.sᶜ : Finset D.S.I), f i.val = L (F.bits i.val) + g i)
    (i : ↥(D.sᶜ : Finset D.S.I)) (v : D.X → ℝ) (hi : i ∈ D.group v)
    (u : F.E.U → ℝ) (hu : u ∈ F.fibre v) : IsSign (L u + g i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  have e := same_in_span ((D.mem_group.mp hi).trans (D.mem_group.mp hj).symm) hg
  rw [e, ← off j]
  exact D.S.signs _ hf _

lemma no_extra_if_rich (h : ∀ v ∈ rows D.X, F.rich v) : D.y = F.w := by
  have sub : project D.sᶜ D.S.B ⊆ D.X ∪ (F.E.U ∪ F.E.U.image Neg.neg) := by
    intro y hy
    by_cases paired : y ∈ D.X
    · exact mem_union_left _ paired
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    obtain ⟨L,nz,g,hg,_,off,_⟩ := F.single_parts hf paired
    have each (i : ↥(D.sᶜ : Finset D.S.I)) :
        g i = 0 ∧ ∃ j : F.E.U, ∃ σ : ℝ, IsSign σ ∧ ∀ u, L u = σ * u j :=
      rigid (F.fibre_in _) (h _ (mem_image_of_mem (rowEval D.X) (mem_univ i))) L (g i)
        (F.inside hf hg off i _ (D.mem_group.mpr rfl)) nz
    obtain ⟨i,_⟩ := D.comp_ne
    obtain ⟨_,j,σ,sg,eq⟩ := each ⟨i,by assumption⟩
    have e : restrict D.sᶜ f = σ • j.val := by
      funext u
      change f u.val = σ * j.val u
      rw [off u, (each u).1, add_zero, eq, F.bits_off]
      rfl
    apply mem_union_right
    rcases sg with rfl|rfl
    · rw [one_smul] at e
      exact mem_union_left _ (e.symm ▸ j.property)
    · rw [neg_one_smul] at e
      exact mem_union_right _ (mem_image.mpr ⟨_,j.property,e.symm⟩)
  have bound := card_le_card sub
  rw [D.c_count, D.c_eq, F.count] at bound
  have := F.enough
  omega

lemma slide_impossible {s t : ℝ} (hs : IsSign s) (a : IsSign (s+t))
    (b : IsSign (-s+t)) : t = 0 := by
  rcases hs with e|e <;> rcases a with g|g <;> rcases b with h|h <;> linarith

lemma single_shift {f : D.S.I → ℝ} (hf : f ∈ D.S.B)
    (single : restrict D.sᶜ f ∉ D.X)
    (dense : ∃ v ∈ rows D.X, F.rich v) :
    ∃ u : F.E.U, ∃ σ : ℝ, IsSign σ ∧ ∃ g ∈ space D.X,
      (∀ i : ↥(D.sᶜ : Finset D.S.I), f i.val = σ * F.bits i.val u + g i) ∧
      (∀ j ∈ D.s, f j = σ * F.lift u j) := by
  obtain ⟨v,hv,rich⟩ := dense
  obtain ⟨i,hi⟩ := D.group_nonempty hv
  obtain ⟨L,nz,g,hg,t,off,on⟩ := F.single_parts hf single
  obtain ⟨_,u,σ,ss,eq⟩ := rigid (F.fibre_in v) rich L (g i) (F.inside hf hg off i v hi) nz
  refine ⟨u,σ,ss,g,hg,fun j => by rw [off j,eq],?_⟩
  have zero : t = 0 := by
    by_contra nt
    apply F.single_varies hf single (t/2)
    intro j hj
    have e : f j = σ * F.lift u j + t * F.z j := by rw [on _ hj, eq]; rfl
    have ne : f j ≠ σ * F.lift u j := by
      intro he
      exact mul_ne_zero nt (sign_ne_zero (F.sign _ hj)) (by linarith)
    have neg := sign_neg_of_ne (D.S.signs _ hf j) (ss.times (D.S.signs _ (F.has u) j)) ne
    linarith
  intro j hj
  rw [on _ hj, eq, zero, zero_mul, add_zero]
  rfl

/-- When there are more single types than free coordinates, take one
which is not a selected column up to sign. On a dense fibre it must use
one particular bit. Flipping that bit on its disagreement rows produces
an injection into the missing assignments. -/
theorem missing (extra : F.w < D.y) (dense : ∃ v ∈ rows D.X, F.rich v) :
    D.a₀ + D.a₁ ≤ D.M * 2^F.w := by
  have lt : #(D.X ∪ (F.E.U ∪ F.E.U.image Neg.neg)) < #(project D.sᶜ D.S.B) := by
    rw [F.count,D.c_count,D.c_eq]
    omega
  obtain ⟨y,hy,no⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  simp only [mem_union,not_or] at no
  obtain ⟨u,σ,ss,g,hg,off,on⟩ := F.single_shift hf no.1 dense
  let b := σ • F.lift u
  have hb : b ∈ D.S.B := by
    rcases ss with e | e
    · unfold b; rw [e,one_smul]; exact F.has _
    · unfold b; rw [e,neg_one_smul]; exact D.S.closed _ (F.has _)
  have ne : f ≠ b := by
    intro e
    have h : restrict D.sᶜ f = σ • u.val := by rw [e]; unfold b; rw [map_smul,F.section_eq]
    rcases ss with es|es
    · rw [es,one_smul] at h
      exact no.2.1 (h.symm ▸ u.property)
    · rw [es,neg_one_smul] at h
      exact no.2.2 (mem_image.mpr ⟨_,u.property,h.symm⟩)
  let A := univ.filter fun i : ↥(D.sᶜ : Finset D.S.I) => f i.val ≠ b i.val
  have a : #D.s ≤ #A := by
    have sub : disagreements f b ⊆ A.image Subtype.val := by
      intro j hj
      have e := (mem_disagreements _ _ _).mp hj
      have mem := mem_compl.mpr (show j ∉ D.s from fun h => e (on j h))
      exact mem_image.mpr ⟨⟨j,mem⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
    exact (D.minimal.least _ hf _ hb ne).trans ((card_le_card sub).trans card_image_le)
  let Y := univ.image F.record
  let back := fun i : ↥(D.sᶜ : Finset D.S.I) => (rowEval D.X i, flip u (F.bits i.val))
  have bi : Function.Injective back := by
    intro i j e
    have first : rowEval D.X i = rowEval D.X j := congrArg Prod.fst e
    have last : flip u (F.bits i.val) = flip u (F.bits j.val) := congrArg Prod.snd e
    exact F.record_inj (Prod.ext first (flip_inj u last))
  have disj : Disjoint Y (A.image back) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,e⟩ := mem_image.mp hx
    have first : rowEval D.X j = rowEval D.X i := congrArg Prod.fst e
    have last : F.bits j.val = flip u (F.bits i.val) := congrArg Prod.snd e
    have e₁ := D.S.signs _ hf i.val
    have e₂ := D.S.signs _ hf j.val
    rw [off i] at e₁
    rw [off j, last, same_in_span first hg, show
      flip u (F.bits i.val) u = - F.bits i.val u by simp [flip], mul_neg] at e₂
    have z := slide_impossible (ss.times (mem_cube.mp (F.bits_mem i.val) u)) e₁ e₂
    apply (mem_filter.mp hi).2
    rw [off i,z,add_zero]
    rfl
  have sub : Y ∪ A.image back ⊆ F.possible := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact F.record_mem i
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),flip_mem (F.bits_mem _) u⟩
  have cnt := card_le_card sub
  have ysize : #Y = 2*D.a₀ := by
    unfold Y
    rw [card_image_of_injective _ F.record_inj, card_univ, Fintype.card_coe, D.a₀_count]
  rw [card_union_of_disjoint disj, ysize, card_image_of_injective _ bi, F.possible_size,
    Nat.mul_assoc] at cnt
  rw [D.a₁_count] at a
  omega

theorem fibre_loss (extra : F.w < D.y) (large : 4 ≤ D.M) :
    D.a₀ + D.a₁ ≤ D.M * 2^F.w := by
  by_cases dense : ∃ v ∈ rows D.X, F.rich v
  · exact F.missing extra dense
  push Not at dense
  have h := F.no_rich dense
  have h' := Nat.mul_le_mul_right (2^F.w) large
  have le := F.second_cap
  nlinarith

end Frame
end Cut
end SignProjection
