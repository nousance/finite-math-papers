module

public import Review.LawProperProof.Columns
public import FiniteMath.FiniteLaw.Moving.Overlap

/-! Over the residue field a pattern with `k` marked rows is a space of
codimension `k`. Distinct patterns give distinct spaces. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Finset Matrix JSS.Moving
open scoped Classical

variable {α : Type} [LinearOrder α] [Fintype α]
variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {a : ι → F} {w : ι → ℝ} {k n : ℕ}
variable {q : ℕ} [Fact q.Prime] {b : ι → ZMod q}

/-- One column lies in a space of codimension at least `d`. -/
theorem space_mass {v : ι → ℝ} (hp : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (hb : Function.Injective b) {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (S : Submodule (ZMod q) (I → ZMod q)) (hS : Module.finrank (ZMod q) S + d ≤ Fintype.card I) :
    (∑ x : I → ι, if (fun i => b (x i)) ∈ S then ∏ i, v (x i) else 0) ≤ Exact.base b v d := by
  have law : Law v := ⟨fun i => (hp i).le,hs⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : Exact.base b v 0 = 1 := by simp [Exact.base,hs]
    rw [h1]
    have hall : (∑ x : I → ι, ∏ i, v (x i)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : I) i => v i)]
      simp [hs]
    rw [← hall]
    apply sum_le_sum
    intro x _
    split
    · exact le_rfl
    · exact prod_nonneg fun _ _ => (hp _).le
  let β := (Exact.base b v d) ^ (d:ℝ)⁻¹
  have h0 := (law.base_pos b d).le
  have hβ : β^d = Exact.base b v d := Real.rpow_inv_natCast_pow h0 hd.ne'
  rw [← hβ]
  exact space_bound hp hs hb hd (Real.rpow_nonneg h0 _) hβ.ge I S d hS le_rfl

/-- The space of a pattern, for a map `φ` of the multipliers. -/
def space (φ : ratios a → ratios b) (f : Row α a) : Submodule (ZMod q) (α → ZMod q) where
  carrier := {y | ∀ i, (f i = some none → y i = 0) ∧
    ∀ r g, f i = some (some (r,g)) → y i = (φ g : ZMod q) * y r}
  zero_mem' := fun i => ⟨fun _ => rfl,fun _ _ _ => by simp⟩
  add_mem' := by
    intro x y hx hy i
    refine ⟨fun h => ?_,fun r g h => ?_⟩
    · rw [Pi.add_apply,(hx i).1 h,(hy i).1 h,add_zero]
    · rw [Pi.add_apply,Pi.add_apply,(hx i).2 r g h,(hy i).2 r g h,mul_add]
  smul_mem' := by
    intro c x hx i
    refine ⟨fun h => ?_,fun r g h => ?_⟩
    · rw [Pi.smul_apply,(hx i).1 h,smul_zero]
    · rw [Pi.smul_apply,Pi.smul_apply,(hx i).2 r g h,smul_eq_mul,smul_eq_mul]
      ring

theorem mem_space {φ : ratios a → ratios b} (ref : SameProducts a b)
    (act : ∀ g : ratios a, ∀ i j, a i = (g:F) * a j ↔ b i = (φ g : ZMod q) * b j)
    (f : Row α a) (x : α → ι) :
    Sat f (fun i => a (x i)) ↔ (fun i => b (x i)) ∈ space φ f := by
  refine forall_congr' fun i => and_congr ?_ ?_
  · exact imp_congr_right fun _ => (ref.zero _).symm
  · exact forall_congr' fun r => forall_congr' fun g => imp_congr_right fun _ => act g _ _

theorem card_free (f : Row α a) : Fintype.card {i // f i = none} + #(marked f) = Fintype.card α := by
  rw [Fintype.card_subtype,marked,← card_univ]
  exact card_filter_add_card_filter_not (s := univ) (fun i => f i = none)

theorem space_dim (φ : ratios a → ratios b) {f : Row α a} (hf : Admissible univ f) :
    Module.finrank (ZMod q) (space φ f) + #(marked f) ≤ Fintype.card α := by
  let R : space φ f →ₗ[ZMod q] ({i // f i = none} → ZMod q) :=
    { toFun := fun y i => y.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective R := by
    intro x y h
    have hfree (i : α) (hi : f i = none) : x.val i = y.val i := congrFun h ⟨i,hi⟩
    apply Subtype.ext
    funext i
    rcases hi : f i with _ | _ | ⟨r,g⟩
    · exact hfree i hi
    · rw [(x.property i).1 hi,(y.property i).1 hi]
    · rw [(x.property i).2 r g hi,(y.property i).2 r g hi,hfree r (hf.2 i r g hi).2.2]
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi] at h
  have := card_free f
  omega

/-- The vector with value one at a free index. -/
def basisVector (φ : ratios a → ratios b) (f : Row α a) (r i : α) : ZMod q :=
  if i = r then 1 else (copies f r i).elim 0 (fun g => (φ g : ZMod q))

theorem basisVector_mem (φ : ratios a → ratios b) {f : Row α a} (hf : Admissible univ f)
    {r : α} (hr : f r = none) : basisVector φ f r ∈ space φ f := by
  intro i
  constructor
  · intro h
    have : i ≠ r := fun e => by rw [e,hr] at h; simp at h
    simp [basisVector,this,copies,h]
  · intro s g h
    have hi : i ≠ r := fun e => by rw [e,hr] at h; simp at h
    have hs : f s = none := (hf.2 i s g h).2.2
    by_cases e : s = r
    · subst e
      simp [basisVector,hi,copies_eq_some.mpr h]
    · have h1 : copies f r i = none := by simp [copies,h,e]
      have h2 : copies f r s = none := by simp [copies,hs]
      simp [basisVector,hi,e,h1,h2]

theorem ratio_ne_zero (g : ratios b) : (g : ZMod q) ≠ 0 :=
  fun h => excludes_zero b (h ▸ g.property)

/-- A pattern is determined by its space. -/
theorem space_injective {φ : ratios a → ratios b} (hφ : Function.Injective φ)
    {f f' : Row α a} (hf : Admissible univ f) (hf' : Admissible univ f')
    (hc : #(marked f) = #(marked f')) (hle : space φ f ≤ space φ f') : f = f' := by
  have hsub : marked f' ⊆ marked f := by
    intro i hi
    by_contra hn
    have hfree : f i = none := by simpa [mem_marked] using hn
    have h := hle (basisVector_mem φ hf hfree) i
    have h1 : basisVector φ f i i = 1 := by simp [basisVector]
    rcases e : f' i with _ | _ | ⟨r,g⟩
    · exact mem_marked.mp hi e
    · have := h.1 e
      rw [h1] at this
      exact one_ne_zero this
    · have h2 := h.2 r g e
      have hri := (hf'.2 i r g e).2.1
      have h3 : copies f i r = none := by
        rw [Option.eq_none_iff_forall_ne_some]
        intro g' hg
        exact lt_asymm hri (hf.2 r i g' (copies_eq_some.mp hg)).2.1
      rw [h1] at h2
      simp [basisVector,hri.ne,h3] at h2
  have hset := eq_of_subset_of_card_le hsub hc.le
  have hnone (i : α) : f i = none ↔ f' i = none := by
    have := Finset.ext_iff.mp hset i
    rw [mem_marked,mem_marked] at this
    exact not_iff_not.mp this.symm
  funext i
  rcases e' : f' i with _ | _ | ⟨r,g⟩
  · exact (hnone i).mpr e'
  · rcases e : f i with _ | _ | ⟨r,g⟩
    · exact absurd ((hnone i).mp e) (by simp [e'])
    · rfl
    · have hr := (hf.2 i r g e).2
      have h := (hle (basisVector_mem φ hf hr.2) i).1 e'
      simp [basisVector,hr.1.ne',copies_eq_some.mpr e,ratio_ne_zero] at h
  · have hr' := (hf'.2 i r g e').2
    have hr : f r = none := (hnone r).mpr hr'.2
    have h := (hle (basisVector_mem φ hf hr) i).2 r g e'
    have h1 : basisVector φ f r r = 1 := by simp [basisVector]
    rw [h1,mul_one] at h
    simp only [basisVector,hr'.1.ne',ite_false] at h
    rcases hc : copies f r i with _ | g₀
    · rw [hc] at h
      exact absurd h.symm (ratio_ne_zero _)
    · rw [hc] at h
      have : g₀ = g := hφ (Subtype.ext h)
      rw [← this]
      exact copies_eq_some.mp hc

theorem two_spaces_dim {φ : ratios a → ratios b} (hφ : Function.Injective φ)
    {f f' : Row α a} (hf : f ∈ patterns univ k) (hf' : f' ∈ patterns univ k) (hne : f ≠ f') :
    Module.finrank (ZMod q) ↥(space φ f ⊓ space φ f') + (k+1) ≤ Fintype.card α := by
  obtain ⟨hf,hc⟩ := mem_patterns.mp hf
  obtain ⟨hf',hc'⟩ := mem_patterns.mp hf'
  have hlt : space φ f ⊓ space φ f' < space φ f := by
    refine lt_of_le_of_ne inf_le_left fun h => hne ?_
    exact space_injective hφ hf hf' (hc.trans hc'.symm) (inf_eq_left.mp h)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := space_dim φ hf
  omega

variable (ref : SameProducts a b)
include ref

theorem colMass_le (hp : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hb : Function.Injective b)
    {f : Row α a} (hf : f ∈ patterns univ k) : colMass a w f ≤ Exact.base a w k := by
  obtain ⟨φ,_,act⟩ := ref.transfer
  obtain ⟨hf,hc⟩ := mem_patterns.mp hf
  have h := space_mass (b := b) hp hs hb (space φ f) (hc ▸ space_dim φ hf)
  rw [ref.eq_base] at h
  simpa only [colMass,mem_space ref act] using h

theorem pairMass_le (hp : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hb : Function.Injective b)
    {f f' : Row α a} (hf : f ∈ patterns univ k) (hf' : f' ∈ patterns univ k) (hne : f ≠ f') :
    (∑ x : α → ι, if Sat f (fun i => a (x i)) ∧ Sat f' (fun i => a (x i)) then ∏ i, w (x i) else 0) ≤
      Exact.base a w (k+1) := by
  obtain ⟨φ,hφ,act⟩ := ref.transfer
  have h := space_mass (b := b) hp hs hb _ (two_spaces_dim hφ hf hf' hne)
  rw [ref.eq_base] at h
  simpa only [mem_space ref act,Submodule.mem_inf] using h

end JSS.Proper
