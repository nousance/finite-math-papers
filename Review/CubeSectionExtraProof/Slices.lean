module

public import Review.CubeSectionExtraProof.Fibres
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
# Affine sections as sign spaces, and slices by differences of coordinates
-/
noncomputable section
namespace CubeSections.Signs
open Finset Module
open scoped Classical

variable {n : ℕ}

private def homog (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ) :
    V × ℝ →ₗ[ℝ] (Fin (n+1) → ℝ) :=
  LinearMap.pi fun i => Fin.cases (LinearMap.snd ℝ V ℝ)
    (fun j => (2:ℝ) • ((LinearMap.proj j).comp (V.subtype.comp (LinearMap.fst ℝ V ℝ))) +
      (2*o j-1) • LinearMap.snd ℝ V ℝ) i

private lemma homog_zero (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ) (p : V × ℝ) :
    homog V o p 0 = p.2 := by simp [homog]

private lemma homog_succ (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ) (p : V × ℝ) (j : Fin n) :
    homog V o p j.succ = 2*p.1.val j + (2*o j-1)*p.2 := by simp [homog]

lemma neg_points {W : Submodule ℝ (Fin n → ℝ)} {u : Fin n → ℝ} (h : u ∈ points W 0) :
    -u ∈ points W 0 := by
  refine ⟨?_,fun i => (h.2 i).neg⟩
  have := h.1
  rw [sub_zero] at this ⊢
  exact W.neg_mem this

/-- The cone over a `k`-dimensional section has dimension `k+1` and twice as many sign vectors. -/
theorem homogenize {k q : ℕ} (h : q ∈ sizes k) :
    ∃ (n : ℕ) (U : Submodule ℝ (Fin n → ℝ)), finrank ℝ U = k+1 ∧ (points U 0).ncard = 2*q := by
  obtain ⟨n,V,o,hV,rfl⟩ := h
  let U := (homog V o).range
  have inj : Function.Injective (homog V o) := by
    rintro ⟨v,s⟩ ⟨w,t⟩ h
    have h0 := congrFun h 0
    rw [homog_zero,homog_zero] at h0
    simp only at h0
    subst h0
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) rfl
    have := congrFun h j.succ
    rw [homog_succ,homog_succ] at this
    simp only at this ⊢
    linarith
  refine ⟨n+1,U,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj,finrank_prod,hV,finrank_self]
  let A := {u ∈ points U 0 | u 0 = 1}
  let B := {u ∈ points U 0 | u 0 = -1}
  have fA : A.Finite := (finite_points U 0).subset fun _ h => h.1
  have fB : B.Finite := (finite_points U 0).subset fun _ h => h.1
  have un : points U 0 = A ∪ B := by
    ext u
    constructor
    · intro h
      exact (h.2 0).imp (fun k => ⟨h,k⟩) (fun k => ⟨h,k⟩)
    · rintro (h|h) <;> exact h.1
  have d : Disjoint A B := by
    rw [Set.disjoint_left]
    intro u h k
    have := h.2.symm.trans k.2
    norm_num at this
  have eq : B.ncard = A.ncard := by
    apply Set.ncard_congr (fun u _ => -u)
    · intro u h
      exact ⟨neg_points h.1,by simp [h.2]⟩
    · exact fun _ _ _ _ h => neg_injective h
    · intro u h
      exact ⟨-u,⟨neg_points h.1,by simp [h.2]⟩,by simp⟩
  have main : A.ncard = (sectionPoints V o).ncard := by
    symm
    apply Set.ncard_congr (fun x _ => (Fin.cons 1 (fun j => 2*x j-1) : Fin (n+1) → ℝ))
    · rintro x ⟨hx,hb⟩
      refine ⟨⟨?_,?_⟩,by simp⟩
      · rw [sub_zero]
        refine ⟨(⟨x-o,hx⟩,1),funext fun i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [homog_zero]; simp
        · rw [homog_succ]; simp; ring
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Sign]
        · simp only [Fin.cons_succ]
          rcases hb j with h|h <;> rw [h] <;> norm_num [Sign]
    · intro x y _ _ h
      ext j
      have := congrFun h j.succ
      simp only [Fin.cons_succ] at this
      linarith
    · rintro u ⟨⟨hu,hs⟩,h0⟩
      rw [sub_zero] at hu
      obtain ⟨⟨v,t⟩,rfl⟩ := hu
      rw [homog_zero] at h0
      simp only at h0
      subst h0
      refine ⟨v.val+o,⟨by simp,fun j => ?_⟩,?_⟩
      · have := hs j.succ
        rw [homog_succ] at this
        simp only [Pi.add_apply]
        rcases this with h|h
        · right; simp only at h; linarith
        · left; simp only at h; linarith
      · ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [homog_zero]; simp
        · rw [homog_succ]; simp; ring
  rw [un,Set.ncard_union_eq d fA fB,eq,main,two_mul]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Sign vectors of `U` with a given value of `L`. -/
def slice (U : Submodule ℝ (Fin n → ℝ)) (L : (Fin n → ℝ) →ₗ[ℝ] E) (d : E) : Set (Fin n → ℝ) :=
  {u ∈ points U 0 | L u = d}

lemma slice_finite (U : Submodule ℝ (Fin n → ℝ)) (L : (Fin n → ℝ) →ₗ[ℝ] E) (d : E) :
    (slice U L d).Finite := (finite_points U 0).subset fun _ h => h.1

lemma slice_neg (U : Submodule ℝ (Fin n → ℝ)) (L : (Fin n → ℝ) →ₗ[ℝ] E) (d : E) :
    (slice U L (-d)).ncard = (slice U L d).ncard := by
  apply Set.ncard_congr (fun u _ => -u)
  · intro u h
    exact ⟨neg_points h.1,by rw [map_neg,h.2,neg_neg]⟩
  · exact fun _ _ _ _ h => neg_injective h
  · intro u h
    exact ⟨-u,⟨neg_points h.1,by rw [map_neg,h.2]⟩,by simp⟩

lemma slice_eq {U : Submodule ℝ (Fin n → ℝ)} {L : (Fin n → ℝ) →ₗ[ℝ] E} {d : E} {v : Fin n → ℝ}
    (hv : v ∈ slice U L d) : slice U L d = points (U ⊓ LinearMap.ker L) v := by
  obtain ⟨⟨hv,_⟩,hd⟩ := hv
  rw [sub_zero] at hv
  ext u
  simp only [slice,points,Set.mem_ofPred_eq,sub_zero,Submodule.mem_inf,
    LinearMap.mem_ker,map_sub,sub_eq_zero]
  constructor
  · rintro ⟨⟨hu,hs⟩,h⟩
    exact ⟨⟨U.sub_mem hu hv,h.trans hd.symm⟩,hs⟩
  · rintro ⟨⟨hu,h⟩,hs⟩
    exact ⟨⟨by simpa using U.add_mem hu hv,hs⟩,h.trans hd⟩

lemma slice_zero (U : Submodule ℝ (Fin n → ℝ)) (L : (Fin n → ℝ) →ₗ[ℝ] E) :
    slice U L 0 = points (U ⊓ LinearMap.ker L) 0 := by
  ext u
  simp only [slice,points,Set.mem_ofPred_eq,sub_zero,Submodule.mem_inf,
    LinearMap.mem_ker]
  tauto

lemma slice_sum (U : Submodule ℝ (Fin n → ℝ)) (L : (Fin n → ℝ) →ₗ[ℝ] E) (D : Finset E)
    (h : ∀ u ∈ points U 0, L u ∈ D) : (points U 0).ncard = ∑ d ∈ D, (slice U L d).ncard := by
  let P := (finite_points U 0).toFinset
  have hP : (points U 0).ncard = #P := Set.ncard_eq_toFinset_card _ _
  rw [hP,card_eq_sum_card_fiberwise (f := L) (t := D)
    (fun u hu => h u ((finite_points U 0).mem_toFinset.mp hu))]
  refine sum_congr rfl fun d _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [slice]

/-- The difference of two coordinates, up to the sign of the second. -/
def tie (a b : Fin n) (e : ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a - e • LinearMap.proj b

@[simp] lemma tie_apply (a b : Fin n) (e : ℝ) (u : Fin n → ℝ) : tie a b e u = u a - e*u b := by
  simp [tie]

lemma tie_values {a b : Fin n} {e : ℝ} (he : Sign e) {u : Fin n → ℝ} (hu : ∀ i, Sign (u i)) :
    tie a b e u = 0 ∨ tie a b e u = 2 ∨ tie a b e u = -2 := by
  rw [tie_apply]
  rcases hu a with h|h <;> rcases (he.mul (hu b)) with k|k <;> rw [h,k] <;> norm_num

/-- One cut: the hyperplane, and one coset counted twice. -/
theorem one_cut (U : Submodule ℝ (Fin n → ℝ)) (a b : Fin n) {e : ℝ} (he : Sign e) :
    (points U 0).ncard = (points (U ⊓ LinearMap.ker (tie a b e)) 0).ncard +
      2*(slice U (tie a b e) 2).ncard := by
  rw [slice_sum U (tie a b e) {0,2,-2} (fun u hu => by
    rcases tie_values (a := a) (b := b) he hu.2 with h|h|h <;> simp [h]),
    sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton,slice_zero,slice_neg]
  ring

/-- Two cuts: the plane of codimension two, and four cosets counted twice. -/
theorem two_cuts (U : Submodule ℝ (Fin n → ℝ)) (L M : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ u ∈ points U 0, L u = 0 ∨ L u = 2 ∨ L u = -2)
    (hM : ∀ u ∈ points U 0, M u = 0 ∨ M u = 2 ∨ M u = -2) :
    (points U 0).ncard = (points (U ⊓ LinearMap.ker (L.prod M)) 0).ncard +
      2*((slice U (L.prod M) (2,0)).ncard + (slice U (L.prod M) (0,2)).ncard +
        (slice U (L.prod M) (2,2)).ncard + (slice U (L.prod M) (2,-2)).ncard) := by
  rw [slice_sum U (L.prod M)
    {(0,0),(2,0),-(2,0),(0,2),-(0,2),(2,2),-(2,2),(2,-2),-(2,-2)} (fun u hu => by
      rcases hL u hu with h|h|h <;> rcases hM u hu with k|k|k <;> simp [h,k])]
  have ne : (2:ℝ) ≠ -2 := by norm_num
  repeat rw [sum_insert (by simp [ne,ne.symm])]
  rw [sum_singleton,slice_neg,slice_neg,slice_neg,slice_neg,← slice_zero]
  change (slice U (L.prod M) 0).ncard + _ = _
  ring

namespace Chart
variable {W : Submodule ℝ (Fin n → ℝ)} {c : Chart W} {S : Finset c.I} {v₁ v₂ v₃ v₄ : Fin n → ℝ}

lemma At.gap {j : Fin n} {i : c.I} {e : ℝ} (h : c.At j i e) {u v : Fin n → ℝ} (hw : u - v ∈ W) :
    u j - e*u (c.coord i) = v j - e*v (c.coord i) := by
  have := h.on hw
  simp only [Pi.sub_apply] at this
  linarith

/-- A tied set that is forced at a combination of two cosets is forced at one of them. -/
theorem Fo_triangle (p q : ℝ) (h : v₁ - (p • v₂ + q • v₃) ∈ W) :
    #(c.Fo S v₁) ≤ #(c.Fo S v₂) + #(c.Fo S v₃) := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨_,hi,j,e,hj,hn⟩ := mem_filter.mp hi
  by_contra hh
  rw [mem_union,not_or] at hh
  have two : v₂ j = e*v₂ (c.coord i) := by
    by_contra k
    exact hh.1 (mem_filter.mpr ⟨mem_univ _,hi,j,e,hj,k⟩)
  have three : v₃ j = e*v₃ (c.coord i) := by
    by_contra k
    exact hh.2 (mem_filter.mpr ⟨mem_univ _,hi,j,e,hj,k⟩)
  apply hn
  have := hj.gap h
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,two,three] at this
  linarith

private lemma gap_values {j : Fin n} {i : c.I} {e : ℝ} (h : c.At j i e) {v : Fin n → ℝ}
    (hv : ∀ i, Sign (v i)) : v j - e*v (c.coord i) = 0 ∨ v j - e*v (c.coord i) = 2 ∨
      v j - e*v (c.coord i) = -2 := by
  simpa using tie_values (a := j) (b := c.coord i) h.1 hv

/-- If all four cosets occur, no tied set is forced at both of the first two. -/
theorem Fo_four (h₁ : ∀ i, Sign (v₁ i)) (h₂ : ∀ i, Sign (v₂ i)) (h₃ : ∀ i, Sign (v₃ i))
    (h₄ : ∀ i, Sign (v₄ i)) (h : v₃ - (v₁ + v₂) ∈ W) (k : v₄ - (v₁ - v₂) ∈ W) :
    #(c.Fo S v₃) = #(c.Fo S v₁) + #(c.Fo S v₂) ∧ #(c.Fo S v₄) = #(c.Fo S v₁) + #(c.Fo S v₂) := by
  have add {j i e} (hj : c.At j i e) : v₃ j - e*v₃ (c.coord i) =
      (v₁ j - e*v₁ (c.coord i)) + (v₂ j - e*v₂ (c.coord i)) := by
    have := hj.gap h
    simp only [Pi.add_apply] at this
    linarith
  have sub {j i e} (hj : c.At j i e) : v₄ j - e*v₄ (c.coord i) =
      (v₁ j - e*v₁ (c.coord i)) - (v₂ j - e*v₂ (c.coord i)) := by
    have := hj.gap k
    simp only [Pi.sub_apply] at this
    linarith
  have one {j i e} (hj : c.At j i e) :
      v₁ j - e*v₁ (c.coord i) = 0 ∨ v₂ j - e*v₂ (c.coord i) = 0 := by
    have a := add hj
    have b := sub hj
    rcases gap_values hj h₁ with p|p|p <;> rcases gap_values hj h₂ with q|q|q <;>
      rw [p,q] at a b <;>
      first
        | exact .inl p
        | exact .inr q
        | (rcases gap_values hj h₃ with r|r|r <;> rcases gap_values hj h₄ with s|s|s <;> linarith)
  have disj : Disjoint (c.Fo S v₁) (c.Fo S v₂) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨_,_,j,e,hj,hn⟩ := mem_filter.mp hi
    obtain ⟨_,_,l,f,hl,hm⟩ := mem_filter.mp hi'
    have a := (one hj).resolve_left fun h => hn (by linarith)
    have b := (one hl).resolve_right fun h => hm (by linarith)
    have a₁ := (gap_values hj h₁).resolve_left fun h => hn (by linarith)
    have b₁ := (gap_values hl h₂).resolve_left fun h => hm (by linarith)
    have r := add hj
    have s := add hl
    have t := sub hj
    have u := sub hl
    have tv {v : Fin n → ℝ} (hv : ∀ i, Sign (v i)) := tie_values (a := j) (b := l)
      (hj.1.mul hl.1) hv
    have e3 := tv h₃
    have e4 := tv h₄
    simp only [tie_apply] at e3 e4
    have ff := hl.1.sq
    have x3 : v₃ j - e*f*v₃ l = (v₃ j - e*v₃ (c.coord i)) - e*f*(v₃ l - f*v₃ (c.coord i)) := by
      linear_combination (-e*v₃ (c.coord i))*ff
    have x4 : v₄ j - e*f*v₄ l = (v₄ j - e*v₄ (c.coord i)) - e*f*(v₄ l - f*v₄ (c.coord i)) := by
      linear_combination (-e*v₄ (c.coord i))*ff
    rw [x3,r,s,a,b] at e3
    rw [x4,t,u,a,b] at e4
    rcases hj.1.mul hl.1 with z|z <;> rw [z] at e3 e4 <;>
      rcases a₁ with a₁|a₁ <;> rcases b₁ with b₁|b₁ <;> rw [a₁,b₁] at e3 e4 <;>
      first | (norm_num at e3; done) | norm_num at e4
  have eq₃ : c.Fo S v₃ = c.Fo S v₁ ∪ c.Fo S v₂ := by
    ext i
    rw [mem_union]
    simp only [Fo,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hi,j,e,hj,hn⟩
      have a := add hj
      rcases one hj with z|z <;> rw [z] at a
      · exact .inr ⟨hi,j,e,hj,fun h => hn (by linarith)⟩
      · exact .inl ⟨hi,j,e,hj,fun h => hn (by linarith)⟩
    · rintro (⟨hi,j,e,hj,hn⟩|⟨hi,j,e,hj,hn⟩)
      · have a := add hj
        have z := (one hj).resolve_left fun h => hn (by linarith)
        exact ⟨hi,j,e,hj,fun h => hn (by linarith)⟩
      · have a := add hj
        have z := (one hj).resolve_right fun h => hn (by linarith)
        exact ⟨hi,j,e,hj,fun h => hn (by linarith)⟩
  have eq₄ : c.Fo S v₄ = c.Fo S v₁ ∪ c.Fo S v₂ := by
    ext i
    rw [mem_union]
    simp only [Fo,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hi,j,e,hj,hn⟩
      have a := sub hj
      rcases one hj with z|z <;> rw [z] at a
      · exact .inr ⟨hi,j,e,hj,fun h => hn (by linarith)⟩
      · exact .inl ⟨hi,j,e,hj,fun h => hn (by linarith)⟩
    · rintro (⟨hi,j,e,hj,hn⟩|⟨hi,j,e,hj,hn⟩)
      · have a := sub hj
        have z := (one hj).resolve_left fun h => hn (by linarith)
        exact ⟨hi,j,e,hj,fun h => hn (by linarith)⟩
      · have a := sub hj
        have z := (one hj).resolve_right fun h => hn (by linarith)
        exact ⟨hi,j,e,hj,fun h => hn (by linarith)⟩
  rw [eq₃,eq₄,card_union_of_disjoint disj]
  exact ⟨rfl,rfl⟩

lemma Fo_le (c : Chart W) (S : Finset c.I) (v : Fin n → ℝ) :
    #(c.Fo S v) ≤ finrank ℝ W - #S := by
  rw [← c.card,← card_univ,← card_sdiff_of_subset (subset_univ S)]
  exact card_le_card fun i hi => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩

end Chart
end CubeSections.Signs
