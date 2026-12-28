module

public import Review.CubeSectionProof.Section127
public import Mathlib.Order.SymmDiff

@[expose] public section
/-!
# Sections from tests, affine sections as linear sections, and two examples
-/
noncomputable section
namespace CubeSections
open Finset Module
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

/-- Every finite system of tests is a section. -/
lemma realize (a : J → I → ℝ) (b : J → ℝ) : ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ))
    (o : Fin n → ℝ), finrank ℝ V = Fintype.card I ∧ (b = 0 → o = 0) ∧
    #(solutions univ a b) = {x : Fin n → ℝ | x - o ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard := by
  let e := Fintype.equivFin (I ⊕ J)
  let f : I ⊕ J → (I → ℝ) →ₗ[ℝ] ℝ := Sum.elim (fun i => LinearMap.proj i)
    (fun j => ∑ i, a j i • LinearMap.proj i)
  let T : (I → ℝ) →ₗ[ℝ] (Fin (Fintype.card (I ⊕ J)) → ℝ) := LinearMap.pi fun i => f (e.symm i)
  let o : Fin (Fintype.card (I ⊕ J)) → ℝ := fun i => Sum.elim (fun _ => 0) b (e.symm i)
  have input (x : I → ℝ) (i : I) : T x (e (.inl i)) = x i := by simp [T,f]
  have output (x : I → ℝ) (j : J) : T x (e (.inr j)) = ∑ i, a j i*x i := by
    simp [T,f,LinearMap.sum_apply]
  have hi (i : I) : o (e (.inl i)) = 0 := by simp [o]
  have ho (j : J) : o (e (.inr j)) = b j := by simp [o]
  have inj : Function.Injective T := by
    intro x y h
    exact funext fun i => by rw [← input x i,← input y i,h]
  have value (x : Finset I) (j : J) : ∑ i, a j i*vector x i = ∑ i ∈ x, a j i := by
    simp [vector]
  refine ⟨_,T.range,o,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj,finrank_pi]
  · rintro rfl
    ext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i
    · exact hi _
    · exact ho _
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun x _ => o + T (vector x))
  · intro x hx
    refine ⟨by simp,fun i => ?_⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    rcases i with i|j
    · rw [Pi.add_apply,hi,input,zero_add]
      by_cases h : i ∈ x <;> simp [vector,h]
    · rw [Pi.add_apply,ho,output,value]
      exact (mem_solutions.mp hx).2 j
  · intro x y _ _ h
    exact vector_inj (inj (add_left_cancel h))
  · rintro z ⟨⟨x,hx⟩,hz⟩
    have eq : z = o + T x := by rw [hx]; abel
    subst eq
    let y := univ.filter fun i => x i = 1
    have hy : vector y = x := by
      ext i
      have := hz (e (.inl i))
      rw [Pi.add_apply,hi,input,zero_add] at this
      rcases this with h|h <;> simp [vector,y,h]
    refine ⟨y,mem_solutions.mpr ⟨subset_univ _,fun j => ?_⟩,by rw [hy]⟩
    have := hz (e (.inr j))
    rwa [Pi.add_apply,ho,output,← hy,value] at this

theorem of_tests (a : J → I → ℝ) : #(solutions univ a 0) ∈ linearSizes (Fintype.card I) := by
  obtain ⟨n,V,o,h,ho,eq⟩ := realize a 0
  refine ⟨n,V,h,?_⟩
  rw [eq,ho rfl]
  simp

theorem of_affine (a : J → I → ℝ) (b : J → ℝ) : #(solutions univ a b) ∈ sizes (Fintype.card I) := by
  obtain ⟨n,V,o,h,_,eq⟩ := realize a b
  exact ⟨n,V,o,h,eq⟩

/-- Reversing coordinates moves a point of the section to the origin. -/
theorem linear_of_pos {k q : ℕ} (h : q ∈ sizes k) (hq : 0 < q) : q ∈ linearSizes k := by
  obtain ⟨n,V,o,hV,rfl⟩ := h
  obtain ⟨I,_,coord,e,he,hI⟩ := project V
  obtain ⟨a,b,eq⟩ := coordinates V o coord e he
  change 0 < (sectionPoints V o).ncard at hq
  rw [eq] at hq ⊢
  obtain ⟨w,hw⟩ := card_pos.mp hq
  have hw := (mem_solutions.mp hw).2
  let v (j : Fin n) := b j + ∑ i ∈ w, a j i
  let s (i : I) : ℝ := if i ∈ w then -1 else 1
  let a' (j : Fin n) (i : I) := (1-2*v j)*(s i*a j i)
  have sum (j : Fin n) (x : Finset I) :
      b j + ∑ i ∈ symmDiff x w, a j i = v j + ∑ i ∈ x, s i*a j i := by
    have h1 : ∑ i ∈ symmDiff x w, a j i = ∑ i, if i ∈ symmDiff x w then a j i else 0 := by
      rw [sum_ite_mem,univ_inter]
    have h2 : ∑ i ∈ w, a j i = ∑ i, if i ∈ w then a j i else 0 := by
      rw [sum_ite_mem,univ_inter]
    have h3 : ∑ i ∈ x, s i*a j i = ∑ i, if i ∈ x then s i*a j i else 0 := by
      rw [sum_ite_mem,univ_inter]
    unfold v
    rw [h1,h2,h3,add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases p : i ∈ x <;> by_cases q : i ∈ w <;> simp [mem_symmDiff,s,p,q]
  have test (j : Fin n) (x : Finset I) : bit (0 + ∑ i ∈ x, a' j i) ↔
      bit (b j + ∑ i ∈ symmDiff x w, a j i) := by
    rw [sum,zero_add]
    unfold a'
    rw [← mul_sum]
    have hv : bit (v j) := hw j
    unfold bit at hv ⊢
    rcases hv with h|h <;> rw [h]
    · norm_num
    · constructor <;> rintro (h|h)
      · right; linarith
      · left; linarith
      · right; linarith
      · left; linarith
  have card : #(solutions univ a b) = #(solutions univ a' 0) := by
    refine card_bij' (fun x _ => symmDiff x w) (fun x _ => symmDiff x w) ?_ ?_ ?_ ?_
    · intro x hx
      refine mem_solutions.mpr ⟨subset_univ _,fun j => (test j _).mpr ?_⟩
      rw [symmDiff_symmDiff_cancel_right]
      exact (mem_solutions.mp hx).2 j
    · intro x hx
      exact mem_solutions.mpr ⟨subset_univ _,fun j => (test j x).mp ((mem_solutions.mp hx).2 j)⟩
    · intro x _; exact symmDiff_symmDiff_cancel_right ..
    · intro x _; exact symmDiff_symmDiff_cancel_right ..
  rw [card,← hV,← hI]
  exact of_tests a'

lemma linear_pos {k q : ℕ} (h : q ∈ linearSizes k) : 0 < q := by
  obtain ⟨n,V,_,rfl⟩ := h
  apply (Set.ncard_pos _).mpr
  · exact ⟨0,V.zero_mem,fun _ => .inl rfl⟩
  · exact (Set.Finite.pi' fun _ => Set.toFinite ({0,1} : Set ℝ)).subset
      fun x hx i => hx.2 i

/-- Affine and linear sections have the same positive sizes. -/
theorem affine_linear (k : ℕ) : sizes k \ {0} = linearSizes k := by
  ext q
  constructor
  · rintro ⟨h,h0⟩
    exact linear_of_pos h (Nat.pos_of_ne_zero h0)
  · exact fun h => ⟨linear_subset k h,(linear_pos h).ne'⟩

section Split
variable {I' : Type} [Fintype I']

lemma count_sum (P : Finset (I ⊕ I') → Prop) :
    #(univ.filter P) = ∑ x : Finset I, #(univ.filter fun y : Finset I' => P (x.disjSum y)) := by
  rw [← card_sigma]
  refine card_bij' (fun s _ => ⟨s.toLeft,s.toRight⟩) (fun p _ => p.1.disjSum p.2) ?_ ?_ ?_ ?_
  · intro s hs
    simpa [toLeft_disjSum_toRight] using hs
  · intro p hp
    simpa using hp
  · intro s _
    exact toLeft_disjSum_toRight
  · intro p _
    simp

omit [Fintype J] in
lemma solutions_filter (a : J → I → ℝ) (b : J → ℝ) :
    solutions univ a b = univ.filter fun x => accepts a b x := by
  ext x
  simp [mem_solutions]

/-- Coordinates without a test double the size. -/
theorem pad {k q : ℕ} (h : q ∈ linearSizes k) (m : ℕ) : q*2^m ∈ linearSizes (k+m) := by
  have pos := linear_pos h
  obtain ⟨n,V,o,hV,rfl⟩ := linear_subset k h
  obtain ⟨I,_,coord,e,he,hI⟩ := project V
  obtain ⟨a,b,eq⟩ := coordinates V o coord e he
  apply linear_of_pos _ (Nat.mul_pos pos (Nat.two_pow_pos m))
  change (sectionPoints V o).ncard*2^m ∈ _
  have := of_affine (I := I ⊕ Fin m) (fun j => Sum.elim (a j) 0) b
  rw [Fintype.card_sum,Fintype.card_fin,hI,hV] at this
  convert this using 1
  rw [eq,solutions_filter,solutions_filter,count_sum,card_filter,sum_mul]
  apply sum_congr rfl
  intro x _
  have : ∀ y : Finset (Fin m), accepts (fun j => Sum.elim (a j) 0) b (x.disjSum y) ↔
      accepts a b x := by
    intro y
    simp [accepts,sum_disjSum]
  simp only [this]
  split <;> simp [*]

end Split

/-- The exceptional size above one half. -/
theorem thirty_five_section (m : ℕ) : 35*2^m ∈ linearSizes (6+m) := by
  apply pad
  let c : Fin 6 → ℤ := ![1,1,1,-1,-1,-1]
  have h := of_tests (I := Fin 6) (J := Unit) fun _ i => (c i : ℝ)
  have e : #(solutions univ (fun (_ : Unit) i => (c i : ℝ)) 0) =
      #(univ.filter fun x : Finset (Fin 6) => ∑ i ∈ x, c i = 0 ∨ ∑ i ∈ x, c i = 1) := by
    rw [solutions_filter]
    congr 1
    apply filter_congr
    intro x _
    simp only [accepts,bit,Pi.zero_apply,zero_add,forall_const]
    norm_cast
  rw [e,Fintype.card_fin] at h
  convert h using 1
  symm
  convert_to #(univ.filter fun x : Finset (Fin 6) => ∑ i ∈ x, c i = 0 ∨ ∑ i ∈ x, c i = 1) = 35
  decide +kernel

/-- The linear family that graphs miss above one quarter. -/
theorem five_section (f e : ℕ) : 5*2^(f+1+e+1) + 15*2^e ∈ linearSizes (5+(f+1)+e) := by
  rw [show 5*2^(f+1+e+1) + 15*2^e = (10*2^(f+1)+15)*2^e by ring]
  apply pad
  let c : Fin 5 → ℤ := ![1,1,1,-1,-1]
  have h := of_tests (I := Fin 5 ⊕ Fin (f+1)) (J := Fin (f+1)) fun j =>
    Sum.elim (fun i => -(c i : ℝ)) (fun i => if i = j then 1 else 0)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  convert h using 1
  rw [solutions_filter,count_sum]
  have each (x : Finset (Fin 5)) : #(univ.filter fun y : Finset (Fin (f+1)) =>
      accepts (fun j => Sum.elim (fun i => -(c i : ℝ)) (fun i => if i = j then 1 else 0)) 0
        (x.disjSum y)) =
      (if ∑ i ∈ x, c i = 0 then 2^(f+1) else 0) +
        (if ∑ i ∈ x, c i = 1 ∨ ∑ i ∈ x, c i = -1 then 1 else 0) := by
    set u := ∑ i ∈ x, c i with hu
    have ok (y : Finset (Fin (f+1))) :
        accepts (fun j => Sum.elim (fun i => -(c i : ℝ)) (fun i => if i = j then 1 else 0)) 0
          (x.disjSum y) ↔ ∀ j, (if j ∈ y then 1 else 0) = u ∨ (if j ∈ y then 1 else 0) = u+1 := by
      unfold accepts
      apply forall_congr'
      intro j
      rw [sum_disjSum]
      simp only [Sum.elim_inl,Sum.elim_inr,sum_ite_eq',sum_neg_distrib,Pi.zero_apply,zero_add,bit]
      rw [← Int.cast_sum,← hu]
      split
      · constructor <;> rintro (h|h)
        · left; have : (u:ℝ) = (1:ℤ) := by push_cast; linarith
          exact (Int.cast_injective this).symm
        · right; have : (u:ℝ) = (0:ℤ) := by push_cast; linarith
          rw [Int.cast_injective this]; rfl
        · left; rw [← h]; norm_num
        · right; have : u = 0 := by omega
          rw [this]; norm_num
      · constructor <;> rintro (h|h)
        · left; have : (u:ℝ) = (0:ℤ) := by push_cast; linarith
          exact (Int.cast_injective this).symm
        · right; have : (u:ℝ) = (-1:ℤ) := by push_cast; linarith
          rw [Int.cast_injective this]; rfl
        · left; rw [← h]; norm_num
        · right; have : u = -1 := by omega
          rw [this]; norm_num
    simp only [ok]
    by_cases h0 : u = 0
    · rw [h0,filter_true_of_mem]
      · simp
      · intro y _ j; split <;> simp
    by_cases h1 : u = 1
    · rw [h1]
      have : (univ.filter fun y : Finset (Fin (f+1)) =>
          ∀ j, (if j ∈ y then 1 else 0) = (1:ℤ) ∨ (if j ∈ y then 1 else 0) = (1:ℤ)+1) = {univ} := by
        ext y
        simp only [mem_filter,mem_univ,true_and,mem_singleton,eq_univ_iff_forall]
        refine forall_congr' fun j => ?_
        by_cases hj : j ∈ y <;> simp [hj]
      rw [this]
      simp
    by_cases h2 : u = -1
    · rw [h2]
      have : (univ.filter fun y : Finset (Fin (f+1)) =>
          ∀ j, (if j ∈ y then 1 else 0) = (-1:ℤ) ∨ (if j ∈ y then 1 else 0) = (-1:ℤ)+1) = {∅} := by
        ext y
        simp only [mem_filter,mem_univ,true_and,mem_singleton,eq_empty_iff_forall_notMem]
        refine forall_congr' fun j => ?_
        by_cases hj : j ∈ y <;> simp [hj]
      rw [this]
      simp
    rw [ite_eq_right h0,ite_eq_right (by tauto),filter_false_of_mem]
    · simp
    intro y _ h
    have := h 0
    split at this <;> omega
  rw [sum_congr rfl fun x _ => each x,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const]
  have a : #(univ.filter fun x : Finset (Fin 5) => ∑ i ∈ x, c i = 0) = 10 := by decide +kernel
  have b : #(univ.filter fun x : Finset (Fin 5) => ∑ i ∈ x, c i = 1 ∨ ∑ i ∈ x, c i = -1) = 15 := by
    decide +kernel
  rw [a,b]
  simp

end CubeSections
