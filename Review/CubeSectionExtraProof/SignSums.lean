module

public import Review.CubeSectionProof.FixedUpper

@[expose] public section
/-!
# How often a signed sum of random signs is plus or minus one
-/
noncomputable section
namespace CubeSections.Signs
open Finset
open scoped Classical

def Sign (t : ℝ) : Prop := t = 1 ∨ t = -1

lemma Sign.neg {t : ℝ} (h : Sign t) : Sign (-t) := by
  rcases h with rfl|rfl <;> simp [Sign]

lemma sign_neg {t : ℝ} : Sign (-t) ↔ Sign t := ⟨fun h => by simpa using h.neg,Sign.neg⟩

lemma Sign.sq {t : ℝ} (h : Sign t) : t*t = 1 := by rcases h with rfl|rfl <;> norm_num

lemma Sign.mul {t u : ℝ} (h : Sign t) (k : Sign u) : Sign (t*u) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> norm_num [Sign]

lemma Sign.cases {t u : ℝ} (h : Sign t) (k : Sign u) : t = u ∨ t = -u := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> norm_num

lemma Sign.ne_zero {t : ℝ} (h : Sign t) : t ≠ 0 := by rcases h with rfl|rfl <;> norm_num

lemma sign_bit {t : ℝ} : bit ((t+1)/2) ↔ Sign t := by
  unfold bit Sign
  constructor
  · rintro (h|h)
    · right; linarith
    · left; linarith
  · rintro (rfl|rfl) <;> norm_num

variable {I : Type*}

/-- The sign vector with ones exactly on `x`. -/
def sgn (x : Finset I) (i : I) : ℝ := if i ∈ x then 1 else -1

lemma sgn_sign (x : Finset I) (i : I) : Sign (sgn x i) := by
  unfold sgn; split <;> simp [Sign]

def flip (i : I) (x : Finset I) : Finset I := symmDiff x {i}

lemma flip_flip (i : I) (x : Finset I) : flip i (flip i x) = x := by simp [flip]

lemma flip_inj (i : I) : Function.Injective (flip i) :=
  fun x y h => by rw [← flip_flip i x,h,flip_flip]

lemma sgn_symm (x T : Finset I) (i : I) :
    sgn (symmDiff x T) i = if i ∈ T then -sgn x i else sgn x i := by
  unfold sgn
  by_cases h : i ∈ x <;> by_cases k : i ∈ T <;> simp [mem_symmDiff,h,k]

lemma sgn_flip (i l : I) (x : Finset I) : sgn (flip i x) l = if l = i then -sgn x l else sgn x l := by
  rw [flip,sgn_symm]; simp

variable [Fintype I]

/-- The value of the linear form `c` at a sign vector. -/
def dot (c : I → ℝ) (x : Finset I) : ℝ := ∑ i, c i * sgn x i

def passes (c : I → ℝ) : Finset (Finset I) := univ.filter fun x => Sign (dot c x)

@[simp] lemma mem_passes {c : I → ℝ} {x : Finset I} : x ∈ passes c ↔ Sign (dot c x) := by
  simp [passes]

lemma dot_neg (c : I → ℝ) (x : Finset I) : dot (-c) x = -dot c x := by simp [dot]

lemma dot_flip (c : I → ℝ) (i : I) (x : Finset I) :
    dot c (flip i x) = dot c x - 2*(c i*sgn x i) := by
  have h : dot c (flip i x) = ∑ l, (c l*sgn x l - if l = i then 2*(c i*sgn x i) else 0) := by
    apply sum_congr rfl
    intro l _
    rw [sgn_flip]
    split
    next h => subst h; ring
    next => ring
  rw [h,sum_sub_distrib]
  simp [dot]

/-- A set is at most half of the cube if an injection moves it out of itself. -/
lemma half {P : Finset (Finset I)} (f : Finset I → Finset I) (inj : Set.InjOn f P)
    (out : ∀ x ∈ P, f x ∉ P) : 2*#P ≤ 2^Fintype.card I := by
  have d : Disjoint P (P.image f) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hz,rfl⟩ := mem_image.mp hy
    exact out y hz hx
  have h := card_le_univ (P ∪ P.image f)
  rw [card_union_of_disjoint d,card_image_of_injOn inj,Fintype.card_finset] at h
  omega

lemma bad_coefficient {c : I → ℝ} {i : I} (h0 : c i ≠ 0) (h : ¬Sign (c i)) :
    2*#(passes c) ≤ 2^Fintype.card I := by
  apply half (flip i) (flip_inj i).injOn
  intro x hx hy
  rw [mem_passes] at hx hy
  rw [dot_flip] at hy
  unfold Sign at *
  rcases sgn_sign x i with s|s <;> rw [s] at hy <;>
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    first
      | exact h0 (by linarith)
      | exact h (.inl (by linarith))
      | exact h (.inr (by linarith))

/-- All coefficients are zero or signs. -/
def Pure (c : I → ℝ) : Prop := ∀ i, c i = 0 ∨ Sign (c i)

def supp (c : I → ℝ) : Finset I := univ.filter fun i => c i ≠ 0

@[simp] lemma mem_supp {c : I → ℝ} {i : I} : i ∈ supp c ↔ c i ≠ 0 := by simp [supp]

lemma pure_of_dense {c : I → ℝ} (h : 2^Fintype.card I < 2*#(passes c)) : Pure c := by
  intro i
  by_contra! hn
  exact (bad_coefficient hn.1 hn.2).not_gt h

/-- The number of sets that meet `S` in exactly `j` points. -/
lemma level_card (S : Finset I) (j : ℕ) :
    #(univ.filter fun y : Finset I => #(y ∩ S) = j) =
      (#S).choose j * 2^(Fintype.card I - #S) := by
  rw [← card_powersetCard,← card_compl,← card_powerset,← card_product]
  refine card_bij' (fun y _ => (y ∩ S,y \ S)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro y hy
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp hy).2⟩,
      mem_powerset.mpr fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨h1,h3⟩ := mem_powersetCard.mp h1
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hh := mem_powerset.mp h2
    have e : (p.1 ∪ p.2) ∩ S = p.1 := by
      ext i
      have a := @h1 i
      have b := @hh i
      simp only [mem_inter,mem_union,mem_compl] at *
      tauto
    rw [e,h3]
  · intro y _
    ext i
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨h1,h3⟩ := mem_powersetCard.mp h1
    replace h2 := mem_powerset.mp h2
    refine Prod.ext ?_ ?_ <;> ext i <;>
      have a := @h1 i <;> have b := @h2 i <;>
      simp only [mem_inter,mem_union,mem_compl,mem_sdiff] at * <;> tauto

lemma dot_pure {c : I → ℝ} (h : Pure c) (x : Finset I) :
    dot c x = 2*(#(symmDiff x (univ.filter fun i => c i = -1) ∩ supp c) : ℝ) - #(supp c) := by
  let T := univ.filter fun i => c i = -1
  have e (i : I) : c i*sgn x i =
      if i ∈ supp c then (2*(if i ∈ symmDiff x T then 1 else 0) - 1 : ℝ) else 0 := by
    have hs := sgn_symm x T i
    have hT : i ∈ T ↔ c i = -1 := by simp [T]
    rcases h i with k|k|k
    · simp [k]
    · have : i ∉ T := by rw [hT,k]; norm_num
      rw [ite_eq_right this] at hs
      rw [← hs,ite_eq_left (by simp [k]),k]
      unfold sgn; split <;> norm_num
    · have : i ∈ T := hT.mpr k
      rw [ite_eq_left this] at hs
      rw [ite_eq_left (by simp [k]),k,show (-1)*sgn x i = -sgn x i by ring,← hs]
      unfold sgn; split <;> norm_num
  unfold dot
  simp_rw [e]
  rw [← sum_filter,show univ.filter (· ∈ supp c) = supp c by ext; simp,sum_sub_distrib,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,inter_comm]
  simp [T]

lemma value_card {c : I → ℝ} (h : Pure c) (j : ℕ) :
    #(univ.filter fun x => dot c x = 2*(j:ℝ) - #(supp c)) =
      (#(supp c)).choose j * 2^(Fintype.card I - #(supp c)) := by
  rw [← level_card]
  let T := univ.filter fun i => c i = -1
  refine card_bij' (fun x _ => symmDiff x T) (fun x _ => symmDiff x T) ?_ ?_ ?_ ?_
  · intro x hx
    have e := (mem_filter.mp hx).2
    rw [dot_pure h] at e
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact_mod_cast (show (#(symmDiff x T ∩ supp c) : ℝ) = j by linarith)
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [dot_pure h,symmDiff_symmDiff_cancel_right,(mem_filter.mp hx).2]
  · intro x _; simp
  · intro x _; simp

lemma even_never {c : I → ℝ} (h : Pure c) {t : ℕ} (ht : #(supp c) = 2*t) : passes c = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  rw [mem_passes,dot_pure h,ht] at hx
  set q := #(symmDiff x (univ.filter fun i => c i = -1) ∩ supp c)
  rcases hx with hx|hx <;> push_cast at hx
  · have : (2*q:ℤ) - 2*t = 1 := by exact_mod_cast hx
    omega
  · have : (2*q:ℤ) - 2*t = -1 := by exact_mod_cast hx
    omega

lemma odd_passes {c : I → ℝ} (h : Pure c) {t : ℕ} (ht : #(supp c) = 2*t+1) :
    #(passes c) = Nat.centralBinom (t+1) * 2^(Fintype.card I - (2*t+1)) := by
  have e : passes c = (univ.filter fun x => dot c x = 2*(t:ℝ) - #(supp c)) ∪
      univ.filter fun x => dot c x = 2*((t+1:ℕ):ℝ) - #(supp c) := by
    ext x
    simp only [mem_passes,mem_union,mem_filter,mem_univ,true_and,ht,Sign]
    push_cast
    rw [or_comm]
    exact or_congr ⟨fun h => by linarith,fun h => by linarith⟩
      ⟨fun h => by linarith,fun h => by linarith⟩
  have d : Disjoint (univ.filter fun x => dot c x = 2*(t:ℝ) - #(supp c))
      (univ.filter fun x => dot c x = 2*((t+1:ℕ):ℝ) - #(supp c)) := by
    rw [disjoint_left]
    intro x hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    push_cast at b
    linarith
  rw [e,card_union_of_disjoint d,value_card h,value_card h,ht,← add_mul,Nat.centralBinom,
    show 2*(t+1) = (2*t+1)+1 by ring,Nat.choose_succ_succ (2*t+1) t]

lemma centralBinom_step (n : ℕ) : Nat.centralBinom (n+1) ≤ 4*Nat.centralBinom n := by
  have h := Nat.succ_mul_centralBinom_succ n
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [Nat.succ_eq_add_one,h]
  nlinarith [Nat.zero_le (Nat.centralBinom n)]

/-- Longer sums hit plus or minus one at most as often. -/
lemma long_passes {c : I → ℝ} (h : Pure c) {t s : ℕ} (hs : #(supp c) = 2*s+1) (le : t ≤ s) :
    #(passes c)*2^(2*t+1) ≤ Nat.centralBinom (t+1) * 2^Fintype.card I := by
  have mono (j : ℕ) : Nat.centralBinom (t+1+j) ≤ 4^j*Nat.centralBinom (t+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := centralBinom_step (t+1+j)
      rw [pow_succ',mul_assoc]
      exact this.trans (Nat.mul_le_mul_left 4 ih)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  have hc : #(supp c) ≤ Fintype.card I := card_le_univ _
  rw [odd_passes h hs]
  have m := mono j
  rw [show t+1+j = t+j+1 by ring] at m
  calc
    _ ≤ (4^j*Nat.centralBinom (t+1))*2^(Fintype.card I-(2*(t+j)+1))*2^(2*t+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ m)
    _ = Nat.centralBinom (t+1)*(2^(2*j)*2^(Fintype.card I-(2*(t+j)+1))*2^(2*t+1)) := by
      rw [pow_mul]; norm_num; ring
    _ = _ := by
      rw [← pow_add,← pow_add]
      congr 2
      omega

end CubeSections.Signs
