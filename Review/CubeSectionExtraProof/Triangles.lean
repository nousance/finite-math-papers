module

public import Review.CubeSectionExtraProof.Shapes

@[expose] public section
/-!
# Counting sums of three powers of two whose exponents satisfy a triangle inequality
-/
noncomputable section
namespace CubeSections.Signs
open Finset
open scoped Classical

/-- Pairs `a`, `b` and a slack `c` with total at most `n`. -/
def simplex (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter fun p => p.1+p.2.1+p.2.2 ≤ n

lemma mem_simplex {n : ℕ} {p : ℕ × ℕ × ℕ} : p ∈ simplex n ↔ p.1+p.2.1+p.2.2 ≤ n := by
  simp only [simplex,mem_filter,mem_product,mem_range]
  omega

lemma simplex_card (n : ℕ) : #(simplex n) ≤ (n+3).choose 3 := by
  rw [← card_range (n+3),← card_powersetCard]
  apply card_le_card_of_injOn (fun p => {p.1,p.1+p.2.1+1,p.1+p.2.1+p.2.2+2})
  · intro p hp
    have := mem_simplex.mp hp
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rw [mem_range]
      omega
    · rw [card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),
        card_singleton]
  · rintro ⟨a,b,c⟩ _ ⟨a',b',c'⟩ _ h
    simp only at h
    have h1 : a = a' := by
      have x : a ∈ ({a',a'+b'+1,a'+b'+c'+2} : Finset ℕ) := by rw [← h]; simp
      have y : a' ∈ ({a,a+b+1,a+b+c+2} : Finset ℕ) := by rw [h]; simp
      simp only [mem_insert,mem_singleton] at x y
      omega
    subst a'
    have h3 : a+b+c+2 = a+b'+c'+2 := by
      have x : a+b+c+2 ∈ ({a,a+b'+1,a+b'+c'+2} : Finset ℕ) := by rw [← h]; simp
      have y : a+b'+c'+2 ∈ ({a,a+b+1,a+b+c+2} : Finset ℕ) := by rw [h]; simp
      simp only [mem_insert,mem_singleton] at x y
      omega
    have h2 : b = b' := by
      have x : a+b+1 ∈ ({a,a+b'+1,a+b'+c'+2} : Finset ℕ) := by rw [← h]; simp
      have y : a+b'+1 ∈ ({a,a+b+1,a+b+c+2} : Finset ℕ) := by rw [h]; simp
      simp only [mem_insert,mem_singleton] at x y
      omega
    exact Prod.ext rfl (Prod.ext h2 (by simp only; omega))

lemma choose_three (n : ℕ) : 6*(n+3).choose 3 = (n+3)*(n+2)*(n+1) := by
  have a := Nat.add_one_mul_choose_eq (n+2) 2
  have b := Nat.add_one_mul_choose_eq (n+1) 1
  rw [Nat.choose_one_right] at b
  have : 6*(n+3).choose 3 = (n+3)*(2*(n+2).choose 2) := by
    rw [show n+2+1 = n+3 by omega] at a
    linarith
  rw [this,show 2*(n+2).choose 2 = (n+2)*(n+1) by
    rw [show n+1+1 = n+2 by omega] at b; linarith]
  ring

lemma ordered_card (n : ℕ) :
    12*#((simplex n).filter fun p => p.1 ≤ p.2.1) ≤ (n+3)*(n+2)*(n+1) + 6*(n+1)^2 := by
  let A := (simplex n).filter fun p => p.1 < p.2.1
  let B := (simplex n).filter fun p => p.2.1 < p.1
  let D := (simplex n).filter fun p => p.1 = p.2.1
  have ab : #A = #B := by
    refine card_bij' (fun p _ => (p.2.1,p.1,p.2.2)) (fun p _ => (p.2.1,p.1,p.2.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A,B,mem_filter,mem_simplex] at hp ⊢
      omega
    · intro p hp
      simp only [A,B,mem_filter,mem_simplex] at hp ⊢
      omega
    · intros; rfl
    · intros; rfl
  have d : #D ≤ (n+1)^2 := by
    rw [sq,← card_range (n+1),← card_product]
    apply card_le_card_of_injOn (fun p => (p.1,p.2.2))
    · intro p hp
      have := mem_simplex.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨mem_range.mpr (by simp only; omega),mem_range.mpr (by simp only; omega)⟩
    · intro p hp q hq h
      have a := (mem_filter.mp hp).2
      have b := (mem_filter.mp hq).2
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h1 (Prod.ext (by rw [← a,← b]; exact h1) h2)
  have split : #A + #B + #D ≤ #(simplex n) := by
    rw [← card_union_of_disjoint,← card_union_of_disjoint]
    · exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
        (filter_subset _ _))
    · rw [disjoint_left]
      intro p hp hq
      simp only [A,B,D,mem_union,mem_filter] at hp hq
      omega
    · rw [disjoint_left]
      intro p hp hq
      simp only [A,B,mem_filter] at hp hq
      omega
  have le : #((simplex n).filter fun p => p.1 ≤ p.2.1) ≤ #A + #D := by
    apply le_trans (card_le_card _) (card_union_le _ _)
    intro p hp
    simp only [A,D,mem_union,mem_filter] at hp ⊢
    have := hp.2.lt_or_eq
    tauto
  have s := simplex_card n
  have c := choose_three n
  omega

/-- Three sorted exponents, with the triangle inequality up to two. -/
def Sorted (W : Finset ℕ) (N s : ℕ) : Prop := ∃ F G H u v w, u ∈ W ∧ v ∈ W ∧ w ∈ W ∧
  F ≤ G ∧ G ≤ H ∧ H ≤ N ∧ H ≤ F+G+2 ∧ s = u*2^(N-F) + v*2^(N-G) + w*2^(N-H)

def sorted (W : Finset ℕ) (N : ℕ) : Finset ℕ :=
  ((W ×ˢ W ×ˢ W) ×ˢ (simplex (N+2)).filter fun p => p.1 ≤ p.2.1).image fun p =>
    p.1.1*2^(N-(p.2.1+p.2.2.2-2)) + p.1.2.1*2^(N-(p.2.2.1+p.2.2.2-2)) +
      p.1.2.2*2^(N-(p.2.1+p.2.2.1+p.2.2.2-2))

lemma mem_sorted {W : Finset ℕ} {N s : ℕ} (h : Sorted W N s) : s ∈ sorted W N := by
  obtain ⟨F,G,H,u,v,w,hu,hv,hw,h1,h2,h3,h4,rfl⟩ := h
  refine mem_image.mpr ⟨((u,v,w),(H-G,H-F,F+G+2-H)),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,hw⟩⟩
  · refine mem_filter.mpr ⟨mem_simplex.mpr ?_,?_⟩ <;> simp only <;> omega
  · simp only
    rw [show H-G+(F+G+2-H)-2 = F by omega,show H-F+(F+G+2-H)-2 = G by omega,
      show H-G+(H-F)+(F+G+2-H)-2 = H by omega]

lemma sorted_card (W : Finset ℕ) (N : ℕ) :
    12*#(sorted W N) ≤ #W^3*((N+5)*(N+4)*(N+3) + 6*(N+3)^2) := by
  have h := ordered_card (N+2)
  have : #(sorted W N) ≤ #W^3*#((simplex (N+2)).filter fun p => p.1 ≤ p.2.1) := by
    apply card_image_le.trans
    rw [card_product,card_product,card_product,pow_succ,sq,mul_assoc (#W) (#W) (#W)]
  calc
    _ ≤ #W^3*(12*#((simplex (N+2)).filter fun p => p.1 ≤ p.2.1)) := by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ this
    _ ≤ _ := Nat.mul_le_mul_left _ h

private lemma sort {W : Finset ℕ} {N s F G H u v w : ℕ} (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W)
    (h1 : F ≤ N) (h2 : G ≤ N) (h3 : H ≤ N) (h4 : F ≤ G+H+2) (h5 : G ≤ F+H+2) (h6 : H ≤ F+G+2)
    (hs : s = u*2^(N-F) + v*2^(N-G) + w*2^(N-H)) : Sorted W N s := by
  rcases le_total F G with a|a <;> rcases le_total G H with b|b <;> rcases le_total F H with c|c
  · exact ⟨F,G,H,u,v,w,hu,hv,hw,a,b,h3,h6,hs⟩
  · exact ⟨F,G,H,u,v,w,hu,hv,hw,a,b,h3,h6,hs⟩
  · exact ⟨F,H,G,u,w,v,hu,hw,hv,c,b,h2,by omega,by omega⟩
  · exact ⟨H,F,G,w,u,v,hw,hu,hv,c,a,h2,by omega,by omega⟩
  · exact ⟨G,F,H,v,u,w,hv,hu,hw,a,c,h3,by omega,by omega⟩
  · exact ⟨G,H,F,v,w,u,hv,hw,hu,b,c,h1,by omega,by omega⟩
  · exact ⟨H,G,F,w,v,u,hw,hv,hu,b,a,h1,by omega,by omega⟩
  · exact ⟨H,G,F,w,v,u,hw,hv,hu,b,a,h1,by omega,by omega⟩

/-- One coefficient in the free case, two in the balanced case. -/
def odd (b : Bool) : Finset ℕ := if b then {1,3} else {1}

private lemma split {b : Bool} {R : ℕ} (h : R ∈ coeffs b) :
    ∃ i ≤ 2, ∃ w ∈ odd b, R = w*2^i := by
  cases b
  · simp only [coeffs,Bool.false_eq_true,↓reduceIte,mem_singleton] at h
    exact ⟨0,by omega,1,by simp [odd],by omega⟩
  · simp only [coeffs,↓reduceIte,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by omega,1,by simp [odd],by omega⟩
    · exact ⟨1,by omega,1,by simp [odd],by omega⟩
    · exact ⟨0,by omega,3,by simp [odd],by omega⟩
    · exact ⟨2,by omega,1,by simp [odd],by omega⟩
    · exact ⟨1,by omega,3,by simp [odd],by omega⟩

lemma three_sorted {b : Bool} {M s : ℕ} (h : Three b M s) : Sorted (odd b) (M+2) s := by
  obtain ⟨F,G,H,R,S,T,hR,hS,hT,h1,h2,h3,h4,h5,h6,rfl⟩ := h
  obtain ⟨i,hi,u,hu,rfl⟩ := split hR
  obtain ⟨j,hj,v,hv,rfl⟩ := split hS
  obtain ⟨l,hl,w,hw,rfl⟩ := split hT
  refine sort hu hv hw (F := F+2-i) (G := G+2-j) (H := H+2-l) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_
  rw [mul_assoc,mul_assoc,mul_assoc,← pow_add,← pow_add,← pow_add,
    show i+(M-F) = M+2-(F+2-i) by omega,show j+(M-G) = M+2-(G+2-j) by omega,
    show l+(M-H) = M+2-(H+2-l) by omega]

/-- The remaining sums, quadratically many. -/
def few (b : Bool) (M : ℕ) : Finset ℕ :=
  let T := insert 0 ((coeffs b ×ˢ range (M+1)).image fun p => p.1*2^p.2)
  (T ×ˢ T).image fun p => p.1+p.2

def four (b : Bool) (M : ℕ) : Finset ℕ :=
  (((coeffs b ×ˢ coeffs b) ×ˢ (coeffs b ×ˢ coeffs b)) ×ˢ (range (M+1) ×ˢ range (M+1))).image
    fun p => p.1.1.1*2^(M-p.2.1) + p.1.1.2*2^(M-p.2.2) + p.1.2.1*2^(M-(p.2.1+p.2.2)) +
      p.1.2.2*2^(M-(p.2.1+p.2.2))

lemma mem_few {b : Bool} {M s : ℕ} (h : Few b M s) : s ∈ few b M := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  have t {x} (hx : Term b M x) :
      x ∈ insert 0 ((coeffs b ×ˢ range (M+1)).image fun p => p.1*2^p.2) := by
    rcases hx with rfl|⟨R,hR,f,hf,rfl⟩
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_image.mpr ⟨(R,f),mem_product.mpr
        ⟨hR,mem_range.mpr (Nat.lt_succ_of_le hf)⟩,rfl⟩)
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨t hx,t hy⟩,rfl⟩

lemma mem_four {b : Bool} {M s : ℕ} (h : Four b M s) : s ∈ four b M := by
  obtain ⟨F,G,R,S,T,V,hR,hS,hT,hV,hF,hG,rfl⟩ := h
  exact mem_image.mpr ⟨(((R,S),(T,V)),(F,G)),mem_product.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨hR,hS⟩,mem_product.mpr ⟨hT,hV⟩⟩,mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hF),mem_range.mpr (Nat.lt_succ_of_le hG)⟩⟩,rfl⟩

lemma coeffs_card (b : Bool) : #(coeffs b) ≤ 5 := by cases b <;> decide

lemma few_card (b : Bool) (M : ℕ) : #(few b M) ≤ 36*(M+1)^2 := by
  have h : #(insert 0 ((coeffs b ×ˢ range (M+1)).image fun p => p.1*2^p.2)) ≤ 6*(M+1) := by
    apply (card_insert_le _ _).trans
    have := (card_image_le (s := coeffs b ×ˢ range (M+1)) (f := fun p => p.1*2^p.2))
    rw [card_product,card_range] at this
    have := Nat.mul_le_mul_right (M+1) (coeffs_card b)
    omega
  apply card_image_le.trans
  rw [card_product]
  exact (Nat.mul_le_mul h h).trans (le_of_eq (by ring))

lemma four_card (b : Bool) (M : ℕ) : #(four b M) ≤ 625*(M+1)^2 := by
  apply card_image_le.trans
  rw [card_product,card_product,card_product,card_product,card_range]
  have := coeffs_card b
  calc
    _ ≤ (5*5)*(5*5)*((M+1)*(M+1)) := by gcongr
    _ = _ := by ring

end CubeSections.Signs
