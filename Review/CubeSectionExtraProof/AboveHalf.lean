module

public import Review.CubeSectionExtraProof.Frames

@[expose] public section
/-!
# All sizes above one half (Groenland and Johnston, Theorem 1)
-/
noncomputable section
namespace CubeSections.Signs
open Finset Module
open scoped Classical

private lemma pairs {s t r : ℝ} (hs : Sign s) (ht : Sign t) (hr : Sign r) (h : Sign (s+t+r)) :
    2 = (if s = -t then 1 else 0) + (if s = -r then 1 else 0) + (if t = -r then 1 else 0) := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases hr with rfl|rfl <;>
    first
      | (exfalso; norm_num [Sign] at h; done)
      | norm_num

/-- A test on three signs leaves a hyperplane with two thirds of the sign vectors. -/
private lemma three_cut {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)} (c : Chart U) {j : Fin n}
    (hp : Pure (c.A j)) (h3 : #(supp (c.A j)) = 3) :
    ∃ i l e, i ≠ l ∧ Sign e ∧ 2*(points U 0).ncard ≤
      3*(points (U ⊓ LinearMap.ker (tie (c.coord i) (c.coord l) e)) 0).ncard := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hs⟩ := card_eq_three.mp h3
  set t := c.A j
  have st (i) (hi : i ∈ ({x,y,z} : Finset c.I)) : Sign (t i) :=
    (hp i).resolve_left (mem_supp.mp (hs ▸ hi))
  have tx := st x (by simp)
  have ty := st y (by simp)
  have tz := st z (by simp)
  have val (s : Finset c.I) : dot t s = t x*sgn s x + t y*sgn s y + t z*sgn s z := by
    have : dot t s = ∑ i ∈ supp t, t i*sgn s i := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [show t i = 0 by simpa using hi,zero_mul]
    rw [this,hs,sum_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),sum_singleton]
    ring
  let P (i l : c.I) := (sol c.A).filter fun s => t i*sgn s i = -(t l*sgn s l)
  have total : 2*#(sol c.A) = #(P x y) + #(P x z) + #(P y z) := by
    simp only [P,card_filter,← sum_add_distrib]
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro s hs
    have := mem_sol.mp hs j
    change Sign (dot t s) at this
    rw [val] at this
    exact pairs (tx.mul (sgn_sign s x)) (ty.mul (sgn_sign s y)) (tz.mul (sgn_sign s z)) this
  have size (i l : c.I) (hi : Sign (t i)) (hl : Sign (t l)) :
      (points (U ⊓ LinearMap.ker (tie (c.coord i) (c.coord l) (-(t i*t l)))) 0).ncard = #(P i l) := by
    rw [← slice_zero]
    have := c.count (v := 0) (fun u => tie (c.coord i) (c.coord l) (-(t i*t l)) u = 0)
    unfold slice
    rw [this]
    have e : solutions univ c.A (c.off 0) = sol c.A := by
      ext s
      rw [← c.up_mem,mem_sol]
      simp only [points,Set.mem_ofPred_eq,and_iff_right (c.up_coset s),c.up_zero]
    rw [e]
    congr 1
    ext s
    simp only [P,mem_filter,tie_apply,c.up_coord]
    refine and_congr_right fun _ => ?_
    have a := hi.sq
    constructor
    · intro h
      linear_combination t i*h - t l*sgn s l*a
    · intro h
      linear_combination t i*h - sgn s i*a
  rw [c.zero_size]
  have : 2*#(sol c.A) ≤ 3*#(P x y) ∨ 2*#(sol c.A) ≤ 3*#(P x z) ∨ 2*#(sol c.A) ≤ 3*#(P y z) := by
    omega
  rcases this with h|h|h
  · exact ⟨x,y,_,hxy,(tx.mul ty).neg,by rwa [size x y tx ty]⟩
  · exact ⟨x,z,_,hxz,(tx.mul tz).neg,by rwa [size x z tx tz]⟩
  · exact ⟨y,z,_,hyz,(ty.mul tz).neg,by rwa [size y z ty tz]⟩

theorem above_half {k q : ℕ} (hk : 1 ≤ k) (h : q ∈ sizes k) (big : 2^(k-1) < q) :
    (∃ i < k, q = 2^(k-1)+2^i) ∨ (6 ≤ k ∧ q = 35*2^(k-6)) := by
  obtain ⟨n,U,hU,hq⟩ := homogenize h
  obtain ⟨c⟩ := exists_chart U
  have hs := hq
  rw [c.zero_size] at hs
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at big ⊢
  have hc : Fintype.card c.I = m+2 := by rw [c.card,hU]
  rcases upper_half (A := c.A) (by rw [hs,hc,pow_add]; omega) with h|⟨j,hp,h3⟩|⟨t,ht,h57,e⟩
  · left
    have := free_card h
    rw [hs,hc,pow_add] at this
    exact ⟨m,Nat.lt_succ_self _,by omega⟩
  · left
    obtain ⟨i,l,e,hil,he,hh⟩ := three_cut c hp h3
    have hr := tie_rank U (tie (c.coord i) (c.coord l) e)
      (u := fun r => ∑ p, c.A r p*(if p = i then 1 else 0)) (c.lift _) (by
        simp [c.unit,hil])
    have top : 4*(2*q) ≤ 3*2^(m+2) := by
      have a := sol_le c.A j
      rw [hs,odd_passes hp (t := 1) h3,hc] at a
      have : 3 ≤ m+2 := by rw [← hc,← h3]; exact card_le_univ _
      obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      rw [show p+1+2-(2*1+1)=p by omega] at a
      norm_num [Nat.centralBinom,Nat.choose,pow_add] at a ⊢
      omega
    rw [hq] at hh
    rw [pow_add] at top
    rcases linear_shape hU hq he hr (by rw [pow_succ]; omega) with s|⟨h3,_,s⟩
    · rcases s with s|⟨f,_,s⟩
      · rw [pow_succ] at s; omega
      · rw [pow_succ] at s
        refine ⟨f,?_,by omega⟩
        by_contra! le
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) le
        rw [pow_succ] at this
        omega
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
      rcases s with s|⟨f,R,hf,hR,s⟩
      · rw [pow_succ] at s; omega
      obtain ⟨F,rfl⟩ := Nat.exists_eq_add_of_le (show f ≤ m by omega)
      have p := Nat.two_pow_pos f
      have small : F ≤ 2 := by
        by_contra! lt
        have : 2^f*8 ≤ 2^f*2^F := Nat.mul_le_mul_left (2^f)
          (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ F by omega))
        simp only [pow_add] at big s
        norm_num at big s
        rcases hR with rfl|rfl|rfl|rfl|rfl <;> omega
      have : F = 0 ∨ F = 1 ∨ F = 2 := by omega
      simp only [pow_add] at big s top ⊢
      norm_num at big s top ⊢
      rcases this with rfl|rfl|rfl <;> rcases hR with rfl|rfl|rfl|rfl|rfl <;> norm_num at big s top ⊢ <;>
        first
          | (exfalso; omega)
          | exact ⟨f,by omega,by omega⟩
          | exact ⟨f+1,by omega,by rw [pow_succ]; omega⟩
          | exact ⟨f+2,by omega,by rw [pow_add]; omega⟩
  · have hc' : #(supp t) ≤ m+2 := hc ▸ card_le_univ _
    rw [e] at hs
    rcases h57 with h5|h7
    · left
      rw [odd_passes ht (t := 2) h5,hc] at hs
      obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ m by omega)
      rw [show p+3+2-(2*2+1) = p by omega] at hs
      norm_num [Nat.centralBinom,Nat.choose,pow_add] at hs ⊢
      exact ⟨p+1,by omega,by rw [pow_succ]; omega⟩
    · right
      rw [odd_passes ht (t := 3) h7,hc] at hs
      obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ m by omega)
      rw [show p+5+2-(2*3+1) = p by omega] at hs
      rw [show p+5+1-6 = p by omega]
      norm_num [Nat.centralBinom,Nat.choose] at hs
      exact ⟨by omega,by omega⟩

end CubeSections.Signs
