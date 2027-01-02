module

public import Review.BallsLeadersProof.Main

@[expose] public section

/-! Statements around the three centers: Section 1 and the first lines of Section 4. -/

noncomputable section
namespace BallsPictures
open Finset Matrix BallsWeights BallsLeaders Filter Topology
open BallsSigns (Table difference)
open BallsConc (HalfFull errs Best mem_errs)
open scoped Classical
open BallsRect (A Q P z compatible)

variable {r n h : ℕ}

/-- One switch leaves less than half. -/
theorem less_than_half (hr : 1 ≤ r) : ∃ N : ℕ, ∀ h : ℕ, N ≤ h →
    2 * #(ball r (turned (2 * h) 2)) < #(ball r (turned (2 * h) 0)) := by
  have l := limit_turned hr 1
  have z2 : z r (2 * 1) < 1 / 2 := by
    rw [mul_one, BallsRect.z_two]
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (l.eventually_lt_const z2)
  refine ⟨N, fun h hh => ?_⟩
  have := hN h hh
  have p : (0 : ℝ) < #(ball r (turned (2 * h) 0)) := by exact_mod_cast ball_pos (r := r) _
  rw [div_lt_iff₀ p] at this
  have : (2 : ℝ) * #(ball r (turned (2 * h) 2)) < #(ball r (turned (2 * h) 0)) := by
    have e : (2 * 1 : ℕ) = 2 := rfl
    rw [e] at this; linarith
  exact_mod_cast this

/-- Equal row sums bound the rank by n - 1. -/
theorem whole {X : Table n} (hX : HalfFull X) : ball (n - 1) X = ({Y : Table n | HalfFull Y} : Finset (Table n)) := by
  ext Y
  rw [ball, mem_filter, mem_filter]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun i => ?_, fun j => ?_⟩, fun h => ⟨fun i => ?_, fun j => ?_, ?_⟩⟩
  · rw [h.1 i]; exact hX.1 i
  · rw [h.2.1 j]; exact hX.2 j
  · have a := h.1 i; have b := hX.1 i; omega
  · have a := h.2 j; have b := hX.2 j; omega
  · by_contra hc
    have le := rank_le_width (difference Y X)
    have full : (difference Y X).rank = n := by omega
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · omega
    have rn := LinearMap.finrank_range_add_finrank_ker (difference Y X).mulVecLin
    rw [Module.finrank_fin_fun] at rn
    have full' : Module.finrank ℝ (LinearMap.range (difference Y X).mulVecLin) = n := by
      rw [finrank_range_mulVecLin]; exact full
    rw [full'] at rn
    have kz : LinearMap.ker (difference Y X).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have mem : (fun _ : Fin n => (1 : ℝ)) ∈ LinearMap.ker (difference Y X).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      funext i
      simp only [mulVec, dotProduct, mul_one, Pi.zero_apply]
      have : ∀ j, difference Y X i j = (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0 := fun j => rfl
      simp only [this, sum_sub_distrib, sum_boole]
      have a := h.1 i; have b := hX.1 i
      have : #{j | Y i j = true} = #{j | X i j = true} := by omega
      rw [this]; ring
    rw [kz, Submodule.mem_bot] at mem
    exact one_ne_zero (congr_fun mem ⟨0, n0⟩)

/-- Select each line with probability 1/2. The chance that no cell of H has both its lines selected. -/
def chance (H : Finset (Fin n × Fin n)) : ℝ :=
  (#{p : Finset (Fin n) × Finset (Fin n) | ∀ e ∈ H, ¬ (e.1 ∈ p.1 ∧ e.2 ∈ p.2)} : ℝ) / 4 ^ n

theorem A_eq_Q : A 1 = Q 1 := by
  ext x
  simp only [A, Q, mem_insert, mem_image, mem_univ, true_and, Fintype.mem_piFinset, mem_singleton, Fin.forall_fin_one, Fin.exists_fin_one]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro (e | e)
    · left; funext i; rw [Subsingleton.elim i 0]; exact e
    · right; funext i; rw [Subsingleton.elim i 0]; simp [e]

theorem chance_eq (H : Finset (Fin n × Fin n)) : P 1 H = chance H := by
  have q : #(Q 1) = 2 := by simp [Q]
  unfold P; rw [A_eq_Q, add_self_div_two]
  unfold compatible chance
  rw [q, show ((2 : ℕ) : ℝ) ^ n * ((2 : ℕ) : ℝ) ^ n = 4 ^ n by rw [← mul_pow]; norm_num]
  congr 2
  let bit (R : Finset (Fin n)) : Fin n → Fin 1 → ℕ := fun i _ => if i ∈ R then 1 else 0
  refine card_nbij' (fun p => (({i | p.1 i 0 = 1} : Finset (Fin n)), ({i | p.2 i 0 = 1} : Finset (Fin n)))) (fun p => (bit p.1, bit p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_filter] at hp
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, fun e he c => ?_⟩
    have := hp.2 e he
    simp only [mem_filter, mem_univ, true_and] at c
    simp [dotProduct, c.1, c.2] at this
  · intro p hp
    rw [mem_coe, mem_filter] at hp
    rw [mem_coe, mem_filter, mem_product]
    have m (R : Finset (Fin n)) : bit R ∈ Fintype.piFinset fun _ : Fin n => Q 1 := by
      simp only [Fintype.mem_piFinset, Q, mem_insert, mem_singleton, bit]
      intro i j; split_ifs <;> simp
    refine ⟨⟨m _, m _⟩, fun e he => ?_⟩
    have := hp.2 e he
    simp only [dotProduct, bit, Fin.sum_univ_one]
    by_cases a : e.1 ∈ p.1 <;> by_cases b : e.2 ∈ p.2 <;> simp [a, b] at this ⊢
  · intro p hp
    rw [mem_coe, mem_filter, mem_product] at hp
    have m (x : Fin n → Fin 1 → ℕ) (hx : x ∈ Fintype.piFinset fun _ : Fin n => Q 1) : bit ({i | x i 0 = 1} : Finset (Fin n)) = x := by
      funext i j
      rw [Subsingleton.elim j 0]
      have := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hx i) 0
      simp only [mem_insert, mem_singleton] at this
      simp only [bit, mem_filter, mem_univ, true_and]
      rcases this with e | e <;> simp [e]
    exact Prod.ext (m _ hp.1.1) (m _ hp.1.2)
  · intro p _
    have m (R : Finset (Fin n)) : ({i | bit R i 0 = 1} : Finset (Fin n)) = R := by ext i; simp [bit]
    exact Prod.ext (m _) (m _)

theorem radius_one : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, HalfFull X →
    ∀ s t, Best X s t → |(#(ball 1 X) : ℝ) / #(ball 1 (center n)) - chance (errs X s t)| ≤ C / n := by
  obtain ⟨C, -, h⟩ := transfer (r := 1) le_rfl
  exact ⟨C, fun n hn ev X hX s t hb => by rw [← chance_eq]; exact h n hn ev X hX s t hb⟩

/-- With 2d < n < 3d there are no two full blocks of side d. -/
theorem no_two_blocks {d : ℕ} (h1 : 2 * d < n) (h2 : n < 3 * d) (X : Table n) (rows : ∀ i, #{j | X i j = true} = d)
    (cols : ∀ j, #{i | X i j = true} = d) (R R' C C' : Finset (Fin n)) (hR : #R = d) (hR' : #R' = d) (hC : #C = d) (hC' : #C' = d)
    (dR : Disjoint R R') (dC : Disjoint C C') (f : ∀ i ∈ R, ∀ j ∈ C, X i j = true) (f' : ∀ i ∈ R', ∀ j ∈ C', X i j = true) : False := by
  have cu : #(R ∪ R') = 2 * d := by rw [card_union_of_disjoint dR]; omega
  have cv : #(C ∪ C') = 2 * d := by rw [card_union_of_disjoint dC]; omega
  obtain ⟨i, hi⟩ : ∃ i, i ∉ R ∪ R' := by
    by_contra hc; push Not at hc
    have := card_le_card (fun x _ => hc x : (univ : Finset (Fin n)) ⊆ R ∪ R')
    rw [card_univ, Fintype.card_fin] at this; omega
  rw [mem_union, not_or] at hi
  have out {R C : Finset (Fin n)} (hR : #R = d) (f : ∀ i ∈ R, ∀ j ∈ C, X i j = true) (hi : i ∉ R) (j : Fin n) (hj : j ∈ C) : X i j = false := by
    by_contra hc
    have hc : X i j = true := by simpa using hc
    have : insert i R ⊆ ({i | X i j = true} : Finset (Fin n)) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp [hc]
      · simp [f x hx j hj]
    have := card_le_card this
    rw [card_insert_of_notMem hi, cols] at this; omega
  have : ({j | X i j = true} : Finset (Fin n)) ⊆ (C ∪ C')ᶜ := by
    intro j hj
    have hj : X i j = true := by simpa using hj
    rw [mem_compl, mem_union, not_or]
    constructor <;> intro hc
    · rw [out hR f hi.1 j hc] at hj; exact absurd hj (by simp)
    · rw [out hR' f' hi.2 j hc] at hj; exact absurd hj (by simp)
  have := card_le_card this
  rw [rows, card_compl, cv, Fintype.card_fin] at this; omega

/-- Two different sign products differ in at least n cells. -/
theorem products_far (σ τ σ' τ' : Fin n → Bool) : (∀ i j, xor (σ i) (τ j) = xor (σ' i) (τ' j)) ∨
    n ≤ #{c : Fin n × Fin n | xor (σ c.1) (τ c.2) ≠ xor (σ' c.1) (τ' c.2)} := by
  by_cases h : ∃ i k, xor (σ i) (σ' i) ≠ xor (τ k) (τ' k)
  · right
    refine (BallsConc.far h).trans (card_le_card fun c hc => ?_)
    have := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    revert this; cases σ c.1 <;> cases σ' c.1 <;> cases τ c.2 <;> cases τ' c.2 <;> simp
  · left; push Not at h
    intro i j
    have := h i j
    revert this; cases σ i <;> cases σ' i <;> cases τ j <;> cases τ' j <;> simp

end BallsPictures
