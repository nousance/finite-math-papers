module

public import Review.MarginTailProof.Exclusion

@[expose] public section

/-! # The short lists and both moment bounds -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

lemma choose_order (A : ℝ) :
    ∃ (L : ℝ) (k : ℕ), A ≤ L ∧ 1000 ≤ L ∧ 4 ≤ 2^(k+1) ∧
      ((k+1:ℕ):ℝ) * Real.log 2 = 1.10 * L := by
  have l2 : (0:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  obtain ⟨t,ht⟩ := exists_nat_ge (1.10 * max A 1000 / Real.log 2)
  let k := t+1
  let L := ((k+1:ℕ):ℝ) * Real.log 2 / 1.10
  have e : ((k+1:ℕ):ℝ) * Real.log 2 = 1.10 * L := by unfold L; ring
  have b : max A 1000 ≤ L := by
    have a : (t:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (show t ≤ k+1 by omega)
    linarith [(div_le_iff₀ l2).1 (ht.trans a)]
  exact ⟨L,k,(le_max_left _ _).trans b,(le_max_right _ _).trans b,
    Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ k+1),e⟩

lemma choose_threshold (hη : 0 < η) (Q : ℕ) (q : 0 < Q) :
    ∃ J : ℕ, 1 ≤ J ∧ Threshold η Q J := by
  let t := η^2 * ((1 / (Q:ℝ))^2)^2
  have t0 : 0 < t := by unfold t; positivity
  obtain ⟨J,h⟩ := exists_nat_gt (1/t)
  have jp : 0 < J := Nat.cast_pos.1 ((show 0 < 1/t by positivity).trans h)
  exact ⟨J,jp,(div_lt_iff₀ t0).1 h⟩

lemma choose_delta {L : ℝ} (hL : 0 < L) (J T : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ δ * (J + 1) ≤ 0.0001 * L ∧
      δ * (((T*J:ℕ):ℝ)+1) ≤ 0.0001 * L := by
  let c := (J:ℝ)+((T*J:ℕ):ℝ)+1
  have c0 : 0 < c := by unfold c; positivity
  let δ := min (1/4) (0.0001 * L / c)
  have δ0 : 0 < δ := by unfold δ; positivity
  have a : δ * c ≤ 0.0001 * L := (le_div_iff₀ c0).1 (min_le_right _ _)
  exact ⟨δ,δ0,lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    (mul_le_mul_of_nonneg_left (by unfold c; linarith [Nat.cast_nonneg (α := ℝ) (T*J)]) δ0.le).trans a,
    (mul_le_mul_of_nonneg_left (by unfold c; linarith [Nat.cast_nonneg (α := ℝ) J]) δ0.le).trans a⟩

/-- A bounded coloring avoids every forbidden signed odd combination outside
an exponentially small part of the lower modulus. -/
theorem short_lists (hη : 0 < η) : ShortLists η := by
  intro A hA
  obtain ⟨L,k,LA,L1,q4,q⟩ := choose_order A
  have L0 := hA.trans_le LA
  obtain ⟨J,J1,H⟩ := choose_threshold hη (2^(k+1)) (by positivity)
  obtain ⟨T,tiny⟩ := exists_pow_lt_of_lt_one (show 0 < 4 / ((2:ℝ)^(k+1)) by positivity)
    (show 1-η^2 < 1 by nlinarith)
  obtain ⟨δ,δ0,δh,δJ,δT⟩ := choose_delta L0 J T
  obtain ⟨N₁,f⟩ := exists_nat_ge (Real.exp (1000*L))
  obtain ⟨N₂,b⟩ := exists_nat_ge (8/η)
  obtain ⟨N₃,m⟩ := exists_nat_ge (2 * ((k+1:ℕ):ℝ) / η)
  have pal : 1 ≤ palette J T := by unfold palette; exact Nat.succ_le_iff.2 (by positivity)
  refine ⟨L,LA,k,q.le,palette J T,J,pal,δ,δ0,δh,δJ,
    max 1000 (max (2^(T*J)) (max N₁ (max N₂ N₃))),?_⟩
  intro n d hn p p1 p2 hd s lo hi h
  have n1 : 1000 ≤ n := by omega
  have n0 : 0 < n := by omega
  have lg := (Real.le_log_iff_exp_le (show (0:ℝ) < n by positivity)).2
    (f.trans (Nat.cast_le.2 (by omega)))
  have big : 8 ≤ η*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).1 (b.trans (Nat.cast_le.2 (by omega)))
  have sz := (div_le_iff₀ hη).1 (m.trans (Nat.cast_le.2 (show N₃ ≤ n by omega)))
  have ks : k+1 ≤ s := by
    refine le_trans ?_ lo
    apply Nat.le_floor
    rw [le_div_iff₀ (by linarith [Real.log_two_gt_d9])]
    calc _ ≤ ((k + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ ≤ 1 / 2 * n * η := by linarith
      _ ≤ _ := by
        have := entropy_lower hη p1 p2
        have : 0 ≤ 1 - δ := by linarith
        gcongr; linarith
  have K1 : 1 ≤ last n d := by omega
  have D := gap_upper δ0 (hη.trans_le p1) (by linarith) hd lo
  obtain ⟨_,size,_,_,upper,_⟩ := order_bounds n0 (by linarith) K1 hi L0 δT D
  have e : gap n d (s+1) = Real.log (n.choose d) - Real.log ((2:ℝ)^h) -
      Real.log ((2:ℝ)^(k+1)) := by
    unfold gap
    rw [Real.log_pow,Real.log_pow]
    have a : h + (k+1) = s+1 := by unfold h; omega
    rw [← a, Nat.cast_add, add_mul]
    ring
  have q' : Real.log ((2:ℝ)^(k+1)) = 1.10*L := by rwa [Real.log_pow]
  exact exclusion n1 L1 lg (gap_bounds n0 K1 hi).1 upper q4 q' e hη p1 p2 hd big J1 H
    tiny.le size (by omega)

theorem fixed_phase_tail (hη : 0 < η) : LiftTail η := lift_tail hη (short_lists hη)

theorem moments (cgm : MarginPairs.DenseEnumeration) (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    DyadicMoments η := of_lift_tail cgm hη hη1 (fixed_phase_tail hη)

end MarginPoly.Tail

#print axioms MarginPoly.Tail.short_lists
#print axioms MarginPoly.Tail.fixed_phase_tail
#print axioms MarginPoly.Tail.moments
