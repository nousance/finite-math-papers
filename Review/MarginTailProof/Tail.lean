module

public import Review.MarginTailProof.Scale

@[expose] public section

/-! # From short lists to the fixed-phase estimate -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginCost
open scoped Classical

variable {n d s h k m c J : ℕ} {M L δ p η : ℝ}

def bad (n d h k m c J : ℕ) := (plane n d h).filter fun v => ¬ Split d k m c J v

def discarded (n d s h k m c J : ℕ) :=
  (bad n d h k m c J).biUnion (lifts s d)

lemma discarded_count (hk : h + (k + 1) = s + 1) (large : 600 ≤ L) (hs : s + 1 ≤ n)
    (small : (#(bad n d h k m c J) : ℝ) ≤ Real.exp (-(0.01 * L * n)) * ((2 : ℝ) ^ h) ^ n) :
    (#(discarded n d s h k m c J) : ℝ) ≤ Real.exp (-(5 * n)) * ((2 : ℝ) ^ (s + 1)) ^ n := by
  have q : (2 : ℝ) ^ (k + 1) ≤ Real.exp n := (pow_two_exp _).trans
    (Real.exp_le_exp.2 (Nat.cast_le.2 (by omega)))
  have r : Real.exp (-(0.01 * L * n)) * (2 : ℝ) ^ (k + 1) ≤ Real.exp (-(5 * n)) := by
    refine (mul_le_mul_of_nonneg_left q (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg n)]
  have cnt := card_biUnion_le_card_mul (bad n d h k m c J) (lifts s d) _
    (fun v _ => lifts_count d hk v)
  calc _ ≤ (#(bad n d h k m c J) : ℝ) * ((2 : ℝ) ^ (k + 1)) ^ (n + 1) := by
          unfold discarded; exact_mod_cast cnt
    _ ≤ Real.exp (-(0.01 * L * n)) * ((2 : ℝ) ^ h) ^ n * ((2 : ℝ) ^ (k + 1)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right small (by positivity)
    _ = (Real.exp (-(0.01 * L * n)) * 2 ^ (k + 1)) * ((2 : ℝ) ^ (s + 1)) ^ n := by
          rw [← hk, pow_add (2 : ℝ) h (k + 1), mul_pow, pow_succ ((2 : ℝ) ^ (k + 1)) n]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right r (by positivity)

theorem fixed_phase (hk : h + (k + 1) = s + 1)
    (large : 600 ≤ L) (hs : s + 1 ≤ last n d) (hc : 1 ≤ c) (dn : d ≤ n)
    (lg : 1000 * ((c : ℝ) + k + 10) ≤ Real.log n) (lgL : L ≤ Real.log n)
    (δJ : δ * (J + 1) ≤ 0.0001 * L) (g : gap n d (s + 1) ≤ δ * n)
    (small : (#(bad n d h k (order L n d (s + 1)) c J) : ℝ) ≤
        Real.exp (-(0.01 * L * n)) * ((2 : ℝ) ^ h) ^ n) :
    FixedPhase n d s h (k + 1) (threshold n d (s + 1)) (Real.exp (-(0.19 * L * n))) := by
  let m := order L n d (s + 1)
  let X := discarded n d s h k m c J
  have sn := hs.trans (last_le n d)
  have n1 : 1 ≤ n := by omega
  have K1 : 1 ≤ last n d := by omega
  refine ⟨X, discarded_count hk large sn small, ?_⟩
  intro v hv mass y
  by_cases split : Split d k m c J v
  swap
  · have eq : largeOdd (cell X d v) d (threshold n d (s + 1)) y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨r, e⟩ := mem_filter.1 (mem_filter.1 hu).1
      obtain ⟨p, x⟩ := mem_sdiff.1 r
      exact x (mem_biUnion.2 ⟨v, mem_filter.2 ⟨hv, split⟩,
        mem_filter.2 ⟨mem_sdiff.2 ⟨p, notMem_empty _⟩, e⟩⟩)
    rw [eq, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hm, mj, mn, lower, upper, Jd⟩ := order_bounds n1 lgL K1 hs (by linarith : 0 < L) δJ g
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos dn
  let M := n.choose d / (2 : ℝ) ^ h
  have M0 : 0 < M := by unfold M; positivity
  have ml : gap n d (s + 1) ≤ Real.log M := by
    unfold M gap
    rw [Real.log_div b0.ne' (by positivity), Real.log_pow]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega : h ≤ s + 1))
      (by linarith [Real.log_two_gt_d9])) _
  have bound := amount_le n1 M0 hc hm mj lg (gap_bounds n1 K1 hs).1 ml lower upper Jd
  have p0 : 0 < threshold n d (s + 1) := Real.exp_pos _
  have tail := (split_bound hk dn v hc mn mj mass split (show M = _ from rfl) p0.le y).trans bound
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) ((mul_le_mul_iff_left₀
    (pow_pos (mul_pos M0 p0) (2 * m))).1 tail)
  exact filter_subset_filter _ (fun u hu => by
    obtain ⟨r, e⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 r).1, notMem_empty _⟩, e⟩)

/-- The arithmetic condition proved in Completion. For all but a small fraction of the balanced
residue classes the admitted words can be partitioned into a bounded number
of classes with no signed odd relation on too many different words. -/
def ShortLists (η : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ L : ℝ, A ≤ L ∧ ∃ k : ℕ, ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ 1.10 * L ∧
    ∃ c J : ℕ, 1 ≤ c ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ δ * (J + 1) ≤ 0.0001 * L ∧
    ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → (d : ℝ) = p * n →
      ∀ s, MarginSingle.top δ p n ≤ s → s < last n d →
        let h := s + 1 - (k + 1)
        (#(bad n d h k (order L n d (s + 1)) c J) : ℝ) ≤
          Real.exp (-(0.01 * L * n)) * ((2 : ℝ) ^ h) ^ n

theorem lift_tail (hη : 0 < η) (lists : ShortLists η) : LiftTail η := by
  intro A hA
  obtain ⟨L, hL, k, hQ, c, J, hc, δ, hδ, hδ1, δJ, N₁, H⟩ :=
    lists (max A 600) (lt_of_lt_of_le hA (le_max_left _ _))
  obtain ⟨N₂, size⟩ := exists_nat_ge (Real.exp (max L (1000 * ((c : ℝ) + k + 10))))
  obtain ⟨N₃, bot⟩ := exists_nat_ge (2 * ((k + 1 : ℕ) : ℝ) / η)
  refine ⟨L, (le_max_left _ _).trans hL, k + 1, by omega, hQ, δ, hδ, hδ1, max N₁ (max N₂ N₃), ?_⟩
  intro n d hn p p1 p2 hd s lo hi
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) (size.trans (Nat.cast_le.2 (by omega)))
  obtain ⟨lgL, lg⟩ := max_le_iff.1 ((Real.le_log_iff_exp_le n0).2 (size.trans (Nat.cast_le.2 (by omega))))
  have m := bot.trans (Nat.cast_le.2 (show N₃ ≤ n by omega))
  rw [div_le_iff₀ hη] at m
  have ks : k + 1 ≤ s := by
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
  have p3 : p < 1 := by linarith
  exact fixed_phase (by omega) ((le_max_right _ _).trans hL) hi hc (degree_le p3.le hd)
    lg lgL δJ (gap_upper hδ (hη.trans_le p1) p3 hd lo) (H n d (by omega) p p1 p2 hd s lo hi)

theorem short_lists_suffice (cgm : MarginPairs.DenseEnumeration) (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (lists : ShortLists η) : DyadicMoments η :=
  of_lift_tail cgm hη hη1 (lift_tail hη lists)

end MarginPoly.Tail

#print axioms MarginPoly.Tail.lift_tail
#print axioms MarginPoly.Tail.short_lists_suffice
