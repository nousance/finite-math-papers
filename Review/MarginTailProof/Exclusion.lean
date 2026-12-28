module

public import Review.MarginTailProof.Cost

@[expose] public section

/-! # Excluding all three exceptional families

Sum over lengths only after bounding each kind of witness. All three tests can
use the same bound 4/Q on the probability of a successful fresh column. The
number of possible short-pattern labels is fixed once the density range and
the moment parameters are fixed. -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {L Δ : ℝ} {T R : ℕ}

def reflects (n d h R : ℕ) (test : ∀ l, (Fin l → Word n) → Prop) :=
  (plane n d h).filter fun v => Witness (words d v) R test

lemma all_lengths (n1 : 1000 ≤ n) (L1 : 1000 ≤ L) (lg : 1000*L ≤ Real.log n)
    (g : 16*Real.log n ≤ Δ) (upper : R * Δ ≤ L * n) (q0 : 0 < Q)
    (q : Real.log Q = 1.10*L)
    (e : Δ = Real.log (n.choose d) - Real.log ((2:ℝ)^h) - Real.log Q)
    (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hd : (d:ℝ) = p*n) (big : 8 ≤ η*n)
    (test : ∀ l, (Fin l → Word n) → Prop)
    (cheap : ∀ l ≤ R, Cheap p Q d (test l)) :
    (#(reflects n d h R test) : ℝ) ≤
      (n+1:ℝ) * (Real.exp (-(0.02*L*n)) * ((2:ℝ)^h)^n) := by
  let H := fun l => holders n d h l (test l)
  have cover : reflects n d h R test ⊆ (range (R+1)).biUnion H := by
    intro v hv
    obtain ⟨vp,l,X,size,inW,free,f⟩ := mem_filter.1 hv
    have each (i) : (∑ j, (X i j).toNat) = d ∧ admits v (X i) := (mem_filter.1 (inW i)).2
    exact mem_biUnion.2 ⟨l,mem_range.2 (by omega),mem_biUnion.2 ⟨X,
      mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,fun i => (each i).1,f⟩,free⟩,
      mem_filter.2 ⟨vp,fun i => (each i).2⟩⟩⟩
  have count := (card_le_card cover).trans card_biUnion_le
  refine (Nat.cast_le.2 count).trans ?_
  rw [Nat.cast_sum]
  have Δ0 : 0 ≤ Δ := by linarith [Real.log_natCast_nonneg n]
  have N := (length_bounds n1 L1 lg g upper).1
  have each (l) (hl : l ∈ range (R+1)) :
      (#(H l) : ℝ) ≤ Real.exp (-(0.02*L*n)) * ((2:ℝ)^h)^n := by
    have lr := Nat.le_of_lt_succ (mem_range.1 hl)
    have a := mul_le_mul_of_nonneg_right (Nat.cast_le.2 lr) Δ0
    exact (cost_bound (by omega) hη p1 p2 hd big (by omega) (cheap l lr) h).trans
      (cost_small n1 L1 lg g (a.trans upper) q0 q (degree_le (by linarith : p ≤ 1) hd) e)
  have b := sum_le_sum each
  rw [sum_const,card_range,nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : R+1 ≤ n+1))
    (by positivity))

lemma three_families (n1 : 1000 ≤ n) (L1 : 1000 ≤ L) :
    3 * (n+1:ℝ) * Real.exp (-(0.02*L*n)) ≤ Real.exp (-(0.01*L*n)) := by
  have nn : (1000:ℝ) ≤ n := by exact_mod_cast n1
  have a : 3*((n:ℝ)+1) ≤ Real.exp (4*n) := by
    linarith [Real.add_one_le_exp (4*n)]
  refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith [mul_le_mul_of_nonneg_right L1 (Nat.cast_nonneg (α := ℝ) n)]

/-- The short-list estimate at any fixed scale. The total number of columns
used for inference is bounded before a test is applied to the remaining columns. -/
theorem exclusion (n1 : 1000 ≤ n) (L1 : 1000 ≤ L) (lg : 1000*L ≤ Real.log n)
    (g : 16*Real.log n ≤ Δ) (upper : 2*m * Δ ≤ L * n)
    (q4 : 4 ≤ 2^(k+1)) (q : Real.log ((2:ℝ)^(k+1)) = 1.10*L)
    (e : Δ = Real.log (n.choose d) - Real.log ((2:ℝ)^h) - Real.log ((2:ℝ)^(k+1)))
    (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hd : (d:ℝ) = p*n) (big : 8 ≤ η*n)
    (J1 : 1 ≤ J) (threshold : Threshold η (2^(k+1)) J)
    (tiny : (1-η^2)^T ≤ 4 / ((2:ℝ)^(k+1))) (size : T*J ≤ m) (labels : 2^(T*J) ≤ n) :
    (#(bad n d h k m (palette J T) J) : ℝ) ≤ Real.exp (-(0.01*L*n)) * ((2:ℝ)^h)^n := by
  let Q := 2^(k+1)
  have q0 : 0 < Q := by unfold Q; omega
  have qr : (Q:ℝ) = (2:ℝ)^(k+1) := by unfold Q; push_cast; rfl
  rw [← qr] at q e tiny
  have Δ0 : 0 ≤ Δ := by linarith [Real.log_natCast_nonneg n]
  have a : ((2*m:ℕ):ℝ) * Δ ≤ L*n := by push_cast; exact upper
  have b : ((T*J:ℕ):ℝ) * Δ ≤ L*n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega : T*J ≤ 2*m)) Δ0).trans a
  let A := reflects n d h (T*J) (fun _ X => prob p (patterns X) ≤ (1-η^2)^T)
  let B := reflects n d h (2*m) (fun _ => Predict J)
  let C := reflects n d h (2*m) (fun _ => Modular Q J)
  have cover : bad n d h k m (palette J T) J ⊆ A ∪ B ∪ C := by
    intro v hv
    obtain ⟨vp,fail⟩ := mem_filter.1 hv
    rcases witness (by omega) hη p1 p2 J1 fail with w|w|w
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_filter.2 ⟨vp,w⟩))))
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨vp,w⟩))))
    · exact mem_union.2 (Or.inr (mem_filter.2 ⟨vp,w⟩))
  have cnt := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le A B) _))
  let Z := ((2:ℝ)^h)^n
  let Y := (n+1:ℝ) * (Real.exp (-(0.02*L*n)) * Z)
  have ha : (#A:ℝ) ≤ Y := all_lengths n1 L1 lg g b q0 q e hη p1 p2 hd big _
    fun l hl => small_cheap hη p1 p2 d q4 ((Nat.pow_le_pow_right (by omega) hl).trans labels) tiny
  have hb : (#B:ℝ) ≤ Y := all_lengths n1 L1 lg g a q0 q e hη p1 p2 hd big _
    fun l _ => predict_cheap hη p1 p2 (by omega) d l q4 threshold
  have hc : (#C:ℝ) ≤ Y := all_lengths n1 L1 lg g a q0 q e hη p1 p2 hd big _
    fun l _ => modular_cheap hη p1 p2 n d l q4 threshold
  have cost := mul_le_mul_of_nonneg_right (three_families n1 L1)
    (show 0 ≤ Z by unfold Z; positivity)
  refine (Nat.cast_le.2 cnt).trans ?_
  rw [Nat.cast_add,Nat.cast_add]
  change _ ≤ _ * Z
  unfold Y at ha hb hc
  linarith only [ha,hb,hc,cost]

end MarginPoly.Tail

#print axioms MarginPoly.Tail.exclusion
