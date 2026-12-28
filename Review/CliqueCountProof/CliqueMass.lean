module

public import Review.CliqueCountProof.CliquePositions

@[expose] public section
/-!
# Weighted missing incidences after the maximizing threshold
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

variable {V : Type*} {X : Finset V} {p : V → ℕ} {m K : ℕ}

private lemma block_sum (h : Bounded X p m K) (f : ℕ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (hz : f 0 = 0) :
    ∑ v ∈ X, f (p v) ≤ (K:ℝ) * ∑ t ∈ range #X, f (t+1) := by
  have hm : ∀ v ∈ X, p v ∈ range (#X+1) := fun v hv =>
    mem_range.mpr (Nat.lt_succ_of_le (h.1 v hv))
  rw [←sum_fiberwise_of_maps_to' hm f, sum_range_succ',hz,sum_const_zero,add_zero,mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2.2 t) (hf _)

lemma cheap_of_bounded (h : Bounded X p m K) : Cheap X p m K := by
  let f := fun t : ℕ => if t = 0 then (0:ℝ) else (1/2:ℝ)^t
  have g (w : ℕ) : ∑ t ∈ range w, (1/2:ℝ)^(t+1) + (1/2:ℝ)^w = 1 := by
    induction w with
    | zero => simp
    | succ w ih => rw [sum_range_succ,pow_succ]; linarith
  have z := block_sum h f (fun t => by dsimp [f]; split <;> positivity) (by simp [f])
  refine ⟨h.2.1,?_⟩
  rw [sum_filter]
  simp only [ite_not]
  apply z.trans
  simp only [f,Nat.succ_ne_zero,↓reduceIte]
  have hp : (0:ℝ) ≤ (1/2:ℝ)^(#X) := by positivity
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [g #X])

private lemma decay (w : ℕ) :
    ∑ t ∈ range w, ((t:ℝ)+1)*(1/2:ℝ)^t ≤ 4 := by
  have eq : ∑ t ∈ range w, ((t:ℝ)+1)*(1/2:ℝ)^t + (2*w+4)*(1/2:ℝ)^w = 4 := by
    induction w with
    | zero => norm_num
    | succ w ih => rw [sum_range_succ,Nat.cast_succ,pow_succ]; linarith
  linarith [show (0:ℝ) ≤ (2*w+4)*(1/2:ℝ)^w by positivity]

private lemma threshold (a m B t : ℕ) :
    (2:ℝ)^(a+(m-(B+t))) ≤ 2^a+(2:ℝ)^(a+m)/2^B*(1/2:ℝ)^t := by
  by_cases h : B+t ≤ m
  · have e : (2:ℝ)^(a+(m-(B+t))) = (2:ℝ)^(a+m)/2^B*(1/2:ℝ)^t := by
      rw [one_div_pow,←div_eq_mul_one_div,eq_div_iff (by positivity),
        eq_div_iff (by positivity),←pow_add,←pow_add,show a+(m-(B+t))+t+B = a+m by omega]
    rw [e]
    exact le_add_of_nonneg_left (by positivity)
  simp only [Nat.sub_eq_zero_of_le (le_of_not_ge h),add_zero]
  exact le_add_of_nonneg_right (by positivity)

private lemma price_sum (a m B w : ℕ) :
    ∑ t ∈ range w, ((t:ℝ)+1)*2^(a+(m-(B+t))) ≤
      (w:ℝ)^2*2^a + 4*((2:ℝ)^(a+m)/2^B) := by
  let c := (2:ℝ)^(a+m)/2^B
  calc
    _ ≤ ∑ t ∈ range w, ((w:ℝ)*2^a + c*(((t:ℝ)+1)*(1/2:ℝ)^t)) := by
      refine sum_le_sum fun t ht => ?_
      have hw : (t:ℝ)+1 ≤ w := by exact_mod_cast mem_range.mp ht
      apply (mul_le_mul_of_nonneg_left (threshold a m B t) (by positivity : (0:ℝ) ≤ t+1)).trans
      rw [mul_add,show ((t:ℝ)+1)*(c*(1/2:ℝ)^t) = c*(((t:ℝ)+1)*(1/2:ℝ)^t) by ring]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hw (by positivity)) _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum,←mul_assoc,
        ←pow_two,mul_comm (4:ℝ)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (decay w) (by dsimp [c]; positivity)) _

lemma cost_bound {a B : ℕ} (d : V → ℕ) (h : Bounded X p m K)
    (hd : ∀ t, ∀ v ∈ X, p v = t+1 → d v ≤ 2^(a+(m-(B+t)))) :
    (↑(∑ v ∈ X, p v * d v):ℝ) ≤ K * ((#X:ℝ)^2*2^a + 4*((2:ℝ)^(a+m)/2^B)) := by
  let f := fun j : ℕ => (j:ℝ)*2^(a+(m-(B+(j-1))))
  have u := block_sum h f (fun _ => by dsimp [f]; positivity) (by simp [f])
  simp only [f,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at u
  apply le_trans _ (u.trans (mul_le_mul_of_nonneg_left (price_sum a m B #X) (Nat.cast_nonneg K)))
  rw [Nat.cast_sum]
  refine sum_le_sum fun v hv => ?_
  rw [Nat.cast_mul]
  cases e : p v with
  | zero => simp
  | succ t =>
    simp only [Nat.succ_sub_one]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd t v hv e) (Nat.cast_nonneg _)

private lemma negligible {K w : ℕ} (hk : 16 ≤ K) (hw : w ≤ 3*K^4) :
    K*w^2*64 ≤ K^16 := by
  have hh : 576 ≤ K^7 := (show 576 ≤ 16^7 by decide).trans (Nat.pow_le_pow_left hk _)
  calc
    _ ≤ K*(3*K^4)^2*64 := by gcongr
    _ = K^9 * 576 := by ring
    _ ≤ K^9 * K^7 := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

lemma paid {s a : ℕ} (hk : 16 ≤ 2^s) (hm : 16*s ≤ m) (hw : #X ≤ 3*(2^s)^4)
    (d : V → ℕ) (h : Bounded X p m (2^s))
    (hd : ∀ t, ∀ v ∈ X, p v = t+1 → d v ≤ 2^(a+(m-(s+8+t)))) :
    ∑ v ∈ X, p v * d v ≤ 2^(a+m) / 32 := by
  have w := negligible hk hw
  rw [←pow_mul,mul_comm s] at w
  have u : (2:ℝ)^s * (#X:ℝ)^2 * 64 ≤ (2:ℝ)^m := by
    exact_mod_cast w.trans (Nat.pow_le_pow_right (by decide) hm)
  have b := cost_bound d h hd
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) s 8] at b
  have e : (2:ℝ)^s * (4 * ((2:ℝ)^(a+m)/(2^s * 2^8))) = 2^(a+m)/64 := by
    rw [mul_comm ((2:ℝ)^s) (2^8),←div_div,←mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
    ring
  rw [mul_add,e] at b
  have t := mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ 2^a by positivity)
  rw [Nat.le_div_iff_mul_le (by decide)]
  have bt : (↑(∑ v ∈ X, p v*d v):ℝ)*32 ≤ (2:ℝ)^(a+m) := by
    rw [pow_add] at b ⊢
    linarith
  exact_mod_cast bt

end CliqueCounts.Window
