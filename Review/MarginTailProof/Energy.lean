module

public import Review.MarginTailProof.Witness

@[expose] public section

/-! # A collision bound for sums of independent Bernoulli variables

The same argument treats rational and modular linear forms. The sum of squares
of the point masses decreases at each independent addition. If a point mass is
larger than 2/Q, each coefficient with at least Q distinct multiples forces a
definite decrease. This follows by following Q consecutive multiples starting
at that point and using that their total mass is at most one. -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {I : Type} [Fintype I] {G : Type} [AddCommGroup G]
variable {γ : I → G} {S : Finset I} {i : I}

def part (γ : I → G) (S : Finset I) (x : I → Bool) := ∑ i ∈ S, if x i then γ i else 0

def weight (p : ℝ) (γ : I → G) (S : Finset I) (t : G) :=
  ∑ x, bt p x * (if part γ S x = t then 1 else 0)

def energy (p : ℝ) (γ : I → G) (S : Finset I) :=
  ∑ x, bt p x * weight p γ S (part γ S x)

lemma weight_nonneg (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (γ : I → G) (S : Finset I) (t : G) : 0 ≤ weight p γ S t :=
  sum_nonneg fun x _ => mul_nonneg (nonneg_bt hη p1 p2 x) (by split_ifs <;> norm_num)

lemma sum_weights (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (γ : I → G) (S : Finset I) (A : Finset G) :
    ∑ t ∈ A, weight p γ S t ≤ 1 := by
  unfold weight
  rw [sum_comm]
  conv_rhs => rw [← bt_sum (J := I) p]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  simp only [sum_ite_eq]
  split_ifs <;> simp [nonneg_bt hη p1 p2 x]

lemma energy_le (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (γ : I → G) (S : Finset I) : energy p γ S ≤ 1 := by
  unfold energy
  rw [← bt_sum (J := I) p]
  apply sum_le_sum
  intro x _
  apply mul_le_of_le_one_right (nonneg_bt hη p1 p2 x)
  exact (sum_singleton _ _).ge.trans (sum_weights hη p1 p2 γ S _)

lemma energy_shift (p : ℝ) (γ : I → G) (S : Finset I) (A : Finset G) (u : G)
    (covers : ∀ x, part γ S x + u ∈ A) :
    ∑ t ∈ A, weight p γ S (t - u) ^ 2 = energy p γ S := by
  calc _ = ∑ t ∈ A, ∑ x, bt p x * (if part γ S x + u = t then weight p γ S (t-u) else 0) := by
        apply sum_congr rfl
        intro t _
        rw [sq]
        conv_lhs => enter [1]; unfold weight
        rw [sum_mul]
        apply sum_congr rfl
        intro x _
        rw [eq_sub_iff_add_eq]
        split_ifs <;> simp
    _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        simp only [mul_ite, mul_zero, sum_ite_eq, ite_eq_left (covers x), add_sub_cancel_right]

lemma weight_insert (h : i ∉ S) (p : ℝ) (γ : I → G) (t : G) :
    weight p γ (insert i S) t =
      p * weight p γ S (t - γ i) + (1-p) * weight p γ S t := by
  have eq (x : I → Bool) (b : Bool) :
      part γ (insert i S) (Function.update x i b) = part γ S x + if b then γ i else 0 := by
    unfold part
    rw [sum_insert h, Function.update_self, add_comm]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (by rintro rfl; contradiction)]
  unfold weight
  rw [resample p i (fun x => if part γ (insert i S) x = t then 1 else 0),
    mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [again,eq,ite_true,Bool.false_eq_true,ite_false,add_zero,eq_sub_iff_add_eq]
  ring

/-- Adding one independent bit decreases the collision probability by at least
the indicated contribution at any single point t. -/
lemma energy_diff (h : i ∉ S) (p : ℝ) (γ : I → G) (t : G)
    (p0 : 0 ≤ p) (p3 : p ≤ 1) :
    energy p γ (insert i S) + p*(1-p) * (weight p γ S t - weight p γ S (t - γ i))^2 ≤
      energy p γ S := by
  let A := insert t ((univ.image (part γ (insert i S))) ∪
    ((univ.image (part γ S)) ∪ univ.image (fun x => part γ S x + γ i)))
  have a := energy_shift p γ S A 0 (fun x => by simp [A])
  have b := energy_shift p γ S A (γ i) (fun x => by simp [A])
  have c := energy_shift p γ (insert i S) A 0 (fun x => by simp [A])
  simp only [sub_zero] at a c
  have eq : energy p γ (insert i S) + p*(1-p) *
      (∑ u ∈ A, (weight p γ S u - weight p γ S (u - γ i))^2) =
      (1-p) * energy p γ S + p * energy p γ S := by
    rw [← c]
    conv_rhs =>
      enter [1,2]
      rw [← a]
    conv_rhs =>
      enter [2,2]
      rw [← b]
    rw [mul_sum, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [weight_insert h]
    ring
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (single_le_sum (s := A) (f := fun u => (weight p γ S u - weight p γ S (u - γ i))^2)
      (fun _ _ => sq_nonneg _) (show t ∈ A from mem_insert_self t _)) (mul_nonneg p0 (sub_nonneg.2 p3)))) ?_
  rw [eq]
  exact le_of_eq (by ring)


lemma slope (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hQ : 0 < Q)
    (ord : LongOrder Q (γ i)) {t : G} (high : 2 / Q < weight p γ S t) :
    ∃ u, (1 / (Q:ℝ)) ^ 2 ≤ weight p γ S u - weight p γ S (u - γ i) := by
  have q0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  by_contra! H
  have bound (a : ℕ) : 2 / Q - a * (1 / (Q:ℝ)) ^ 2 < weight p γ S (t - a • γ i) := by
    induction a with
    | zero => simpa using high
    | succ a ih =>
      rw [succ_nsmul, ← sub_sub, Nat.cast_succ]
      linarith [H (t - a • γ i)]
  let f := fun a : Fin Q => t - a.val • γ i
  have inj : Function.Injective f := by
    intro a b e
    exact ord (sub_right_injective e)
  have each (a : Fin Q) : 1 / (Q:ℝ) < weight p γ S (f a) := by
    apply lt_of_le_of_lt _ (bound a.val)
    have e : 1 / (Q:ℝ) = 2 / Q - Q * (1 / (Q:ℝ))^2 := by field_simp; ring
    conv_lhs => rw [e]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.2.le) (sq_nonneg _)) _
  have total := sum_weights hη p1 p2 γ S (univ.image f)
  rw [sum_image inj.injOn] at total
  have hh := sum_lt_sum_of_nonempty (s := univ)
    (show (univ : Finset (Fin Q)).Nonempty from ⟨⟨0,hQ⟩,mem_univ _⟩) (fun a _ => each a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,div_self q0.ne'] at hh
  exact total.not_gt hh

lemma energy_budget (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hQ : 0 < Q)
    (U : Finset I) (sub : U ⊆ S) (ord : ∀ i ∈ U, LongOrder Q (γ i))
    {t : G} (high : 2 / Q < weight p γ S t) :
    energy p γ S + #U * (η^2 * ((1 / (Q:ℝ)) ^ 2)^2) ≤ 1 := by
  induction U using Finset.induction_on generalizing S t with
  | empty => simpa using energy_le hη p1 p2 γ S
  | @insert i U hi ih =>
    have hS := sub (mem_insert_self i U)
    let V := S.erase i
    have e : insert i V = S := insert_erase hS
    have miss : i ∉ V := notMem_erase _ _
    have prev : ∃ t', 2 / Q < weight p γ V t' := by
      rw [← e, weight_insert miss] at high
      by_contra! bad
      linarith [mul_le_mul_of_nonneg_left (bad (t - γ i)) (by linarith : 0 ≤ p),
        mul_le_mul_of_nonneg_left (bad t) (by linarith : 0 ≤ 1-p)]
    obtain ⟨t', high'⟩ := prev
    have sub' : U ⊆ V := fun j hj => mem_erase.2
      ⟨by rintro rfl; contradiction, sub (mem_insert_of_mem hj)⟩
    have budget := ih sub' (fun j hj => ord j (mem_insert_of_mem hj)) high'
    obtain ⟨u,hu⟩ := slope hη p1 p2 hQ (ord i (mem_insert_self _ _)) high'
    have drop := energy_diff miss p γ u (by linarith) (by linarith)
    rw [e] at drop
    have cost := mul_le_mul (show η^2 ≤ p*(1-p) by
      rw [sq]
      exact mul_le_mul p1 (by linarith) hη.le (by linarith))
      (pow_le_pow_left₀ (sq_nonneg _) hu 2) (by positivity) (by
        have : 0 < p := by linarith
        have : 0 < 1-p := by linarith
        positivity)
    rw [card_insert_of_notMem hi, Nat.cast_succ]
    linarith only [budget,drop,cost]

def Threshold (η : ℝ) (Q J : ℕ) : Prop :=
  1 < J * (η^2 * ((1 / (Q:ℝ)) ^ 2)^2)

/-- A large enough fixed number of coefficients of order at least Q drives the
largest atom down to 2/Q, uniformly in the other coefficients. -/
theorem concentration (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hQ : 0 < Q) (big : Threshold η Q J) (many : Many Q J γ) (t : G) :
    prob p {x | Dot γ x = t} ≤ 2 / Q := by
  rw [prob_all]
  simp only [mem_filter,mem_univ,true_and]
  change weight p γ univ t ≤ 2 / Q
  by_contra! high
  obtain ⟨U,sz,hU⟩ := many
  have a := energy_budget hη p1 p2 hQ U (subset_univ _) hU high
  have b := mul_le_mul_of_nonneg_right (Nat.cast_le.2 sz)
    (show 0 ≤ η^2 * ((1 / (Q:ℝ)) ^ 2)^2 by positivity)
  have c : 0 ≤ energy p γ univ := sum_nonneg fun x _ =>
    mul_nonneg (nonneg_bt hη p1 p2 x) (weight_nonneg hη p1 p2 _ _ _)
  unfold Threshold at big
  linarith only [big,a,b,c]

end MarginPoly.Tail
