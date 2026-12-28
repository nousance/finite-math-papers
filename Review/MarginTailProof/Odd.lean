module

public import Review.MarginTailProof.Orthogonal

@[expose] public section

/-! # The odd sum over the admitted words at the coarse precision -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginCost
open scoped Classical

variable {n d s h k m : ℕ}

def words (d : ℕ) (u : Point n s) : Finset (Word n) :=
  {x | (∑ i, (x i).toNat) = d ∧ admits u x}

lemma height_at_zero (d : ℕ) (u : Point n s) :
    height d u 0 = 2 ^ s * #(words d u) / (n.choose d : ℝ) := by
  have eq : transform (indicator d u) 0 = ((#(words d u) : ℕ) : ℂ) := by
    unfold transform words
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : ∑ i, (x i).toNat = d <;> by_cases ax : admits u x <;>
      simp [indicator, hx, ax, e_zero]
  rw [height, eq, Complex.norm_natCast]

lemma nsmul_e (a : ℕ) (x : T) : e (a • x) = e x ^ a := by
  induction a with
  | zero => simp [e_zero]
  | succ a ih => rw [add_nsmul, one_smul, e_add, ih, pow_succ]

lemma residue_cut (u : Point n s) (x : Word n) (hs : h ≤ s) :
    ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2 ^ h)) (residue u x) = residue (cut h u) x := by
  unfold residue freq
  rw [map_sub, map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  cases x i <;> simp [cut, ZMod.castHom_apply]

lemma kills {a : ZMod (2 ^ (s + 1))} (hs : h ≤ s + 1)
    (eq : ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2 ^ h)) a = 0)
    (hk : h + (k + 1) = s + 1) :
    (2 ^ (k + 1) : ℕ) • ZMod.toAddCircle a = 0 := by
  rw [← map_nsmul, ZMod.toAddCircle_eq_zero]
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at eq
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  rw [← hk, add_comm, pow_add]
  exact Nat.mul_dvd_mul_left _ eq

lemma odd_sum {u : Point n (s + 1)} {x : Word n} (hk : h + (k + 1) = s + 1)
    (a : admits (cut h u) x) :
    ∑ z : OddIndex k, character u x z =
      if admits (prev u) x then 2 ^ k * e (ZMod.toAddCircle (residue u x)) else 0 := by
  let b := ZMod.toAddCircle (residue u x)
  have eq : ∑ z : OddIndex k, character u x z =
      (∑ z ∈ range (2 ^ k), e ((2 : ℕ) • b) ^ z) * e b := by
    rw [← Fin.sum_univ_eq_sum_range (fun z => e ((2 : ℕ) • b) ^ z), sum_mul]
    apply sum_congr rfl
    intro z _
    unfold character multiplier
    rw [add_nsmul, one_smul, e_add, mul_comm 2, ← smul_smul, nsmul_e z.val]
  rw [eq]
  have red : (2 : ℕ) • b = ZMod.toAddCircle (residue (prev u) x) := by
    rw [show b = _ from rfl, double_circle, residue_cut _ _ (Nat.le_succ s)]
    rfl
  split_ifs with hyp
  · have r : residue (prev u) x = 0 := sub_eq_zero.2 hyp
    rw [red, r, map_zero, e_zero]
    simp [b]
  have ne : e ((2 : ℕ) • b) ≠ 1 := by
    rw [red]
    exact fun he => hyp (sub_eq_zero.1 (ZMod.toAddCircle_eq_zero.1 (e_eq_one he)))
  have pow : e ((2 : ℕ) • b) ^ (2 ^ k) = 1 := by
    rw [← nsmul_e, smul_smul, ← pow_succ]
    have hz := kills (a := residue u x) (by omega : h ≤ s + 1)
      (by rw [residue_cut _ _ (by omega : h ≤ s + 1)]; exact sub_eq_zero.2 a) hk
    rw [show b = _ from rfl, hz, e_zero]
  rw [geom_sum_eq ne, pow]; simp

lemma word_step {u : Point n (s + 1)} {x : Word n} (hk : h + (k + 1) = s + 1)
    (hx : x ∈ words d (cut h u)) (y : Fin n → T) :
    ∑ z : OddIndex k, atom x y * character u x z =
      (2 ^ k * e (-ZMod.toAddCircle (u none))) *
        ((indicator d (prev u) x : ℂ) * atom x (y + direction u)) := by
  obtain ⟨-, w, a⟩ := mem_filter.1 hx
  rw [← mul_sum, odd_sum hk a, atom_add]
  by_cases b : admits (prev u) x
  · simp only [indicator, ite_eq_left b, ite_eq_left w, Complex.ofReal_one,
      residue]
    rw [map_sub, sub_eq_add_neg, e_add]
    ring
  · simp [indicator, w, b]

lemma cut_admits {u : Point n (s + 1)} {x : Word n} (hs : h ≤ s)
    (a : admits (prev u) x) : admits (cut h u) x := by
  have r : residue (prev u) x = 0 := sub_eq_zero.2 a
  obtain ⟨w, hw⟩ : ∃ w : Lift n, reduce (s + 1) w = u := by
    refine ⟨fun i => ((u i).val : OddQ), funext fun i => ?_⟩
    rw [reduce, map_natCast, ZMod.natCast_zmod_val]
  subst u
  rw [prev_reduce] at r
  rw [cut_reduce (by omega : h ≤ s + 1)]
  have c := congrArg (ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2 ^ h))) r
  rw [residue_cut _ _ hs, cut_reduce hs, map_zero] at c
  exact sub_eq_zero.1 c

def amplitude (k : ℕ) (u : Point n s) (y : Fin n → T) (x : Word n) : ℂ :=
  ∑ z : OddIndex k, atom x y * character u x z

theorem amplitude_sum (u : Point n (s + 1)) (d : ℕ) (hk : h + (k + 1) = s + 1)
    (y : Fin n → T) :
    ‖∑ x ∈ words d (cut h u), amplitude k u y x‖ =
      (2 : ℝ) ^ k * ‖transform (indicator d (prev u)) (y + direction u)‖ := by
  let f := fun x => (indicator d (prev u) x : ℂ) * atom x (y + direction u)
  have all : ∑ x ∈ words d (cut h u), f x = ∑ x, f x := by
    refine Fintype.sum_subset fun x ne => mem_filter.2 ⟨mem_univ _, ?_⟩
    have w : ∑ i, (x i).toNat = d := by
      by_contra h; exact ne (by simp [f, indicator, h])
    have a : admits (prev u) x := by
      by_contra h; exact ne (by simp [f, indicator, h])
    exact ⟨w, cut_admits (by omega) a⟩
  have eq : ∑ x ∈ words d (cut h u), amplitude k u y x =
      2 ^ k * e (-ZMod.toAddCircle (u none)) * ∑ x, f x := by
    rw [← all, mul_sum]
    exact sum_congr rfl fun _ hx => word_step hk hx y
  rw [eq, norm_mul, norm_mul, e_norm, mul_one, norm_pow, Complex.norm_ofNat]
  rfl

theorem odd_identity (u : Point n (s + 1)) (d : ℕ) (hk : h + (k + 1) = s + 1)
    (y : Fin n → T) (dn : d ≤ n) :
    ‖∑ x ∈ words d (cut h u), amplitude k u y x‖ =
      (n.choose d / (2 : ℝ) ^ h) * oddHeight d u y := by
  have b0 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos dn
  rw [amplitude_sum u d hk, oddHeight, height,
    show (2 : ℝ) ^ s = 2 ^ h * 2 ^ k by rw [← pow_add, show h + k = s by omega]]
  field_simp

end MarginPoly.Tail
