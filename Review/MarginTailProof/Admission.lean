module

public import Review.MarginTailProof.Tests
public import Review.MarginMinRankProof.Hadamard
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section

/-! # Counting simultaneous admissions using integer quotients

Read each row sum as an integer, including d times the total for the extra
row. Fix the coordinates off a nonsingular block and the common target. The
remainders at the lower modulus are then fixed. The integer quotients need
only be recorded modulo the image lattice of the block. Equal classes force
the remaining coordinates to agree modulo the lower modulus by injectivity.
Hadamard bounds the number of quotient classes. -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain Matrix
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {X : Fin l → Word n} {v : Point n h}

lemma plane_residue (hv : v ∈ plane n d h) :
    d * (∑ j, (v (some j)).val) % 2^h = (n * (v none).val) % 2^h := by
  obtain ⟨w, hw, rfl⟩ := mem_points.1 hv
  have e : Balanced d w := by
    apply Subtype.ext
    change (n : ℚ) * (w none : ℚ) = d * ∑ i, (w (some i) : ℚ) at hw
    simpa [Balanced] using hw
  have a := congrArg (red h) e
  rw [map_mul,map_mul,map_sum,map_natCast,map_natCast] at a
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  exact congrArg ZMod.val a.symm

def total (v : Point n h) (x : Word n) : ℕ :=
  ∑ j, if x j then (v (some j)).val else 0

lemma row_residue {x : Word n} (hv : admits v x) :
    total v x % 2^h = (v none).val := by
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  unfold total
  rw [Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero, ZMod.natCast_zmod_val]
  exact hv


abbrev Ax (l : ℕ) := Option (Fin l)

def entry (d : ℕ) (X : Fin l → Word n) (a : Ax l) (j : Fin n) :=
  a.elim d fun i => if X i j then 1 else 0

def block (d : ℕ) (X : Fin l → Word n) (g : Ax l ↪ Fin n) : Matrix (Ax l) (Ax l) ℤ :=
  Matrix.of fun a i => (entry d X a (g i) : ℤ)

def admitsAll (h d : ℕ) (X : Fin l → Word n) :=
  (plane n d h).filter fun v => ∀ i, admits v (X i)

def readVal (d : ℕ) (X : Fin l → Word n) (v : Point n h) (a : Ax l) :=
  ∑ j, entry d X a j * (v (some j)).val

def digits (d : ℕ) (X : Fin l → Word n) (v : Point n h) (a : Ax l) : ℤ :=
  (readVal d X v a / 2^h : ℕ)

lemma same_mod {a b : Point n h} (ha : a ∈ admitsAll h d X) (hb : b ∈ admitsAll h d X)
    (eq : a none = b none) (i : Ax l) :
    readVal d X a i % 2^h = readVal d X b i % 2^h := by
  obtain ⟨ap,ar⟩ := mem_filter.1 ha
  obtain ⟨bp,br⟩ := mem_filter.1 hb
  cases i with
  | none =>
    simp only [readVal,entry,Option.elim,← mul_sum]
    rw [plane_residue ap, plane_residue bp, eq]
  | some i =>
    have r := (row_residue (ar i)).trans
      ((congrArg ZMod.val eq).trans (row_residue (br i)).symm)
    simpa [readVal,entry,ite_mul,total] using r

lemma digit_diff {a b : Point n h} (ha : a ∈ admitsAll h d X) (hb : b ∈ admitsAll h d X)
    (eq : a none = b none) (i : Ax l) :
    (readVal d X a i : ℤ) - readVal d X b i = (2:ℤ)^h * (digits d X a i - digits d X b i) := by
  have e (v : Point n h) : ((readVal d X v i % 2^h : ℕ) : ℤ) + (2:ℤ)^h * digits d X v i =
      readVal d X v i := by
    unfold digits
    exact_mod_cast Nat.mod_add_div (readVal d X v i) (2^h)
  have s := e a
  rw [same_mod ha hb eq] at s
  linarith [e b]

def restricted (g : Ax l ↪ Fin n) (v : Point n h) : Ax l → ℤ :=
  fun i => (v (some (g i))).val

lemma on_block (g : Ax l ↪ Fin n) {a b : Point n h} (ha : a ∈ admitsAll h d X)
    (hb : b ∈ admitsAll h d X) (eq : a none = b none)
    (off : ∀ j ∉ univ.image g, a (some j) = b (some j)) :
    block d X g *ᵥ (restricted g a - restricted g b) =
      (2:ℤ)^h • (digits d X a - digits d X b) := by
  funext i
  rw [Pi.smul_apply,Pi.sub_apply, smul_eq_mul, ← digit_diff ha hb eq]
  unfold readVal
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,← sum_subset (subset_univ (univ.image g))
    (fun j _ ne => by rw [off j ne,sub_self]),sum_image g.injective.injOn]
  simp only [mulVec,dotProduct,block,of_apply,Pi.sub_apply,restricted,Nat.cast_mul,mul_sub]

lemma lattice_size {I : Type} [DecidableEq I] [Fintype I] (M : Matrix I I ℤ)
    (inj : Function.Injective M.mulVecLin) :
    Nat.card ((I → ℤ) ⧸ M.mulVecLin.range) = M.det.natAbs := by
  rw [← Matrix.det_mulVecLin]
  exact (Submodule.natAbs_det_equiv M.mulVecLin.range (LinearEquiv.ofInjective _ inj)).symm


lemma block_injective (d0 : 0 < d) (g : Ax l ↪ Fin n)
    (realize : ∀ t : Ax l → ℚ, ∃ μ q, ∀ i, val μ q (col X (g i)) = t i) :
    Function.Injective (block d X g).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h0 : (d:ℤ) * (∑ i, z i) = 0 := by
    rw [mul_sum]
    exact congrFun hz none
  have h1 (a) : (∑ i, if X a (g i) then z i else 0) = 0 := by
    have e := congrFun hz (some a)
    simpa [mulVec,dotProduct,block,entry,ite_mul] using e
  let y := fun i => (z i : ℚ)
  have t0 : ∑ i, y i = 0 := by
    unfold y
    exact_mod_cast (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast d0.ne')
  have t1 (a) : (∑ i, if X a (g i) then y i else 0) = 0 := by
    unfold y
    exact_mod_cast h1 a
  have e (μ : Fin l → ℚ) (q : ℚ) : ∑ i, val μ q (col X (g i)) * y i = 0 := by
    simp only [MarginGain.val,col,sub_mul,sum_sub_distrib,← mul_sum,t0,mul_zero,sum_mul]
    rw [sum_comm,zero_sub]
    apply neg_eq_zero.mpr
    apply sum_eq_zero
    intro a _
    have h : ∑ i, (if X a (g i) then μ a else 0) * y i = 0 := by
      simpa only [mul_sum,ite_mul,mul_ite,mul_zero,zero_mul] using congrArg (μ a * ·) (t1 a)
    exact h
  funext a
  obtain ⟨μ,q,r⟩ := realize fun i => if a = i then 1 else 0
  have : y a = 0 := by simpa [r,ite_mul] using e μ q
  change z a = 0
  unfold y at this
  exact_mod_cast this

theorem pivot_matrix (hn : 0 < n) (d0 : 0 < d) (free : Free X) :
    ∃ g : Ax l ↪ Fin n, Function.Injective (block d X g).mulVecLin := by
  obtain ⟨g,h⟩ := free_pivots hn X free
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Ax l) = Fintype.card (Fin l) + 1
    from Fintype.card_option)
  refine ⟨e.toEmbedding.trans g, block_injective d0 _ ?_⟩
  intro t
  obtain ⟨μ,q,u⟩ := h (t ∘ e.symm)
  refine ⟨μ,q,fun i => (u (e i)).trans ?_⟩
  simp

lemma det_ne_zero {I : Type} [Fintype I] [DecidableEq I] (U : Matrix I I ℤ)
    (inj : Function.Injective U.mulVecLin) : U.det ≠ 0 := by
  rw [← Matrix.det_mulVecLin]
  exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) (LinearMap.ker_eq_bot.2 inj)

lemma matrix_bound (d : ℕ) (X : Fin l → Word n) (g : Ax l ↪ Fin n) :
    ((block d X g).det.natAbs : ℝ) ≤ d * Real.sqrt (l+1) ^ (l+1) := by
  let U := block d X g
  let M : Matrix (Ax l) (Ax l) ℝ := U.map (fun t => (t:ℝ))
  have h : (U.det.natAbs : ℝ) = |M.det| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_det]
  refine h.trans_le ((MarginMinRank.hadamard' M).trans ?_)
  have a : Real.sqrt (∑ j, M none j ^ 2) = d * Real.sqrt (l+1) := by
    simp only [M,U,block,entry,map_apply,of_apply,Option.elim,Int.cast_natCast,sum_const,
      card_univ,Ax,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [mul_comm,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have b (i : Fin l) : Real.sqrt (∑ j, M (some i) j ^ 2) ≤ Real.sqrt (l+1) := by
    apply Real.sqrt_le_sqrt
    have e (j) : M (some i) j ^ 2 ≤ (1:ℝ) := by
      simp only [M,U,block,entry,map_apply,of_apply,Option.elim]
      split_ifs <;> norm_num
    simpa [Ax] using sum_le_sum (s := univ) fun j _ => e j
  rw [Fintype.prod_option, a, pow_succ']
  have c := Finset.prod_le_prod₀ (s := univ) (fun i _ => Real.sqrt_nonneg _) (fun i _ => b i)
  rw [prod_const,card_univ,Fintype.card_fin] at c
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left c (by positivity)


/-- Equality of the digits in the integer quotient identifies all the remaining
coordinates modulo the lower modulus. -/
lemma same_residue (g : Ax l ↪ Fin n) (inj : Function.Injective (block d X g).mulVecLin)
    {a b : Point n h} (ha : a ∈ admitsAll h d X) (hb : b ∈ admitsAll h d X)
    (eq : a none = b none)
    (off : ∀ j ∉ univ.image g, a (some j) = b (some j))
    (digitsEq : digits d X a - digits d X b ∈ (block d X g).mulVecLin.range) : a = b := by
  obtain ⟨z,hz⟩ := digitsEq
  have r : restricted g a - restricted g b = (2:ℤ)^h • z := by
    apply inj
    rw [map_smul,hz]
    exact on_block g ha hb eq off
  funext i
  cases i with
  | none => exact eq
  | some j =>
    by_cases hj : j ∈ univ.image g
    swap
    · exact off j hj
    obtain ⟨u,-,rfl⟩ := mem_image.1 hj
    have s := congrArg (fun t : ℤ => (t : ZMod (2^h))) (congrFun r u)
    simp only [Pi.smul_apply,Pi.sub_apply,restricted,smul_eq_mul,Int.cast_mul,Int.cast_sub,
      Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_pow, Int.cast_ofNat] at s
    rw [show (2:ZMod (2^h))^h = 0 by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^h)),
      zero_mul] at s
    exact sub_eq_zero.1 s

/-- A quantitative bound for simultaneous admission of l independent words. -/
theorem admission (hn : 0 < n) (d0 : 0 < d) (X : Fin l → Word n)
    (free : Free X) (h : ℕ) :
    (#(admitsAll h d X) : ℝ) ≤ ((2:ℝ)^h)^(n-l) * (d * Real.sqrt (l+1) ^ (l+1)) := by
  obtain ⟨g,inj⟩ := pivot_matrix hn d0 free
  let R := (univ.image g)ᶜ
  let U := block d X g
  let D := (Ax l → ℤ) ⧸ U.mulVecLin.range
  let B := (Option R → ZMod (2^h)) × D
  let encode : Point n h → B := fun v =>
    (fun t => v (t.map Subtype.val), Submodule.Quotient.mk (digits d X v))
  have szD : Nat.card D = U.det.natAbs := lattice_size U inj
  have : Finite D := Nat.finite_of_card_ne_zero (szD.trans_ne
    (Int.natAbs_ne_zero.2 (det_ne_zero U inj)))
  have size : Nat.card B = (2^h)^(n-l) * U.det.natAbs := by
    have le : l+1 ≤ n := by simpa [Ax] using Fintype.card_le_of_embedding g
    have c : Fintype.card (Option R) = n - l := by
      rw [Fintype.card_option,Fintype.card_coe,card_compl,card_image_of_injective _ g.injective,
        card_univ,Fintype.card_fin,Fintype.card_option,Fintype.card_fin]; omega
    rw [Nat.card_prod,szD,Nat.card_eq_fintype_card,Fintype.card_fun,c,ZMod.card]
  have count : #(admitsAll h d X) ≤ Nat.card B := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_le_card_of_injective (fun x => encode x.1)
    intro a b e
    apply Subtype.ext
    refine same_residue g inj a.2 b.2 (congrFun (congrArg Prod.fst e) none) ?_
      ((Submodule.Quotient.eq _).1 (congrArg Prod.snd e))
    exact fun j hj => congrFun (congrArg Prod.fst e) (some ⟨j,mem_compl.2 hj⟩)
  rw [size] at count
  exact (Nat.cast_le.2 count).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left (matrix_bound d X g) (by positivity))

end MarginPoly.Tail

#print axioms MarginPoly.Tail.admission
