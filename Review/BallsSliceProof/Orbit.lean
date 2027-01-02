module

public import Review.BallsNormalProof.Normal
public import Review.BallsGumbelProof.Fields

@[expose] public section

/-! # Words on grouped positions: permutations within the groups -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsSlice
open Finset
open BallsNormal (lam chi lam_pos lam_sum orthogonal res coef Nonaffine)
open scoped Classical

variable {S Γ : Type} [Fintype S] {r : S → Γ}

/-- Equally many elements in each group. -/
def Like (r : S → Γ) (x y : Finset S) : Prop := ∀ g, #{i ∈ x | r i = g} = #{i ∈ y | r i = g}

lemma Like.symm {x y : Finset S} (a : Like r x y) : Like r y x := fun g => (a g).symm
lemma Like.trans {x y z : Finset S} (a : Like r x y) (b : Like r y z) : Like r x z := fun g => (a g).trans (b g)
lemma Like.refl (x : Finset S) : Like r x x := fun _ => rfl

def push (σ : Equiv.Perm S) : Finset S ≃ Finset S := σ.finsetCongr

lemma mem_push {σ : Equiv.Perm S} {x : Finset S} {i : S} : i ∈ push σ x ↔ σ.symm i ∈ x := by
  unfold push; rw [Equiv.finsetCongr_apply, mem_map_equiv]

lemma push_like {σ : Equiv.Perm S} (h : ∀ i, r (σ i) = r i) (x : Finset S) : Like r x (push σ x) := by
  intro g
  refine card_equiv σ fun i => ?_
  simp only [mem_filter, mem_push, Equiv.symm_apply_apply, h]

lemma push_card (σ : Equiv.Perm S) (x : Finset S) : #(push σ x) = #x := card_map _

lemma push_inter (σ : Equiv.Perm S) (x y : Finset S) : push σ x ∩ push σ y = push σ (x ∩ y) := by
  ext i; simp only [mem_inter, mem_push]

lemma like_push {x y : Finset S} (e : Like r x y) : ∃ σ : Equiv.Perm S, (∀ i, r (σ i) = r i) ∧ push σ x = y := by
  have c : ∀ c : Γ × Prop, Nonempty ({i // (r i, i ∈ x) = c} ≃ {i // (r i, i ∈ y) = c}) := by
    rintro ⟨o, b⟩
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 := e o
    have s : ∀ I : Finset S, #{i ∈ I | r i = o} + #{i | r i = o ∧ i ∉ I} = #{i | r i = o} := by
      intro I
      rw [← card_union_of_disjoint]
      · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro i; simp only [mem_filter, mem_univ, true_and]; tauto
    by_cases hb : b
    · simp only [Prod.mk.injEq, hb, eq_iff_iff, iff_true]
      have t : ∀ I : Finset S, ({i | r i = o ∧ i ∈ I} : Finset S) = {i ∈ I | r i = o} := fun I => by ext i; simp [and_comm]
      rw [t, t]; exact h1
    · simp only [Prod.mk.injEq, hb, eq_iff_iff, iff_false]
      have := s x; have := s y; omega
  let E := Equiv.ofFiberEquiv fun o => (c o).some
  have hE : ∀ i, (r (E i), E i ∈ y) = (r i, i ∈ x) := fun i =>
    Equiv.ofFiberEquiv_map (f := fun i => (r i, i ∈ x)) (g := fun i => (r i, i ∈ y)) (fun o => (c o).some) i
  refine ⟨E, fun i => (Prod.mk.inj (hE i)).1, ?_⟩
  ext i
  rw [mem_push]
  have := (Prod.mk.inj (hE (E.symm i))).2
  rw [Equiv.apply_symm_apply] at this; rw [this]

lemma lam_push (p : ℝ) (σ : Equiv.Perm S) (x : Finset S) : lam p (push σ x) = lam p x := by
  rw [BallsNormal.lam_eq, BallsNormal.lam_eq, push_card]

/-- Functions that depend on the numbers in the groups only. -/
def Inv (r : S → Γ) (F : Finset S → ℝ) : Prop := ∀ x y, Like r x y → F x = F y

lemma Inv.mul {F F' : Finset S → ℝ} (a : Inv r F) (b : Inv r F') : Inv r fun x => F x * F' x := fun x y e => by
  change F x * F' x = F y * F' y; rw [a x y e, b x y e]

variable (h : ℕ) (p : ℝ) (f : ℕ → ℝ)

/-- The score of one word. -/
def cell (I x : Finset S) : ℝ := res h p f #(I ∩ x)

/-- Its average over the profile. -/
def psi (r : S → Γ) (I x : Finset S) : ℝ := (∑ J with Like r I J, cell h p f J x) / #{J | Like r I J}

variable {h p f}

lemma cell_push (σ : Equiv.Perm S) (I x : Finset S) : cell h p f (push σ I) (push σ x) = cell h p f I x := by
  unfold cell; rw [push_inter, push_card]

lemma prof_pos (r : S → Γ) (I : Finset S) : (0 : ℝ) < #{J | Like r I J} := by
  exact_mod_cast card_pos.2 ⟨I, mem_filter.2 ⟨mem_univ _, Like.refl I⟩⟩

lemma prof_push {σ : Equiv.Perm S} (hs : ∀ i, r (σ i) = r i) {I J : Finset S} : Like r I (push σ J) ↔ Like r I J :=
  ⟨fun a => a.trans (push_like hs J).symm, fun a => a.trans (push_like hs J)⟩

lemma sum_push {σ : Equiv.Perm S} (hs : ∀ i, r (σ i) = r i) (I : Finset S) (F : Finset S → ℝ) :
    ∑ J with Like r I J, F (push σ J) = ∑ J with Like r I J, F J :=
  sum_equiv (push σ) (fun J => by simp only [mem_filter, mem_univ, true_and]; exact (prof_push hs).symm) fun _ _ => rfl

lemma psi_inv (I : Finset S) : Inv r (psi h p f r I) := by
  intro x y e
  obtain ⟨σ, h1, rfl⟩ := like_push e
  unfold psi
  rw [← sum_push h1 I fun J => cell h p f J (push σ x)]
  simp only [cell_push]

/-- The average has the same means over the classes. -/
lemma swap {F : Finset S → ℝ} (hF : Inv r F) {I J : Finset S} (e : Like r I J) :
    ∑ x, lam p x * (F x * cell h p f J x) = ∑ x, lam p x * (F x * cell h p f I x) := by
  obtain ⟨σ, h1, rfl⟩ := like_push e
  rw [← Equiv.sum_comp (push σ)]
  refine sum_congr rfl fun x _ => ?_
  rw [lam_push, cell_push, hF _ _ (push_like h1 x).symm]

lemma psi_mean {F : Finset S → ℝ} (hF : Inv r F) (I : Finset S) :
    ∑ x, lam p x * (F x * psi h p f r I x) = ∑ x, lam p x * (F x * cell h p f I x) := by
  have : ∀ x, lam p x * (F x * psi h p f r I x) = (∑ J with Like r I J, lam p x * (F x * cell h p f J x)) / #{J | Like r I J} := by
    intro x; unfold psi; rw [mul_div_assoc', mul_div_assoc', mul_sum, mul_sum]
  rw [sum_congr rfl fun x _ => this x, ← sum_div, sum_comm, sum_congr rfl fun J hJ => swap hF (mem_filter.1 hJ).2, sum_const,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (prof_pos r I).ne']

section moments
variable (p0 : 0 < p) (p1 : p < 1)
include p0 p1

lemma cell_expand (hf : Nonaffine h f) {I : Finset S} (hI : #I = h) (x : Finset S) :
    cell h p f I x = ∑ A : BallsNormal.Free S, (if A.1 ⊆ I then coef h p (res h p f) #A.1 else 0) * chi p A.1 x :=
  BallsNormal.expand_sub p0 p1 (by have := BallsNormal.nonaffine_two hf; omega) (res h p f)
    (BallsNormal.res_bit p0 p1 (by have := BallsNormal.nonaffine_two hf; omega) f) (BallsNormal.res_mean p0 p1 f) I hI x

lemma cell_cov (hf : Nonaffine h f) {I J : Finset S} (hI : #I = h) (hJ : #J = h) :
    ∑ x, lam p x * (cell h p f I x * cell h p f J x) = BallsGumbel.rho h p f #(I ∩ J) := by
  have e0 : ∀ x, lam p x * (cell h p f I x * cell h p f J x) = ∑ A : BallsNormal.Free S, ∑ B : BallsNormal.Free S,
      lam p x * ((if A.1 ⊆ I then coef h p (res h p f) #A.1 else 0) * chi p A.1 x * ((if B.1 ⊆ J then coef h p (res h p f) #B.1 else 0) * chi p B.1 x)) := by
    intro x
    rw [cell_expand p0 p1 hf hI, cell_expand p0 p1 hf hJ, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun A _ => mul_sum _ _ _
  rw [sum_congr rfl fun x _ => e0 x, sum_comm]
  have e : ∀ A : BallsNormal.Free S, ∑ x, ∑ B : BallsNormal.Free S, lam p x * ((if A.1 ⊆ I then coef h p (res h p f) #A.1 else 0) * chi p A.1 x *
      ((if B.1 ⊆ J then coef h p (res h p f) #B.1 else 0) * chi p B.1 x)) = if A.1 ⊆ I ∩ J then coef h p (res h p f) #A.1 ^ 2 else 0 := by
    intro A
    rw [sum_comm]
    have : ∀ B : BallsNormal.Free S, ∑ x, lam p x * ((if A.1 ⊆ I then coef h p (res h p f) #A.1 else 0) * chi p A.1 x *
      ((if B.1 ⊆ J then coef h p (res h p f) #B.1 else 0) * chi p B.1 x)) =
        if A = B then (if A.1 ⊆ I then coef h p (res h p f) #A.1 else 0) * (if B.1 ⊆ J then coef h p (res h p f) #B.1 else 0) else 0 := by
      intro B
      have o := orthogonal p0 p1 A.1 B.1
      calc _ = (if A.1 ⊆ I then coef h p (res h p f) #A.1 else 0) * (if B.1 ⊆ J then coef h p (res h p f) #B.1 else 0) *
            ∑ x, lam p x * (chi p A.1 x * chi p B.1 x) := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
        _ = _ := by rw [o]; by_cases hh : A = B <;> simp [hh, Subtype.ext_iff] <;> (intro q; exact absurd (Subtype.ext q) hh)
    simp only [this, sum_ite_eq, mem_univ, ite_true, subset_inter_iff]
    by_cases a : A.1 ⊆ I <;> by_cases b : A.1 ⊆ J <;> simp [a, b, sq]
  rw [sum_congr rfl fun A _ => e A]
  unfold BallsGumbel.rho
  have q : ∑ A : BallsNormal.Free S, (if A.1 ⊆ I ∩ J then coef h p (res h p f) #A.1 ^ 2 else 0) =
      ∑ A ∈ (I ∩ J).powerset, if 2 ≤ #A then coef h p (res h p f) #A ^ 2 else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_bij (fun A _ => A.1) (fun A hA => ?_) (fun _ _ _ _ => Subtype.ext) (fun A hA => ?_) fun _ _ => rfl
    · exact mem_filter.2 ⟨mem_powerset.2 (mem_filter.1 hA).2, A.2⟩
    · obtain ⟨a, b⟩ := mem_filter.1 hA
      exact ⟨⟨A, b⟩, mem_filter.2 ⟨mem_univ _, mem_powerset.1 a⟩, rfl⟩
  rw [q, Finset.sum_powerset_apply_card (fun t => if 2 ≤ t then coef h p (res h p f) t ^ 2 else 0)]
  have : Icc 2 #(I ∩ J) = {t ∈ range (#(I ∩ J) + 1) | 2 ≤ t} := by ext t; simp; omega
  rw [this, sum_filter]
  exact sum_congr rfl fun t _ => by split_ifs <;> simp

lemma bit_eq (i : S) (x : Finset S) : (if i ∈ x then (1 : ℝ) else 0) = p + Real.sqrt (p * (1 - p)) * chi p {i} x := by
  have q0 : 0 < 1 - p := by linarith
  unfold chi BallsNormal.bit
  rw [prod_singleton]
  split_ifs
  · rw [← Real.sqrt_mul (by positivity), show p * (1 - p) * ((1 - p) / p) = (1 - p) ^ 2 by field_simp, Real.sqrt_sq q0.le]; ring
  · rw [mul_neg, ← Real.sqrt_mul (by positivity), show p * (1 - p) * (p / (1 - p)) = p ^ 2 by field_simp, Real.sqrt_sq p0.le]; ring

lemma cell_zero (hf : Nonaffine h f) {I : Finset S} (hI : #I = h) {B : Finset S} (hB : #B < 2) : ∑ x, lam p x * (cell h p f I x * chi p B x) = 0 := by
  simp only [cell_expand p0 p1 hf hI, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun A _ => ?_
  have o := orthogonal p0 p1 A.1 B
  rw [ite_eq_right (fun q => by have := A.2; rw [q] at this; omega)] at o
  calc _ = (if A.1 ⊆ I then coef h p (res h p f) #A.1 else 0) * ∑ x, lam p x * (chi p A.1 x * chi p B x) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [o, mul_zero]

lemma cell_bit (hf : Nonaffine h f) {I : Finset S} (hI : #I = h) (i : S) : ∑ x, lam p x * (cell h p f I x * if i ∈ x then (1 : ℝ) else 0) = 0 := by
  have a := cell_zero p0 p1 hf hI (B := ∅) (by simp)
  have b := cell_zero p0 p1 hf hI (B := {i}) (by simp)
  have e : ∀ x, lam p x * (cell h p f I x * if i ∈ x then (1 : ℝ) else 0) =
      p * (lam p x * (cell h p f I x * chi p ∅ x)) + Real.sqrt (p * (1 - p)) * (lam p x * (cell h p f I x * chi p {i} x)) := by
    intro x; rw [bit_eq p0 p1]; have : chi p ∅ x = 1 := by simp [chi]
    rw [this]; ring
  rw [sum_congr rfl fun x _ => e x, sum_add_distrib, ← mul_sum, ← mul_sum, a, b]; simp

end moments

/-- The chance that two given positions lie in a set of the profile. -/
lemma pair_rare {K : ℕ} (hK : ∀ i : S, K ≤ #{j | r j = r i}) (I : Finset S) {a b : S} (hab : a ≠ b) :
    #{J | Like r I J ∧ a ∈ J ∧ b ∈ J} * (K * (K - 1)) ≤ #I ^ 2 * #{J | Like r I J} := by
  let O : Finset (S × S) := {q | r q.1 = r a ∧ r q.2 = r b ∧ q.1 ≠ q.2}
  have cO : K * (K - 1) ≤ #O := by
    have : #O = ∑ i with r i = r a, #{j | r j = r b ∧ i ≠ j} := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := {i | r i = r a})]
      · refine sum_congr rfl fun i hi => ?_
        refine card_nbij' Prod.snd (fun j => (i, j)) ?_ ?_ ?_ ?_
        · intro q hq; simp only [O, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
          exact ⟨hq.1.2.1, by rw [← hq.2]; exact hq.1.2.2⟩
        · intro j hj; simp only [O, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, and_true] at hj hi ⊢
          exact ⟨hi, hj.1, hj.2⟩
        · intro q hq; simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hq; exact Prod.ext hq.2.symm rfl
        · intro j _; rfl
      · intro q hq; simp only [O, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢; exact hq.1
    rw [this]
    calc K * (K - 1) ≤ #{i | r i = r a} * (K - 1) := Nat.mul_le_mul_right _ (hK a)
      _ = ∑ i with r i = r a, (K - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        have : (univ.filter fun j => r j = r b ∧ i ≠ j) = (univ.filter fun j => r j = r b).erase i := by ext j; simp [and_comm, eq_comm]
        rw [this]
        have := pred_card_le_card_erase (s := ({j | r j = r b} : Finset S)) (a := i)
        have := hK b; omega
  have same : ∀ q ∈ O, #{J | Like r I J ∧ q.1 ∈ J ∧ q.2 ∈ J} = #{J | Like r I J ∧ a ∈ J ∧ b ∈ J} := by
    rintro ⟨a', b'⟩ hq
    simp only [O, mem_filter, mem_univ, true_and] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    let b1 := Equiv.swap a a' b
    have rs : ∀ u v : S, r u = r v → ∀ i, r (Equiv.swap u v i) = r i := by
      intro u v e i
      by_cases hu : i = u
      · rw [hu, Equiv.swap_apply_left, e]
      by_cases hv : i = v
      · rw [hv, Equiv.swap_apply_right, e]
      · rw [Equiv.swap_apply_of_ne_of_ne hu hv]
    have hb1 : r b1 = r b := rs a a' h1.symm b
    have nb1 : b1 ≠ a' := by
      intro q
      have : Equiv.swap a a' b = Equiv.swap a a' a := by rw [Equiv.swap_apply_left]; exact q
      exact hab ((Equiv.swap a a').injective this).symm
    let σ : Equiv.Perm S := (Equiv.swap a a').trans (Equiv.swap b1 b')
    have s1 : σ a = a' := by
      simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne nb1.symm h3
    have s2 : σ b = b' := by simp only [σ, Equiv.trans_apply]; exact Equiv.swap_apply_left _ _
    have s3 : ∀ i, r (σ i) = r i := fun i => by
      simp only [σ, Equiv.trans_apply]; rw [rs b1 b' (hb1.trans h2.symm), rs a a' h1.symm]
    symm
    refine card_equiv (push σ) fun J => ?_
    simp only [mem_filter, mem_univ, true_and, mem_push]
    rw [prof_push s3, ← s1, ← s2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  calc _ ≤ #{J | Like r I J ∧ a ∈ J ∧ b ∈ J} * #O := Nat.mul_le_mul_left _ cO
    _ = ∑ q ∈ O, #{J | Like r I J ∧ q.1 ∈ J ∧ q.2 ∈ J} := by rw [sum_congr rfl same, sum_const, smul_eq_mul, mul_comm]
    _ = ∑ J with Like r I J, #{q ∈ O | q.1 ∈ J ∧ q.2 ∈ J} := by
        simp only [card_filter, ← sum_filter, filter_filter]
        rw [sum_comm']
        intro q J; simp; tauto
    _ ≤ ∑ J with Like r I J, #I ^ 2 := by
        refine sum_le_sum fun J hJ => ?_
        have cJ : #J = #I := by
          rw [card_eq_sum_card_fiberwise (f := r) (t := univ.image r) fun _ _ => by simp,
            card_eq_sum_card_fiberwise (s := I) (f := r) (t := univ.image r) fun _ _ => by simp]
          exact sum_congr rfl fun o _ => ((mem_filter.1 hJ).2 o).symm
        rw [← cJ, sq, ← card_product]
        exact card_le_card fun q hq => mem_product.2 (mem_filter.1 hq).2
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The profile averages have a small variance. -/
theorem psi_small (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) {K : ℕ} (hK2 : 2 ≤ K) (hK : ∀ i : S, K ≤ #{j | r j = r i}) {I : Finset S} (hI : #I = h) :
    ∑ x, lam p x * psi h p f r I x ^ 2 ≤ (h : ℝ) ^ 4 / (K * (K - 1)) := by
  have k0 : (0 : ℝ) < K * (K - 1) := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    nlinarith
  have hh : (2 : ℝ) ≤ h := by exact_mod_cast BallsNormal.nonaffine_two hf
  have P0 := prof_pos r I
  have e1 : ∑ x, lam p x * psi h p f r I x ^ 2 = (∑ J with Like r I J, BallsGumbel.rho h p f #(J ∩ I)) / #{J | Like r I J} := by
    calc _ = ∑ x, lam p x * (psi h p f r I x * cell h p f I x) := by
          rw [← psi_mean (psi_inv I) I]; exact sum_congr rfl fun x _ => by rw [sq]
      _ = ∑ x, (∑ J with Like r I J, lam p x * (cell h p f J x * cell h p f I x)) / #{J | Like r I J} := by
          refine sum_congr rfl fun x _ => ?_
          unfold psi; rw [div_mul_eq_mul_div, mul_div_assoc', sum_mul, mul_sum]
      _ = _ := by
          rw [← sum_div, sum_comm]; congr 1
          refine sum_congr rfl fun J hJ => cell_cov p0 p1 hf ?_ hI
          rw [← hI, card_eq_sum_card_fiberwise (f := r) (t := univ.image r) fun _ _ => by simp,
            card_eq_sum_card_fiberwise (s := I) (f := r) (t := univ.image r) fun _ _ => by simp]
          exact sum_congr rfl fun o _ => ((mem_filter.1 hJ).2 o).symm
  have e2 : ∀ J : Finset S, BallsGumbel.rho h p f #(J ∩ I) ≤ ∑ q ∈ I.offDiag, if q.1 ∈ J ∧ q.2 ∈ J then (1 : ℝ) else 0 := by
    intro J
    by_cases c : #(J ∩ I) ≤ 1
    · have : BallsGumbel.rho h p f #(J ∩ I) = 0 := by unfold BallsGumbel.rho; rw [Icc_eq_empty (by omega)]; simp
      rw [this]; exact sum_nonneg fun q _ => by split_ifs <;> norm_num
    · have l : #(J ∩ I) ≤ h := by rw [← hI]; exact card_le_card inter_subset_right
      have r1 : BallsGumbel.rho h p f #(J ∩ I) ≤ 1 := by
        have := BallsGumbel.rho_le p0 p1 hf l
        have l' : (#(J ∩ I) : ℝ) ≤ h := by exact_mod_cast l
        have l'' : (1 : ℝ) ≤ #(J ∩ I) := by exact_mod_cast (by omega : 1 ≤ #(J ∩ I))
        have hh1 : (0 : ℝ) < h * (h - 1) := by nlinarith
        refine le_of_mul_le_mul_right (this.trans ?_) hh1
        nlinarith
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (not_le.1 c)
      rw [mem_inter] at ha hb
      refine r1.trans ?_
      have := single_le_sum (f := fun q : S × S => if q.1 ∈ J ∧ q.2 ∈ J then (1 : ℝ) else 0) (fun q _ => by split_ifs <;> norm_num)
        (mem_offDiag.2 ⟨ha.2, hb.2, hab⟩ : (a, b) ∈ I.offDiag)
      simpa [ha.1, hb.1] using this
  rw [e1, div_le_div_iff₀ P0 k0]
  calc _ ≤ (∑ J with Like r I J, ∑ q ∈ I.offDiag, if q.1 ∈ J ∧ q.2 ∈ J then (1 : ℝ) else 0) * (K * (K - 1)) := by
        gcongr with J hJ; exact e2 J
    _ = ∑ q ∈ I.offDiag, (#{J | Like r I J ∧ q.1 ∈ J ∧ q.2 ∈ J} : ℝ) * (K * (K - 1)) := by
        rw [sum_comm, sum_mul]
        refine sum_congr rfl fun q _ => ?_
        rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ q ∈ I.offDiag, (h : ℝ) ^ 2 * #{J | Like r I J} := by
        refine sum_le_sum fun q hq => ?_
        have := pair_rare hK I (mem_offDiag.1 hq).2.2
        have t : ((K * (K - 1) : ℕ) : ℝ) = K * (K - 1) := by rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
        rw [← t, ← hI]; exact_mod_cast this
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have : (#I.offDiag : ℝ) ≤ (h : ℝ) ^ 2 := by
          rw [offDiag_card, hI]; have : h * h - h ≤ h ^ 2 := by rw [sq]; exact Nat.sub_le _ _
          exact_mod_cast this
        calc _ ≤ (h : ℝ) ^ 2 * ((h : ℝ) ^ 2 * #{J | Like r I J}) := by gcongr
          _ = _ := by ring

end BallsSlice
