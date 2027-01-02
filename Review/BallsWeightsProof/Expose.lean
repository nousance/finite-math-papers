module

public import Review.BallsWeightsProof.Side
public import Review.BallsWeightsProof.Names
public import Review.BallsSignsProof.Agree

@[expose] public section

/-! The letters on the endpoints of a largest matching are exposed first. -/

noncomputable section
namespace BallsWeights
open Finset BallsBalance
open scoped Classical

variable {r n : ℕ}

theorem poly_bound (k : ℕ) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) : ∃ D : ℝ, 0 < D ∧ ∀ l : ℕ, q ^ l * ((l : ℝ) + 1) ^ k ≤ D := by
  set d := -Real.log q with hd
  have d0 : 0 < d := by have := Real.log_neg q0 q1; linarith
  refine ⟨(1 / d) ^ k * k.factorial * Real.exp d, by positivity, fun l => ?_⟩
  have h := Real.pow_div_factorial_le_exp (d * ((l : ℝ) + 1)) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h
  have e : q ^ l = Real.exp (-(d * l)) := by
    conv_lhs => rw [show q = Real.exp (-d) by rw [hd, neg_neg, Real.exp_log q0]]
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc q ^ l * ((l : ℝ) + 1) ^ k = q ^ l * ((1 / d) ^ k * (d * ((l : ℝ) + 1)) ^ k) := by
        rw [← mul_pow]; congr 2; field_simp
    _ ≤ q ^ l * ((1 / d) ^ k * (Real.exp (d * ((l : ℝ) + 1)) * k.factorial)) := by gcongr
    _ = (1 / d) ^ k * k.factorial * (Real.exp (-(d * l)) * Real.exp (d * ((l : ℝ) + 1))) := by rw [e]; ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- The pairs of lists compatible with H. -/
def good (S T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) : Finset (Lists n r) :=
  {p ∈ (Fintype.piFinset fun _ => S) ×ˢ (Fintype.piFinset fun _ => T) | ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0}

def cut (R : Finset (Fin n)) (x : Fin n → Fin r → ℕ) : Fin n → Fin r → ℕ := fun i => if i ∈ R then x i else 0

def exposed (R : Finset (Fin n)) (S : Finset (Fin r → ℕ)) : Finset (Fin n → Fin r → ℕ) :=
  Fintype.piFinset fun i => if i ∈ R then S else {0}

/-- The list left to row i. -/
def rowList (S : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (R C : Finset (Fin n)) (e : Lists n r) (i : Fin n) :
    Finset (Fin r → ℕ) := if i ∈ R then {e.1 i} else S.filter fun x => ∀ j ∈ C, (i, j) ∈ H → x ⬝ᵥ e.2 j = 0

def colList (T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (R C : Finset (Fin n)) (e : Lists n r) (j : Fin n) :
    Finset (Fin r → ℕ) := if j ∈ C then {e.2 j} else T.filter fun y => ∀ i ∈ R, (i, j) ∈ H → e.1 i ⬝ᵥ y = 0

def inner (S T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (R C : Finset (Fin n)) : Finset (Lists n r) :=
  {e ∈ exposed R S ×ˢ exposed C T | ∀ i ∈ R, ∀ j ∈ C, (i, j) ∈ H → e.1 i ⬝ᵥ e.2 j = 0}

theorem expose (S T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (R C : Finset (Fin n))
    (cover : ∀ e ∈ H, e.1 ∈ R ∨ e.2 ∈ C) (P₁ P₂ : (Fin n → Fin r → ℕ) → Prop) :
    #{p ∈ good S T H | P₁ p.1 ∧ P₂ p.2} = ∑ e ∈ inner S T H R C,
      #{x ∈ Fintype.piFinset (rowList S H R C e) | P₁ x} * #{y ∈ Fintype.piFinset (colList T H R C e) | P₂ y} := by
  have maps : ∀ p ∈ ({p ∈ good S T H | P₁ p.1 ∧ P₂ p.2} : Finset (Lists n r)), ((cut R p.1, cut C p.2) : Lists n r) ∈ inner S T H R C := by
    intro p hp
    obtain ⟨m, v⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨m1, m2⟩ := mem_product.mp m
    rw [Fintype.mem_piFinset] at m1 m2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Fintype.mem_piFinset.mpr fun i => ?_⟩, ?_⟩
    · by_cases h : i ∈ R
      · simp only [cut, h, if_true]; exact m1 i
      · simp [cut, h]
    · by_cases h : i ∈ C
      · simp only [cut, h, if_true]; exact m2 i
      · simp [cut, h]
    · intro i hi j hj h; simp only [cut, hi, hj, if_true]; exact v (i, j) h
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun e he => ?_
  rw [← card_product]
  congr 1
  obtain ⟨me, int⟩ := mem_filter.mp he
  obtain ⟨e1, e2⟩ := mem_product.mp me
  rw [exposed, Fintype.mem_piFinset] at e1 e2
  ext p
  rw [mem_filter, mem_filter, mem_product, mem_filter, mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset,
    good, mem_filter, mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨⟨⟨m1, m2⟩, v⟩, h1, h2⟩, ce⟩
    have c1 : ∀ i ∈ R, e.1 i = p.1 i := fun i hi => by rw [← ce]; simp [cut, hi]
    have c2 : ∀ i ∈ C, e.2 i = p.2 i := fun i hi => by rw [← ce]; simp [cut, hi]
    refine ⟨⟨fun i => ?_, h1⟩, ⟨fun j => ?_, h2⟩⟩
    · unfold rowList; split_ifs with h
      · rw [mem_singleton, c1 i h]
      · exact mem_filter.mpr ⟨m1 i, fun j hj hh => by rw [c2 j hj]; exact v (i, j) hh⟩
    · unfold colList; split_ifs with h
      · rw [mem_singleton, c2 j h]
      · exact mem_filter.mpr ⟨m2 j, fun i hi hh => by rw [c1 i hi]; exact v (i, j) hh⟩
  · rintro ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩
    have c1 : ∀ i ∈ R, p.1 i = e.1 i := fun i hi => by
      have := m1 i; unfold rowList at this; rw [if_pos hi] at this; exact mem_singleton.mp this
    have c2 : ∀ i ∈ C, p.2 i = e.2 i := fun i hi => by
      have := m2 i; unfold colList at this; rw [if_pos hi] at this; exact mem_singleton.mp this
    have d1 : ∀ i ∉ R, p.1 i ∈ S ∧ ∀ j ∈ C, (i, j) ∈ H → p.1 i ⬝ᵥ e.2 j = 0 := fun i hi => by
      have := m1 i; unfold rowList at this; rw [if_neg hi] at this; exact mem_filter.mp this
    have d2 : ∀ j ∉ C, p.2 j ∈ T ∧ ∀ i ∈ R, (i, j) ∈ H → e.1 i ⬝ᵥ p.2 j = 0 := fun j hj => by
      have := m2 j; unfold colList at this; rw [if_neg hj] at this; exact mem_filter.mp this
    refine ⟨⟨⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩, h1, h2⟩, ?_⟩
    · by_cases h : i ∈ R
      · rw [c1 i h]; have := e1 i; rwa [if_pos h] at this
      · exact (d1 i h).1
    · by_cases h : j ∈ C
      · rw [c2 j h]; have := e2 j; rwa [if_pos h] at this
      · exact (d2 j h).1
    · rintro ⟨i, j⟩ hh
      by_cases hi : i ∈ R
      · by_cases hj : j ∈ C
        · simp only; rw [c1 i hi, c2 j hj]; exact int i hi j hj hh
        · simp only; rw [c1 i hi]; exact (d2 j hj).2 i hi hh
      · have hj : j ∈ C := (cover _ hh).resolve_left hi
        simp only; rw [c2 j hj]; exact (d1 i hi).2 j hj hh
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · by_cases h : i ∈ R
        · simp only [cut, h, if_true]; exact c1 i h
        · have := e1 i; rw [if_neg h, mem_singleton] at this; simp only [cut, h, if_false]; exact this.symm
      · by_cases h : i ∈ C
        · simp only [cut, h, if_true]; exact c2 i h
        · have := e2 i; rw [if_neg h, mem_singleton] at this; simp only [cut, h, if_false]; exact this.symm

/-- The exposed letters satisfy the edges of the matching. -/
theorem inner_card {S T : Finset (Fin r → ℕ)} (bad : ∃ x ∈ S, ∃ y ∈ T, x ⬝ᵥ y ≠ 0) {H M : Finset (Fin n × Fin n)}
    (sub : M ⊆ H) {K : ℕ} (hK : K = #S * #T) (K1 : 1 ≤ K) :
    (#(inner S T H (M.image Prod.fst) (M.image Prod.snd)) : ℝ) ≤ (K : ℝ) ^ #M * (1 - 1 / (K : ℝ)) ^ #M := by
  set Pr := (S ×ˢ T).filter fun z => z.1 ⬝ᵥ z.2 = 0
  have small : #Pr + 1 ≤ K := by
    obtain ⟨x, hx, y, hy, h⟩ := bad
    rw [hK, ← card_product]
    exact card_lt_card (filter_ssubset.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, h⟩)
  have le : #(inner S T H (M.image Prod.fst) (M.image Prod.snd)) ≤ #(Fintype.piFinset fun _ : M => Pr) := by
    refine card_le_card_of_injOn (fun e k => (e.1 k.1.1, e.2 k.1.2)) ?_ ?_
    · intro e he
      obtain ⟨me, int⟩ := mem_filter.mp he
      obtain ⟨e1, e2⟩ := mem_product.mp me
      rw [exposed, Fintype.mem_piFinset] at e1 e2
      rw [mem_coe, Fintype.mem_piFinset]; intro k
      have a := mem_image_of_mem Prod.fst k.2
      have b := mem_image_of_mem Prod.snd k.2
      have h1 := e1 k.1.1; rw [if_pos a] at h1
      have h2 := e2 k.1.2; rw [if_pos b] at h2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, int _ a _ b (sub k.2)⟩
    · intro e he e' he' eq
      obtain ⟨e1, e2⟩ := mem_product.mp (mem_filter.mp he).1
      obtain ⟨e1', e2'⟩ := mem_product.mp (mem_filter.mp he').1
      rw [exposed, Fintype.mem_piFinset] at e1 e2 e1' e2'
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · by_cases h : i ∈ M.image Prod.fst
        · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
          exact congrArg Prod.fst (congrFun eq ⟨k, hk⟩)
        · have a := e1 i; have b := e1' i; rw [if_neg h, mem_singleton] at a b; rw [a, b]
      · by_cases h : i ∈ M.image Prod.snd
        · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
          exact congrArg Prod.snd (congrFun eq ⟨k, hk⟩)
        · have a := e2 i; have b := e2' i; rw [if_neg h, mem_singleton] at a b; rw [a, b]
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe] at le
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  rw [← mul_pow, mul_sub, mul_one_div_cancel K0.ne', mul_one]
  have : (#Pr : ℝ) ≤ K - 1 := by
    have : (#Pr : ℝ) + 1 ≤ K := by exact_mod_cast small
    linarith
  calc _ ≤ ((#Pr : ℝ)) ^ #M := by exact_mod_cast le
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) this _

/-- The product of the sizes of the lists. -/
theorem list_prod {S : Finset (Fin r → ℕ)} {R : Finset (Fin n)} (F : Fin n → Finset (Fin r → ℕ)) (sub : ∀ i, F i ⊆ S)
    (one : ∀ i ∈ R, #(F i) = 1) {K : ℕ} (K1 : 1 ≤ K) (s1 : 1 ≤ #S) (hK : #S ≤ K) :
    ∏ i, (#(F i) : ℝ) ≤ (#S : ℝ) ^ (n - #R) * (1 - 1 / (K : ℝ)) ^ #{i | i ∉ R ∧ F i ≠ S} := by
  have sR : (1 : ℝ) ≤ #S := by exact_mod_cast s1
  have KR : (#S : ℝ) ≤ K := by exact_mod_cast hK
  have q0 : 0 ≤ 1 - 1 / (K : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  calc ∏ i, (#(F i) : ℝ) ≤ ∏ i, ((if i ∈ Rᶜ then (#S : ℝ) else 1) * if i ∈ ({i | i ∉ R ∧ F i ≠ S} : Finset (Fin n)) then 1 - 1 / (K : ℝ) else 1) := by
        apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro i _
        by_cases h : i ∈ R
        · simp [h, one i h]
        · by_cases h' : F i = S
          · simp [h, h']
          · have lt := card_lt_card (lt_of_le_of_ne (sub i) h')
            have lt' : (#(F i) : ℝ) + 1 ≤ #S := by exact_mod_cast lt
            simp only [mem_compl, h, not_false_eq_true, if_true, mem_filter, mem_univ, true_and, h', ne_eq, and_self]
            have : (#S : ℝ) * (1 / K) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; exact KR
            linarith
    _ = _ := by
        rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, card_compl, Fintype.card_fin, prod_ite_mem,
          univ_inter, prod_const]

end BallsWeights
