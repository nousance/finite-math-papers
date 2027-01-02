module

public import Review.BallsNormalProof.Rare

@[expose] public section

/-! # Scores that depend only on the number of ones -/

noncomputable section
namespace BallsNormal
open Finset
open scoped Classical

/-- The mean of F(B) for B binomial with parameters h and p. -/
def bern (h : ℕ) (p : ℝ) (F : ℕ → ℝ) : ℝ := ∑ t ∈ range (h + 1), (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * F t

/-- The coefficient of the product of j standardized bits. -/
def coef (h : ℕ) (p : ℝ) (G : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ x : Finset (Fin h), lam p x * G #x * chi p (univ.filter fun i : Fin h => i.val < j) x

variable {S : Type} [Fintype S]

lemma lam_eq (p : ℝ) (x : Finset S) : lam p x = p ^ #x * (1 - p) ^ (Fintype.card S - #x) := by
  unfold lam
  rw [prod_ite, prod_const, prod_const]
  congr 2
  · congr 1; ext; simp
  · have := card_filter_add_card_filter_not (s := (univ : Finset S)) (fun i => i ∈ x)
    rw [card_univ] at this
    have e : #{i | i ∈ x} = #x := by congr 1; ext; simp
    omega

lemma mean_words (p : ℝ) (F : ℕ → ℝ) : ∑ x : Finset S, lam p x * F #x = bern (Fintype.card S) p F := by
  simp only [lam_eq]
  rw [← powerset_univ, Finset.sum_powerset_apply_card (fun t => p ^ t * (1 - p) ^ (Fintype.card S - t) * F t)]
  unfold bern
  rw [card_univ]
  exact sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring

lemma coef_eq (p : ℝ) (G : ℕ → ℝ) (A : Finset S) :
    ∑ x : Finset S, lam p x * G #x * chi p A x = coef (Fintype.card S) p G #A := by
  have hA : #A ≤ Fintype.card S := card_le_univ A
  have c : Fintype.card {i // i ∈ A} = Fintype.card {i : Fin (Fintype.card S) // i.val < #A} := by
    rw [Fintype.card_coe, Fintype.card_subtype]
    rw [Fin.card_filter_val_lt]; omega
  let e0 := Fintype.equivOfCardEq c
  let s0 := Fintype.equivFin S
  obtain ⟨e, he⟩ : ∃ e : S ≃ Fin (Fintype.card S), ∀ i, i ∈ A ↔ (e i).val < #A := by
    let e1 : {i : Fin (Fintype.card S) // s0.symm i ∈ A} ≃ {i : Fin (Fintype.card S) // i.val < #A} :=
      (s0.symm.subtypeEquiv fun i => Iff.rfl).trans e0
    refine ⟨s0.trans e1.extendSubtype, fun i => ?_⟩
    constructor
    · intro hi
      exact e1.extendSubtype_mem (s0 i) (by simpa using hi)
    · intro hi
      by_contra hn
      exact e1.extendSubtype_not_mem (s0 i) (by simpa using hn) hi
  unfold coef
  rw [← Equiv.sum_comp (Equiv.finsetCongr e)]
  refine sum_congr rfl fun x _ => ?_
  have m : ∀ i, e i ∈ x.map e.toEmbedding ↔ i ∈ x := fun i => by simp
  rw [Equiv.finsetCongr_apply, card_map]
  congr 1
  · congr 1
    unfold lam
    rw [← Equiv.prod_comp e]
    exact prod_congr rfl fun i _ => by simp only [m]
  · unfold chi
    refine prod_bij (fun i _ => e i) ?_ ?_ ?_ ?_
    · intro i hi; simpa using (he i).1 hi
    · intro i _ j _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, (he _).2 (by simpa using hj), by simp⟩
    · intro i _; simp only [m]

/-- The expansion in products of standardized bits. -/
lemma expand {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (G : ℕ → ℝ) (y : Finset S) :
    G #y = ∑ A : Finset S, coef (Fintype.card S) p G #A * chi p A y := by
  have h := inversion p0 p1 (fun x => lam p x * G #x) y
  have h2 := mul_left_cancel₀ (lam_pos p0 p1 y).ne' h
  rw [h2]
  refine sum_congr rfl fun A _ => ?_
  rw [← coef_eq]; rfl

lemma coef_zero (h : ℕ) (p : ℝ) (G : ℕ → ℝ) : coef h p G 0 = bern h p G := by
  have := mean_words (S := Fin h) p G
  rw [Fintype.card_fin] at this
  rw [← this]; unfold coef chi; simp

lemma coef_one {h : ℕ} {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (G : ℕ → ℝ)
    (hG : bern h p (fun t => G t * (t - h * p)) = 0) (hG0 : bern h p G = 0) (h0 : 0 < h) : coef h p G 1 = 0 := by
  have e : ∀ i : Fin h, ∑ x : Finset (Fin h), lam p x * G #x * chi p {i} x = coef h p G 1 := by
    intro i
    have := coef_eq (S := Fin h) p G {i}
    rwa [Fintype.card_fin, card_singleton] at this
  have h1 : (h : ℝ) * coef h p G 1 = ∑ i : Fin h, ∑ x : Finset (Fin h), lam p x * G #x * chi p {i} x := by
    simp only [e]; simp
  have z := bit_mean p0 p1
  have h2 : ∀ x : Finset (Fin h), ∑ i, chi p {i} x = (bit p True - bit p False) * (#x - h * p) := by
    intro x
    have : ∀ i, chi p {i} x = bit p False + if i ∈ x then bit p True - bit p False else 0 := by
      intro i; unfold chi; rw [prod_singleton]
      by_cases hi : i ∈ x <;> simp [hi]
    simp only [this]
    rw [sum_add_distrib, ← sum_filter]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : #{i | i ∈ x} = #x := by congr 1; ext; simp
    rw [e]
    linear_combination (h : ℝ) * z
  have h3 : (h : ℝ) * coef h p G 1 = 0 := by
    rw [h1, sum_comm]
    simp only [← mul_sum, h2]
    have := mean_words (S := Fin h) p (fun t => G t * (t - h * p))
    rw [Fintype.card_fin, hG] at this
    calc _ = (bit p True - bit p False) * ∑ x : Finset (Fin h), lam p x * (G #x * (#x - h * p)) := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [this, mul_zero]
  exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast h0.ne')

/-- On the lines S the score of the lines I is a combination of products with at least two bits. -/
lemma expand_sub {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {h : ℕ} (h0 : 0 < h) (G : ℕ → ℝ)
    (hG : bern h p (fun t => G t * (t - h * p)) = 0) (hG0 : bern h p G = 0) (I : Finset S) (hI : #I = h)
    (y : Finset S) : G #(I ∩ y) = ∑ A : Free S, (if A.1 ⊆ I then coef h p G #A.1 else 0) * chi p A.1 y := by
  have cI : Fintype.card I = h := by rw [Fintype.card_coe, hI]
  have h1 := expand (S := I) p0 p1 G (univ.filter fun i : I => i.1 ∈ y)
  have e1 : #(univ.filter fun i : I => i.1 ∈ y) = #(I ∩ y) := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1; ext i; simp [and_comm]
  rw [e1, cI] at h1
  rw [h1]
  have e2 : ∑ A : Finset S, (if A ⊆ I then coef h p G #A else 0) * chi p A y =
      ∑ A : Free S, (if A.1 ⊆ I then coef h p G #A.1 else 0) * chi p A.1 y := by
    rw [split_cells (fun A => (if A ⊆ I then coef h p G #A else 0) * chi p A y)]
    simp only [card_empty, card_singleton, coef_zero, hG0, coef_one p0 p1 G hG hG0 h0]
    simp
  rw [← e2]
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun A => univ.filter fun i : I => i.1 ∈ A) (fun A => A.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
  · intro A _; exact mem_univ _
  · intro A _
    refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩
    obtain ⟨a, _, rfl⟩ := mem_map.1 hi; exact a.2
  · intro A hA
    have hA := (mem_filter.1 hA).2
    ext i; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hi; exact ⟨⟨i, hA hi⟩, hi, rfl⟩
  · intro A _; ext i; simp
  · intro A hA
    have hA := (mem_filter.1 hA).2
    have e3 : A = (univ.filter fun i : I => i.1 ∈ A).map (Function.Embedding.subtype _) := by
      ext i; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
      constructor
      · intro hi; exact ⟨⟨i, hA hi⟩, hi, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    have c : #A = #(univ.filter fun i : I => i.1 ∈ A) := by
      conv_lhs => rw [e3]
      rw [card_map]
    rw [← c]
    congr 1
    unfold chi
    conv_lhs => rw [e3]
    rw [prod_map]
    exact prod_congr rfl fun i _ => by simp

end BallsNormal
