module

public import Review.DiagonalFourthProof.Signs

@[expose] public section

/-! # The two random choices together -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset
open scoped Classical

variable {κ α X : Type} [Fintype κ] [Fintype α] [DecidableEq α] [Fintype X] [DecidableEq X]

/-- An entry of G^T G. -/
def gram (G : κ → α → ℝ) (l l' : α) : ℝ := ∑ k, G k l * G k l'

/-- The quadratic forms of the balanced signs A a on I a, without their diagonal parts. -/
def quad (G : κ → α → ℝ) (I A : X → Finset α) : ℝ :=
  ∑ a, (∑ k, (∑ l ∈ I a, sg (decide (l ∈ A a)) * G k l) ^ 2 - ∑ l ∈ I a, gram G l l)

/-- The difference of two columns of G at the pair j. -/
def dif (G : κ → α → ℝ) {I : Finset α} {k : ℕ} (e : Fin k × Bool ≃ {l // l ∈ I}) (j : Fin k) (i : κ) : ℝ :=
  G i (e (j, true)) - G i (e (j, false))

lemma through (I : Finset α) {k : ℕ} (e : Fin k × Bool ≃ {l // l ∈ I}) (f : α → ℝ) :
    ∑ l ∈ I, f l = ∑ j, (f (e (j, true)) + f (e (j, false))) := by
  rw [← sum_coe_sort I, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by rw [Fintype.sum_bool]

lemma quad_code (G : κ → α → ℝ) (I : X → Finset α) (k : X → ℕ) (x : ∀ a, Code (I a) (k a)) :
    quad G I (fun a => half (x a)) = ∑ a, ∑ i, (∑ j, dif G (x a).1 j i * sg ((x a).2 j)) ^ 2 -
      ∑ a, ∑ i, ∑ j, dif G (x a).1 j i ^ 2 - 2 * ∑ a, paired (gram G) (x a).1 := by
  unfold quad
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro a _
  have e1 : ∀ i, ∑ l ∈ I a, sg (decide (l ∈ half (x a))) * G i l = ∑ j, dif G (x a).1 j i * sg ((x a).2 j) := by
    intro i
    rw [through (I a) (x a).1]
    apply sum_congr rfl; intro j _
    simp only [mem_half]
    unfold dif sg
    cases (x a).2 j <;> simp <;> ring
  have e2 : ∑ l ∈ I a, gram G l l = ∑ i, ∑ j, dif G (x a).1 j i ^ 2 + 2 * paired (gram G) (x a).1 := by
    rw [through (I a) (x a).1]
    unfold paired gram dif
    rw [sum_comm (s := univ (α := κ)), mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [e1, e2]; ring

/-- The matrix of the forms in independent signs. -/
def big (G : κ → α → ℝ) {I : X → Finset α} {k : X → ℕ} (e : ∀ a, (Fin (k a) × Bool ≃ {l // l ∈ I a})) :
    Matrix (X × κ) (Σ a, Fin (k a)) ℝ :=
  Matrix.of fun p q => if q.1 = p.1 then dif G (e q.1) q.2 p.2 else 0

lemma big_sum (G : κ → α → ℝ) {I : X → Finset α} {k : X → ℕ} (e : ∀ a, (Fin (k a) × Bool ≃ {l // l ∈ I a}))
    (x : (Σ a, Fin (k a)) → ℝ) (p : X × κ) : ∑ q, big G e p q * x q = ∑ j, dif G (e p.1) j p.2 * x ⟨p.1, j⟩ := by
  rw [Fintype.sum_sigma, sum_eq_single p.1]
  · exact sum_congr rfl fun j _ => by simp [big]
  · intro b _ h; exact sum_eq_zero fun j _ => by simp [big, h]
  · intro h; exact absurd (mem_univ _) h

lemma big_sq (G : κ → α → ℝ) {I : X → Finset α} {k : X → ℕ} (e : ∀ a, (Fin (k a) × Bool ≃ {l // l ∈ I a})) (p : X × κ) :
    ∑ q, big G e p q ^ 2 = ∑ j, dif G (e p.1) j p.2 ^ 2 := by
  rw [Fintype.sum_sigma, sum_eq_single p.1]
  · exact sum_congr rfl fun j _ => by simp [big]
  · intro b _ h; exact sum_eq_zero fun j _ => by simp [big, h]
  · intro h; exact absurd (mem_univ _) h

/-- The operator norm. -/
lemma big_op {G : κ → α → ℝ} {p : ℝ} (hp : ∀ x : α → ℝ, ∑ i, (∑ l, G i l * x l) ^ 2 ≤ p * ∑ l, x l ^ 2)
    {I : X → Finset α} {k : X → ℕ} (e : ∀ a, (Fin (k a) × Bool ≃ {l // l ∈ I a})) (x : (Σ a, Fin (k a)) → ℝ) :
    ∑ b, (∑ q, big G e b q * x q) ^ 2 ≤ 2 * p * ∑ q, x q ^ 2 := by
  simp only [big_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_sigma, mul_sum]
  apply sum_le_sum; intro a _
  let z : α → ℝ := fun l => if h : l ∈ I a then (let c := (e a).symm ⟨l, h⟩; sg c.2 * x ⟨a, c.1⟩) else 0
  have zv : ∀ j b, z (e a (j, b)) = sg b * x ⟨a, j⟩ := by
    intro j b
    have : ((e a (j, b) : α)) ∈ I a := (e a (j, b)).2
    simp only [z, this, dif_pos, Subtype.coe_eta, Equiv.symm_apply_apply]
  have out : ∀ l, l ∉ I a → z l = 0 := by intro l h; simp only [z, h, dif_neg, not_false_iff]
  have tr : ∀ f : α → ℝ, (∀ l, l ∉ I a → f l = 0) → ∑ l, f l = ∑ j, (f (e a (j, true)) + f (e a (j, false))) := by
    intro f hf
    rw [← through (I a) (e a)]
    exact (sum_subset (subset_univ _) fun l _ h => hf l h).symm
  have h := hp z
  rw [tr (fun l => z l ^ 2) (fun l h => by rw [out l h]; norm_num)] at h
  have e1 : ∀ i, ∑ l, G i l * z l = ∑ j, dif G (e a) j i * x ⟨a, j⟩ := by
    intro i
    rw [tr (fun l => G i l * z l) (fun l h => by rw [out l h, mul_zero])]
    exact sum_congr rfl fun j _ => by rw [zv, zv]; unfold dif sg; simp; ring
  simp only [e1, zv] at h
  refine h.trans (le_of_eq ?_)
  have : ∀ j, (sg true * x ⟨a, j⟩) ^ 2 + (sg false * x ⟨a, j⟩) ^ 2 = 2 * x ⟨a, j⟩ ^ 2 := by intro j; unfold sg; simp; ring
  simp only [this, ← mul_sum]; ring

/-- The Frobenius norm. -/
lemma big_frob {G : κ → α → ℝ} {Φ : ℝ} (hΦ : ∑ l, ∑ l', gram G l l' ^ 2 ≤ Φ)
    {I : X → Finset α} {k : X → ℕ} (e : ∀ a, (Fin (k a) × Bool ≃ {l // l ∈ I a})) :
    ∑ q, ∑ q', (∑ b, big G e b q * big G e b q') ^ 2 ≤ 4 * Fintype.card X * Φ := by
  have ent : ∀ a a' (j : Fin (k a)) (j' : Fin (k a')), ∑ b, big G e b ⟨a, j⟩ * big G e b ⟨a', j'⟩ =
      if a' = a then ∑ i, dif G (e a) j i * dif G (e a') j' i else 0 := by
    intro a a' j j'
    rw [Fintype.sum_prod_type, sum_eq_single a]
    · split_ifs with h
      · exact sum_congr rfl fun i _ => by simp [big, h]
      · exact sum_eq_zero fun i _ => by simp [big, h]
    · intro b _ h; exact sum_eq_zero fun i _ => by simp [big, h.symm]
    · intro h; exact absurd (mem_univ _) h
  rw [Fintype.sum_sigma]
  have each : ∀ a, ∑ j : Fin (k a), ∑ q', (∑ b, big G e b ⟨a, j⟩ * big G e b q') ^ 2 ≤ 4 * Φ := by
    intro a
    have s1 : ∀ j : Fin (k a), ∑ q', (∑ b, big G e b ⟨a, j⟩ * big G e b q') ^ 2 = ∑ j', (∑ i, dif G (e a) j i * dif G (e a) j' i) ^ 2 := by
      intro j
      rw [Fintype.sum_sigma, sum_eq_single a]
      · exact sum_congr rfl fun j' _ => by rw [ent, ite_eq_left rfl]
      · intro b _ h; exact sum_eq_zero fun j' _ => by rw [ent, ite_eq_right h]; norm_num
      · intro h; exact absurd (mem_univ _) h
    simp only [s1]
    have s2 : ∀ j j', (∑ i, dif G (e a) j i * dif G (e a) j' i) ^ 2 ≤
        4 * ((gram G (e a (j, true)) (e a (j', true)) ^ 2 + gram G (e a (j, true)) (e a (j', false)) ^ 2) +
          (gram G (e a (j, false)) (e a (j', true)) ^ 2 + gram G (e a (j, false)) (e a (j', false)) ^ 2)) := by
      intro j j'
      have : ∑ i, dif G (e a) j i * dif G (e a) j' i = gram G (e a (j, true)) (e a (j', true)) - gram G (e a (j, true)) (e a (j', false)) -
          gram G (e a (j, false)) (e a (j', true)) + gram G (e a (j, false)) (e a (j', false)) := by
        unfold gram dif
        rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [this]
      set x := gram G (e a (j, true)) (e a (j', true))
      set y := gram G (e a (j, true)) (e a (j', false))
      set z := gram G (e a (j, false)) (e a (j', true))
      set w := gram G (e a (j, false)) (e a (j', false))
      nlinarith [sq_nonneg (x + y), sq_nonneg (x + z), sq_nonneg (x - w), sq_nonneg (y - z), sq_nonneg (y + w), sq_nonneg (z + w)]
    refine (sum_le_sum fun j _ => sum_le_sum fun j' _ => s2 j j').trans ?_
    have s3 : ∑ l ∈ I a, ∑ l' ∈ I a, gram G l l' ^ 2 ≤ Φ := by
      refine le_trans ?_ hΦ
      refine (sum_le_sum fun l _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left s3 (by norm_num : (0 : ℝ) ≤ 4))
    rw [through (I a) (e a)]
    simp only [through (I a) (e a), ← mul_sum, ← sum_add_distrib]
  refine (sum_le_sum fun a _ => each a).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

end DiagonalFourth
