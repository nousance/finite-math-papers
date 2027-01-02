module

public import Review.DiagonalFourthProof.Classes
public import Review.DiagonalFourthProof.Combine

@[expose] public section

/-! # Averages over the placement of the rows -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset DiagonalMoment
open DiagonalIdentities (Regular w g F)
open scoped Classical Nat

variable {m n d e : ℕ} {X κ : Type} [Fintype X] [Fintype κ]

/-- The sum of T - D over the pairs and the other rows. -/
def tri (f : Fin m → Fin m → Fin m → ℝ) (ρ : (X ⊕ X) ⊕ κ ≃ Fin m) : ℝ :=
  ∑ a : X, ∑ c : κ, f (ρ (.inl (.inl a))) (ρ (.inl (.inr a))) (ρ (.inr c))

/-- The centered other rows. -/
def rest (δ : ℝ) (ρ : (X ⊕ X) ⊕ κ ≃ Fin m) (H : Fin m → Fin n → Bool) (c : κ) (l : Fin n) : ℝ := w δ H (ρ (.inr c)) l

lemma tri_quad (δ : ℝ) (ρ : (X ⊕ X) ⊕ κ ≃ Fin m) (H : Fin m → Fin n → Bool) :
    tri (F δ H) ρ = quad (rest δ ρ H) (dif' ρ H) (sel ρ H) := by
  unfold tri quad
  apply sum_congr rfl; intro a _
  have e1 : ∀ c : κ, g δ H (ρ (.inl (.inl a))) (ρ (.inr c)) - g δ H (ρ (.inl (.inr a))) (ρ (.inr c)) =
      ∑ l ∈ dif' ρ H a, sg (decide (l ∈ sel ρ H a)) * rest δ ρ H c l := by
    intro c
    unfold g rest
    rw [← sum_sub_distrib, ← sum_subset (subset_univ (dif' ρ H a))]
    · apply sum_congr rfl; intro l hl
      have h := (mem_dif ρ).1 hl
      have s : l ∈ sel ρ H a ↔ H (ρ (.inl (.inl a))) l = true := by unfold sel; rw [mem_filter]; exact and_iff_right hl
      simp only [s]
      unfold w sg
      revert h; cases H (ρ (.inl (.inl a))) l <;> cases H (ρ (.inl (.inr a))) l <;> simp <;> ring
    · intro l _ hl
      rw [mem_dif, not_not] at hl
      unfold w; rw [hl]; ring
  have e2 : ∑ c : κ, ∑ l with H (ρ (.inl (.inl a))) l ≠ H (ρ (.inl (.inr a))) l, w δ H (ρ (.inr c)) l ^ 2 =
      ∑ l ∈ dif' ρ H a, gram (rest δ ρ H) l l := by
    rw [sum_comm]
    have : (univ.filter fun l => H (ρ (.inl (.inl a))) l ≠ H (ρ (.inl (.inr a))) l) = dif' ρ H a := by
      ext l; rw [mem_filter, mem_dif]; simp
    rw [this]
    unfold gram rest
    exact sum_congr rfl fun l _ => sum_congr rfl fun c _ => pow_two _
  unfold F
  rw [sum_sub_distrib, e2]
  congr 1
  exact sum_congr rfl fun c _ => by rw [e1]

/-! ## All placements -/

lemma move3 {β : Type} [DecidableEq β] {x y z x' y' z' : β} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) (h1' : x' ≠ y') (h2' : x' ≠ z') (h3' : y' ≠ z') :
    ∃ τ : Equiv.Perm β, τ x = x' ∧ τ y = y' ∧ τ z = z' := by
  obtain ⟨τ, t1, t2⟩ := move h1 h1'
  refine ⟨Equiv.swap (τ z) z' * τ, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, t1]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h2 (τ.injective (by rw [t1, e]))) h2'
  · rw [Equiv.Perm.mul_apply, t2]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h3 (τ.injective (by rw [t2, e]))) h3'
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Sum over distinct triples. -/
def triples (f : Fin m → Fin m → Fin m → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0

lemma triples_perm (f : Fin m → Fin m → Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : triples (fun i j k => f (σ i) (σ j) (σ k)) = triples f := by
  unfold triples
  symm
  rw [← Equiv.sum_comp σ]
  apply sum_congr rfl; intro i _
  rw [← Equiv.sum_comp σ]
  apply sum_congr rfl; intro j _
  rw [← Equiv.sum_comp σ]
  exact sum_congr rfl fun k _ => by simp [σ.injective.eq_iff]

lemma triples_one : triples (fun _ _ _ => 1 : Fin m → Fin m → Fin m → ℝ) = m * (m - 1) * (m - 2) := by
  have h1 : ∀ i j : Fin m, i ≠ j → ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (1 : ℝ) else 0) = m - 2 := by
    intro i j ij
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (univ.filter fun k => i ≠ j ∧ i ≠ k ∧ j ≠ k) = univ \ {i, j} := by
      ext k; simp [ij, eq_comm]
    rw [this, card_sdiff_of_subset (subset_univ _), card_pair ij, card_univ, Fintype.card_fin, Nat.cast_sub]
    · push_cast; rfl
    · have := card_le_univ ({i, j} : Finset (Fin m)); rwa [card_pair ij, Fintype.card_fin] at this
  have h2 : ∀ i : Fin m, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then (1 : ℝ) else 0) = (m - 1) * (m - 2) := by
    intro i
    rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun j hj => h1 i j (ne_of_mem_erase hj).symm, sum_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by have := i.2; omega)]
    simp
  unfold triples
  rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem placements (f : Fin m → Fin m → Fin m → ℝ) (ρ : (X ⊕ X) ⊕ κ ≃ Fin m) :
    m * (m - 1) * (m - 2) * ∑ σ : Equiv.Perm (Fin m), tri f (ρ.trans σ) = Fintype.card X * Fintype.card κ * (m ! * triples f) := by
  have same : ∀ x y z x' y' z' : Fin m, x ≠ y → x ≠ z → y ≠ z → x' ≠ y' → x' ≠ z' → y' ≠ z' →
      ∑ σ : Equiv.Perm (Fin m), f (σ x) (σ y) (σ z) = ∑ σ : Equiv.Perm (Fin m), f (σ x') (σ y') (σ z') := by
    intro x y z x' y' z' h1 h2 h3 h1' h2' h3'
    obtain ⟨τ, t1, t2, t3⟩ := move3 h1' h2' h3' h1 h2 h3
    rw [← Equiv.sum_comp (Equiv.mulRight τ) fun σ : Equiv.Perm (Fin m) => f (σ x') (σ y') (σ z')]
    exact sum_congr rfl fun σ _ => by simp [Equiv.Perm.mul_apply, t1, t2, t3]
  have all : ∀ x y z : Fin m, x ≠ y → x ≠ z → y ≠ z →
      m * (m - 1) * (m - 2) * ∑ σ : Equiv.Perm (Fin m), f (σ x) (σ y) (σ z) = m ! * triples f := by
    intro x y z h1 h2 h3
    calc _ = triples (fun _ _ _ => 1 : Fin m → Fin m → Fin m → ℝ) * ∑ σ : Equiv.Perm (Fin m), f (σ x) (σ y) (σ z) := by rw [triples_one]
      _ = triples fun i j k => ∑ σ : Equiv.Perm (Fin m), f (σ i) (σ j) (σ k) := by
          unfold triples
          simp only [sum_mul]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
          split_ifs with h
          · rw [one_mul]; exact same _ _ _ _ _ _ h1 h2 h3 h.1 h.2.1 h.2.2
          · rw [zero_mul]
      _ = ∑ σ : Equiv.Perm (Fin m), triples fun i j k => f (σ i) (σ j) (σ k) := by
          unfold triples
          symm
          rw [sum_comm]; apply sum_congr rfl; intro i _
          rw [sum_comm]; apply sum_congr rfl; intro j _
          rw [sum_comm]; apply sum_congr rfl; intro k _
          split_ifs <;> simp
      _ = _ := by
          rw [sum_congr rfl fun σ _ => triples_perm f σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have sw : ∑ σ : Equiv.Perm (Fin m), tri f (ρ.trans σ) = ∑ a : X, ∑ c : κ, ∑ σ : Equiv.Perm (Fin m),
      f (σ (ρ (.inl (.inl a)))) (σ (ρ (.inl (.inr a)))) (σ (ρ (.inr c))) := by
    unfold tri
    rw [sum_comm]; apply sum_congr rfl; intro a _
    rw [sum_comm]; rfl
  rw [sw, mul_sum]
  simp only [mul_sum (s := (univ : Finset κ))]
  rw [sum_congr rfl fun a _ => sum_congr rfl fun c _ => all _ _ _ (by intro h; simpa using ρ.injective h) (by intro h; simpa using ρ.injective h)
    (by intro h; simpa using ρ.injective h)]
  simp only [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Three-row identity against the average. -/
theorem triples_F {H : Fin m → Fin n → Bool} (h : Regular d e H) (hn : 0 < n) :
    triples (F ((d : ℝ) / n) H) = 2 * ∑ i, ∑ j with i < j, ∑ k with k ≠ i ∧ k ≠ j, F ((d : ℝ) / n) H i j k := by
  rw [DiagonalIdentities.half (f := fun i j => ∑ k with k ≠ i ∧ k ≠ j, F ((d : ℝ) / n) H i j k)]
  · unfold triples
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_filter]
    apply sum_congr rfl; intro k _
    rcases eq_or_ne i j with rfl | ij
    · simp [DiagonalIdentities.F_self]
    · simp [ij, eq_comm]
  · intro i j
    have : (univ.filter fun k => k ≠ i ∧ k ≠ j) = univ.filter fun k => k ≠ j ∧ k ≠ i := by ext k; simp [and_comm]
    rw [this]; exact sum_congr rfl fun k _ => DiagonalIdentities.F_comm _ _ _ _ _
  · intro i; exact sum_eq_zero fun k _ => DiagonalIdentities.F_self _ _ _ _

end DiagonalFourth
