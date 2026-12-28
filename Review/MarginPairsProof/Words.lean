module

public import Review.MarginLowRankProof.Answer
public import Review.MarginLowerProof.Repeat

@[expose] public section

/-! # Prescribing a few rows: the count of completions -/

noncomputable section
namespace MarginPairs
open Finset MarginLowRank.Answer
open scoped Classical

def tables {m n : ℕ} (r : Fin m → ℕ) (t : Fin n → ℕ) : ℕ :=
  #{X : Fin m → Fin n → Bool |
    (∀ i, #{j | X i j = true} = r i) ∧ ∀ j, #{i | X i j = true} = t j}

def predicted {m n : ℕ} (q : ℝ) (r : Fin m → ℕ) (t : Fin n → ℕ) : ℝ :=
  ((m * n).choose (∑ i, r i) : ℝ)⁻¹ * (∏ i, (n.choose (r i) : ℝ)) * (∏ j, (m.choose (t j) : ℝ)) *
    Real.exp (-(1 / 2) * (1 - (∑ i, ((r i : ℝ) - q * n) ^ 2) / (q * (1 - q) * m * n)) *
      (1 - (∑ j, ((t j : ℝ) - q * m) ^ 2) / (q * (1 - q) * m * n)))

def DenseEnumeration : Prop :=
  ∀ lam η : ℝ, 0 < lam → 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ K δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ m n : ℕ,
    n₀ ≤ n → lam * n ≤ m → lam * m ≤ n → ∀ q, η ≤ q → q ≤ 1 - η →
      ∀ (r : Fin m → ℕ) (t : Fin n → ℕ), (∑ i, r i : ℝ) = q * m * n → ∑ j, t j = ∑ i, r i →
        (∀ i, |(r i : ℝ) - q * n| ≤ K * (n : ℝ) ^ (1 / 2 + θ)) →
        (∀ j, |(t j : ℝ) - q * m| ≤ K * (m : ℝ) ^ (1 / 2 + θ)) →
          |(tables r t : ℝ) / predicted q r t - 1| ≤ δ

lemma ones {n : ℕ} (x : Fin n → Bool) : #{j | x j = true} = ∑ j, (x j).toNat := by
  rw [card_filter]
  exact sum_congr rfl fun j _ => by cases x j <;> simp

/-- An injection of a few rows extends to a splitting of all rows. -/
lemma split_rows {s m : ℕ} (ρ : Fin s ↪ Fin m) :
    ∃ e : Fin s ⊕ Fin (m - s) ≃ Fin m, ∀ i, e (Sum.inl i) = ρ i := by
  have c1 : Fintype.card {i : Fin m // i ∈ Set.range ρ} = s := by
    rw [← Fintype.card_congr (Equiv.ofInjective ρ ρ.injective), Fintype.card_fin]
  have c2 : Fintype.card {i : Fin m // ¬ i ∈ Set.range ρ} = m - s := by
    rw [Fintype.card_subtype_compl, c1, Fintype.card_fin]
  refine ⟨(Equiv.sumCongr (Equiv.ofInjective ρ ρ.injective) (Fintype.equivFinOfCardEq c2).symm).trans
    (Equiv.sumCompl _), fun i => ?_⟩
  simp

/-- The tables with prescribed rows correspond to the tables on the other rows. -/
lemma prescribed_count {s m n a c : ℕ} (ρ : Fin s ↪ Fin m) (x : Fin s → Fin n → Bool)
    (hx : ∀ i, #{j | x i j = true} = a) (hc : ∀ j, ∑ i, (x i j).toNat ≤ c) :
    #{X : Fin m → Fin n → Bool | Regular a c X ∧ ∀ i, X (ρ i) = x i} =
      tables (fun _ : Fin (m - s) => a) (fun j => c - ∑ i, (x i j).toNat) := by
  obtain ⟨e, he⟩ := split_rows ρ
  unfold tables
  have col : ∀ (X : Fin m → Fin n → Bool) (j : Fin n), #{i | X i j = true} =
      ∑ i, (X (ρ i) j).toNat + ∑ i, (X (e (Sum.inr i)) j).toNat := by
    intro X j
    rw [ones (fun i => X i j), ← e.sum_comp, Fintype.sum_sum_type]
    simp only [he]
  apply card_bij' (fun X _ => fun i => X (e (Sum.inr i)))
    (fun Y _ => fun i => Sum.elim x Y (e.symm i))
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hX
    refine ⟨fun i => h1 _, fun j => ?_⟩
    have := h2 j
    rw [col] at this
    simp only [h3] at this
    rw [ones (fun i => X (e (Sum.inr i)) j)]
    omega
  · intro Y hY
    simp only [mem_filter, mem_univ, true_and] at hY ⊢
    obtain ⟨h1, h2⟩ := hY
    have r : ∀ i, Sum.elim x Y (e.symm (ρ i)) = x i := fun i => by rw [← he]; simp
    refine ⟨⟨fun i => ?_, fun j => ?_⟩, r⟩
    · obtain ⟨k, rfl⟩ := e.surjective i
      rcases k with k | k
      · simpa using hx k
      · simpa using h1 k
    · rw [col]
      simp only [r, Equiv.symm_apply_apply, Sum.elim_inr]
      have := h2 j
      rw [ones (fun i => Y i j)] at this
      have := hc j
      omega
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    funext i j
    obtain ⟨k, rfl⟩ := e.surjective i
    rcases k with k | k
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      rw [he, hX.2]
    · simp
  · intro Y hY
    funext i j
    simp

end MarginPairs
