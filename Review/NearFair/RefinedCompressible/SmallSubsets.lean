module
public import Review.NearFair.RefinedCompressible.Main
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov
noncomputable section

def smallSubsets (M m : ℕ) : Finset (Finset (Fin m)) :=
  (range M).biUnion fun b => (univ : Finset (Fin m)).powersetCard b

theorem mem_smallSubsets {M m : ℕ} (S : Finset (Fin m)) :
    S ∈ smallSubsets M m ↔ S.card < M := by
  simp only [smallSubsets, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨b, hb, he⟩
    omega
  · intro h
    exact ⟨S.card, h, rfl⟩

theorem smallSubsets_card_le (M m : ℕ) : (smallSubsets M m).card ≤ M * (m + 1) ^ M := by
  calc (smallSubsets M m).card ≤ ∑ b ∈ range M, ((univ : Finset (Fin m)).powersetCard b).card :=
      card_biUnion_le
    _ = ∑ b ∈ range M, m.choose b := by simp
    _ ≤ ∑ _b ∈ range M, (m + 1) ^ M := by
      apply sum_le_sum
      intro b hb
      exact (Nat.choose_le_pow m b).trans
        ((Nat.pow_le_pow_left (by omega : m ≤ m + 1) b).trans
          (Nat.pow_le_pow_right (by omega : 0 < m + 1) (mem_range.mp hb).le))
    _ = M * (m + 1) ^ M := by simp

theorem prob_smallSubsets_exists_le {M m n : ℕ} {p c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c)
    (E : Finset (Fin m) → (Fin m → Fin n → Bool) → Prop)
    (hE : ∀ S, S.card < M → prob (bernMat p (Fin m) (Fin n)) (E S) ≤ c) :
    prob (bernMat p (Fin m) (Fin n)) (fun W => ∃ S, S.card < M ∧ E S W) ≤
      (M : ℝ) * ((m : ℝ) + 1) ^ M * c := by
  have he : (fun W : Fin m → Fin n → Bool => ∃ S, S.card < M ∧ E S W) =
      (fun W => ∃ S ∈ smallSubsets M m, E S W) := by
    funext W
    apply propext
    simp only [mem_smallSubsets]
  rw [he]
  calc prob (bernMat p (Fin m) (Fin n)) (fun W => ∃ S ∈ smallSubsets M m, E S W)
      ≤ ∑ S ∈ smallSubsets M m, prob (bernMat p (Fin m) (Fin n)) (E S) :=
        prob_exists_le (isLaw_bernMat hp0 hp1 _ _).nonneg _ _
    _ ≤ ∑ _S ∈ smallSubsets M m, c :=
      sum_le_sum fun S hS => hE S ((mem_smallSubsets S).mp hS)
    _ = ((smallSubsets M m).card : ℝ) * c := by simp
    _ ≤ (M : ℝ) * ((m : ℝ) + 1) ^ M * c := by
      apply mul_le_mul_of_nonneg_right _ hc
      exact_mod_cast smallSubsets_card_le M m

end
end NearFair.RefinedCompressible
