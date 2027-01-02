module

public import Review.BallsLowProof.Upper

@[expose] public section

/-! # Counting indices and neighbors; the exponent of the pairs -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsLow
open Finset Filter Topology
open BallsNormal (Nonaffine res)
open BallsGumbel (rho)
open BallsGroup (Table Grouped W M Frequent places width)
open BallsRows (tables)
open scoped Classical

variable {n d h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {X₀ : Table n} {p : ℝ} {f : ℕ → ℝ}

lemma places_eq : places ρ h = powersetCard h {i | ρ i ≠ none} := by
  ext I; simp only [places, mem_filter, mem_univ, true_and, mem_powersetCard, subset_iff]; exact and_comm

lemma places_card : #(places ρ h) ≤ n ^ h := by
  rw [places_eq, card_powersetCard]
  refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ((card_le_univ _).trans (by simp)) _)

/-- Few indices meet the omitted rows. -/
lemma places_many (h1 : 1 ≤ h) : n.choose h ≤ #(places ρ h) + #{i | ρ i = none} * n ^ (h - 1) := by
  have sub : powersetCard h (univ : Finset (Fin n)) ⊆ places ρ h ∪ {J ∈ powersetCard h (univ : Finset (Fin n)) | 1 ≤ #(({i | ρ i = none} : Finset (Fin n)) ∩ J)} := by
    intro J hJ
    by_cases q : J ∈ places ρ h
    · exact mem_union_left _ q
    refine mem_union_right _ (mem_filter.2 ⟨hJ, card_pos.2 ?_⟩)
    by_contra e
    refine q (mem_filter.2 ⟨mem_univ _, (mem_powersetCard.1 hJ).2, fun i hi hr => e ⟨i, ?_⟩⟩)
    exact mem_inter.2 ⟨by simpa using hr, hi⟩
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at this
  have t := touching (h := h) ({i | ρ i = none} : Finset (Fin n)) 1 le_rfl h1
  rw [pow_one] at t
  omega

/-- Neighbors meet the groups of the index. -/
lemma nb_zone {I J : Finset (Fin n)} (hI : I ∈ places ρ h) (h1 : 1 ≤ h) (n1 : J = I ∨ ¬ Disjoint (meets ρ I) (meets ρ J)) : 1 ≤ #(BallsGroup.zone ρ I ∩ J) := by
  refine card_pos.2 ?_
  rcases n1 with rfl | n1
  · obtain ⟨i, hi⟩ := card_pos.1 (by rw [(mem_filter.1 hI).2.1]; omega : 0 < #J)
    exact ⟨i, mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, i, hi, rfl⟩, hi⟩⟩
  · rw [not_disjoint_iff] at n1
    obtain ⟨g, g1, g2⟩ := n1
    obtain ⟨i, hi, ei⟩ := (mem_filter.1 g1).2
    obtain ⟨j, hj, ej⟩ := (mem_filter.1 g2).2
    exact ⟨j, mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, i, hi, by rw [ei, ej]⟩, hj⟩⟩

lemma nb_card {K : ℕ} (hρ : Grouped K ρ) {I : Finset (Fin n)} (hI : I ∈ places ρ h) (h1 : 1 ≤ h) :
    #{J ∈ places ρ h | J = I ∨ ¬ Disjoint (meets ρ I) (meets ρ J)} ≤ h * (K + 1) * n ^ (h - 1) := by
  have z := BallsGroup.zone_card hρ (mem_filter.1 hI).2.2
  rw [(mem_filter.1 hI).2.1] at z
  have t := touching (h := h) (BallsGroup.zone ρ I) 1 le_rfl h1
  rw [pow_one] at t
  refine (card_le_card fun J hJ => ?_).trans (t.trans (Nat.mul_le_mul_right _ z))
  obtain ⟨a, b⟩ := mem_filter.1 hJ
  exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 a).2.1⟩, nb_zone hI h1 b⟩

lemma share_card {I : Finset (Fin n)} (hI : I ∈ places ρ h) {l : ℕ} (hl : 1 ≤ l) (l1 : l ≤ h) :
    #{J ∈ places ρ h | #(I ∩ J) = l} ≤ h ^ l * n ^ (h - l) := by
  have t := touching (h := h) I l hl l1
  rw [(mem_filter.1 hI).2.1] at t
  refine (card_le_card fun J hJ => ?_).trans t
  obtain ⟨a, b⟩ := mem_filter.1 hJ
  exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 a).2.1⟩, b.ge⟩

/-- The exponent of the pairs with l common rows. -/
lemma exponent (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) {l : ℕ} (l1 : 1 ≤ l) (hl : l < h) :
    2 * (h : ℝ) - l - (2 * h - 1) / (1 + rho h p f l) ≤ 1 / 2 - 1 / (2 * h) := by
  have r0 := BallsGumbel.rho_nonneg (h := h) (p := p) (f := f) l
  have r1 := BallsGumbel.rho_le p0 p1 hf hl.le
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast l1
  have hl' : (l : ℝ) + 1 ≤ h := by exact_mod_cast hl
  set r := rho h p f l
  have h1 : (0 : ℝ) < h - 1 := by linarith
  have h0 : (0 : ℝ) < h := by linarith
  have s1 : 2 * r / (1 + r) ≤ (l - 1) / (h - 1) := by
    rw [div_le_div_iff₀ (by linarith) h1]
    have a : r * (h * (h - 1)) * (2 * (h - 1) - (l - 1)) ≤ l * (l - 1) * (2 * (h - 1) - (l - 1)) :=
      mul_le_mul_of_nonneg_right r1 (by linarith)
    have b : (l : ℝ) * (l - 1) * (2 * (h - 1) - (l - 1)) ≤ (l - 1) * (h * (h - 1)) := by
      have : 0 ≤ ((l : ℝ) - 1) * ((h - l) * (h - l - 1)) := by
        apply mul_nonneg (by linarith); apply mul_nonneg <;> linarith
      nlinarith
    have c : r * (2 * (h - 1) - (l - 1)) * (h * (h - 1)) ≤ (l - 1) * (h * (h - 1)) := by linarith
    have := le_of_mul_le_mul_right c (by positivity)
    linarith
  have e1 : (2 * (h : ℝ) - 1) / (1 + r) = (2 * h - 1) * (1 - 2 * r / (1 + r) / 2) := by field_simp; ring
  have e2 : (2 * (h : ℝ) - 1) * (2 * r / (1 + r)) ≤ (2 * h - 1) * ((l - 1) / (h - 1)) := mul_le_mul_of_nonneg_left s1 (by linarith)
  have e3 : (2 * (h : ℝ) - 1) * ((l - 1) / (h - 1)) = 2 * (l - 1) + (l - 1) / (h - 1) := by field_simp; ring
  have e4 : ((l : ℝ) - 1) / (h - 1) ≤ 1 - 1 / h := by
    rw [div_le_iff₀ h1]
    have : (1 - 1 / (h : ℝ)) * (h - 1) = h - 2 + 1 / h := by field_simp; ring
    have : 0 < 1 / (h : ℝ) := by positivity
    linarith
  have e5 : 1 / (2 * (h : ℝ)) = 1 / h / 2 := by field_simp
  rw [e1, e5]; linarith

end BallsLow
