module

public import Review.CubeSectionLanguageProof.LangCounts
public import Review.CubeSectionThresholdProof.WellOrder

@[expose] public section

/-! # Densities of a language of bounded arity as probabilities of constraints

A formula on `k` variables over relations of arity at most `r` is a finite set of constraints of width
at most `r`, with the values `0, 1` in `ZMod 2` replaced by `Bool`. So its density lies in `Σ_r`
(`Thr.Probs r`), which contains no strictly increasing sequence. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionLanguages.Lang

open Finset
open scoped Classical
open CubeSectionThresholds (Constraint prob)
open CubeSectionThresholds.Thr (Probs mem_probs prob_eq no_strictMono)

/-- The value `0` or `1` of a bit, in `ZMod 2`. -/
def bitVal (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The bit of an element of `ZMod 2`. -/
def valBit (z : ZMod 2) : Bool := decide (z = 1)

theorem valBit_bitVal (b : Bool) : valBit (bitVal b) = b := by
  cases b <;> simp [valBit, bitVal]

theorem bitVal_valBit (z : ZMod 2) : bitVal (valBit z) = z := by
  rcases zmod2_cases z with h | h <;> simp [valBit, bitVal, h]

/-- The constraint `j` of a formula, on the variables that occur in it. -/
def toCon {k : ℕ} (φ : Formula k) (j : Fin φ.size) : Constraint (Fin k) where
  vars := univ.image (φ.var j)
  allowed := {y | (fun i => bitVal (y ⟨φ.var j i, mem_image_of_mem _ (mem_univ i)⟩)) ∈ (φ.rel j).tuples}

theorem holds_toCon {k : ℕ} (φ : Formula k) (j : Fin φ.size) (x : Fin k → Bool) :
    (toCon φ j).Holds x ↔ (fun i => bitVal (x (φ.var j i))) ∈ (φ.rel j).tuples := Iff.rfl

theorem prob_toCon {k : ℕ} (φ : Formula k) :
    prob (univ.image (toCon φ)) = (#φ.solutions : ℝ) / 2^k := by
  rw [prob_eq, Fintype.card_fin]
  congr 2
  refine card_bij' (fun x _ i => bitVal (x i)) (fun x _ i => valBit (x i)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [Formula.solutions, mem_filter, mem_univ, true_and]
    exact fun j => (holds_toCon φ j x).1 (hx _ (mem_image_of_mem _ (mem_univ j)))
  · intro x hx
    simp only [Formula.solutions, mem_filter, mem_univ, true_and] at hx
    simp only [mem_filter, mem_univ, true_and]
    intro c hc
    obtain ⟨j, -, rfl⟩ := mem_image.1 hc
    rw [holds_toCon]
    simp only [bitVal_valBit]
    exact hx j
  · intro x _; funext i; exact valBit_bitVal _
  · intro x _; funext i; exact bitVal_valBit _

/-- The densities of a language of arity at most `r` lie in `Σ_r`. -/
theorem densities_subset {L : Set Relation} {r : ℕ} (hr : ∀ R ∈ L, R.arity ≤ r) :
    densities L ⊆ Probs r := by
  rintro y ⟨k, c, ⟨φ, hφ, rfl⟩, rfl⟩
  rw [← prob_toCon]
  refine mem_probs fun c hc => ?_
  obtain ⟨j, -, rfl⟩ := mem_image.1 hc
  calc #(univ.image (φ.var j)) ≤ #(univ : Finset (Fin (φ.rel j).arity)) := card_image_le
    _ = (φ.rel j).arity := by rw [card_univ, Fintype.card_fin]
    _ ≤ r := hr _ (hφ j)

/-- The densities of a language of bounded arity contain no infinite increasing sequence. -/
theorem no_increasing {L : Set Relation} {r : ℕ} (hr : ∀ R ∈ L, R.arity ≤ r) :
    ¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ densities L := by
  rintro ⟨f, hf, h⟩
  exact no_strictMono r f (fun n => densities_subset hr (h n)) hf

theorem densities_le_one (L : Set Relation) : ∀ y ∈ densities L, y ≤ 1 := by
  rintro y ⟨k, c, hc, rfl⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast count_le hc

end FiniteMath.Verification.CubeSectionLanguages.Lang
