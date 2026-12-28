module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Find
public import Review.CliqueMoreProof.CliqueExampleProof
public import Review.CliqueMoreProof.CliqueSection
public import Review.CliqueMoreProof.CliqueLarge
public import Review.CliqueMoreProof.CliqueForm

@[expose] public section

/-! # Finite examples of clique counts

The small graphs in the paper on clique counts, the finite inequality behind its table for 512,
1024 and 1153 vertices, and the subspace of dimension 1153. At the end the main theorem in the form
in which the paper states it. All cliques are counted, with the empty one. -/

noncomputable section
namespace FiniteMath.Verification.CliqueExamples

open Finset Filter Real Asymptotics
open scoped Classical

/-- Three switches can give 4, 5, 6 or 8 settings but never 7. -/
theorem three_switches (y : ℕ) : Occurs 3 y ↔ y ∈ ({4, 5, 6, 8} : Finset ℕ) := by
  exact CliqueMore.three y

#print axioms three_switches

/-- On 13 vertices there are 396 cliques if all data bits are zero, and 414 if only the bit for
place 1 is on. Each bit for a place p changes the count by 2^p modulo 2^(p+1), and all residues
modulo 32 occur. -/
theorem thirteen :
    cliqueCount (blockExample 7 0) = 396 ∧ cliqueCount (blockExample 7 2) = 414 ∧
    (∀ w < 32, ∀ p < 5, w.testBit p = false →
      cliqueCount (blockExample 7 (w+2^p)) ≡ cliqueCount (blockExample 7 w) + 2^p [MOD 2^(p+1)]) ∧
    ∀ y, ∃ w < 32, cliqueCount (blockExample 7 w) ≡ y [MOD 32] := by
  have h (w) (hw : w < 32) := CliqueMore.block_count hw
  refine ⟨(h 0 (by decide)).trans (by rw [CliqueMore.counts13_eq]; rfl),
    (h 2 (by decide)).trans (by rw [CliqueMore.counts13_eq]; rfl), fun w hw p hp ht => ?_, fun y => ?_⟩
  · have hs : w + 2^p < 32 := by revert w p; decide
    rw [h _ hs, h w hw]
    exact CliqueMore.toggles w hw p hp ht
  · obtain ⟨w, hw, he⟩ := CliqueMore.residues (y%32) (Nat.mod_lt _ (by decide))
    exact ⟨w, hw, by rw [h w hw]; exact he⟩

#print axioms thirteen

/-- Replacing an edge by a vertex does not change the number of cliques. -/
theorem replacement {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n} (h : G.Adj x y) :
    cliqueCount (replace G x y) = cliqueCount G := by
  exact CliqueMore.replace_count G x y h

#print axioms replacement

/-- One choice of data gives 586, which is 2026 modulo 32. With nine core vertices the count is
970. The three correcting vertices give a graph on 18 vertices with 2026 cliques, and four
replacements give one on 22 vertices. -/
theorem example_2026 : ∃ w < 32,
    cliqueCount (blockExample 7 w) = 586 ∧ 586 ≡ 2026 [MOD 32] ∧
    cliqueCount (blockExample 9 w) = 970 ∧ cliqueCount (corrected w) = 2026 ∧
    ∃ (x₁ y₁ : Fin 18) (x₂ y₂ : Fin 19) (x₃ y₃ : Fin 20) (x₄ y₄ : Fin 21),
      let G₁ := replace (corrected w) x₁ y₁
      let G₂ := replace G₁ x₂ y₂
      let G₃ := replace G₂ x₃ y₃
      (corrected w).Adj x₁ y₁ ∧ G₁.Adj x₂ y₂ ∧ G₂.Adj x₃ y₃ ∧ G₃.Adj x₄ y₄ ∧
        cliqueCount (replace G₃ x₄ y₄) = 2026 := by
  refine ⟨30, by decide, CliqueMore.count_586, by decide, CliqueMore.count_970, CliqueMore.count_2026,
    0, 1, 0, 2, 0, 3, 0, 4, ?_⟩
  have core (j : Fin 18) (h0 : (0 : Fin 18) < j) (h1 : j.val < 9) : (corrected 30).Adj 0 j :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h0.ne, .inr ⟨h0, .inl h1⟩⟩
  have a1 : (corrected 30).Adj 0 1 := core 1 (by decide) (by decide)
  have a2 : (replace (corrected 30) 0 1).Adj 0 2 :=
    (CliqueMore.replace_old _ 0 1 0 2).mpr ⟨core 2 (by decide) (by decide), by decide, by decide⟩
  have a3 : (replace (replace (corrected 30) 0 1) 0 2).Adj 0 3 :=
    (CliqueMore.replace_old _ 0 2 0 3).mpr ⟨(CliqueMore.replace_old _ 0 1 0 3).mpr
      ⟨core 3 (by decide) (by decide), by decide, by decide⟩, by decide, by decide⟩
  have a4 : (replace (replace (replace (corrected 30) 0 1) 0 2) 0 3).Adj 0 4 :=
    (CliqueMore.replace_old _ 0 3 0 4).mpr ⟨(CliqueMore.replace_old _ 0 2 0 4).mpr
      ⟨(CliqueMore.replace_old _ 0 1 0 4).mpr ⟨core 4 (by decide) (by decide), by decide, by decide⟩,
        by decide, by decide⟩, by decide, by decide⟩
  refine ⟨a1, a2, a3, a4, ?_⟩
  rw [CliqueMore.replace_count _ _ _ a4, CliqueMore.replace_count _ _ _ a3, CliqueMore.replace_count _ _ _ a2,
    CliqueMore.replace_count _ _ _ a1]
  exact CliqueMore.count_2026

#print axioms example_2026

/-- The finite inequality of the paper. If the blocks cover the places below b, every y > n with
z + 1 binary digits is the number of cliques of a graph on n vertices. -/
theorem finite_inequality {n m z b : ℕ} {l : List (ℕ × ℕ × ℕ)} (hl : Tile m 0 l b) (hm : m < z)
    (small : parts l * 2^m ≤ 2^(z-1)) (room : (z-1)+extra l+(z-b+2) ≤ n) :
    ∀ y, n < y → 2^z ≤ y → y < 2^(z+1) → Occurs n y := by
  intro y hn lo hi
  obtain ⟨h1, h2⟩ := (CliqueMore.covers_chain m b l 0 hl).encodes (Nat.zero_le _)
  exact CliqueMore.occurs_of_mem (CliqueMore.finite_target h2 h1 hm small room hn lo hi)

#print axioms finite_inequality

/-- The small construction. -/
theorem small_construction {n z : ℕ} (room : 2*z ≤ n) :
    ∀ y, n < y → 2^z ≤ y → y < 2^(z+1) → Occurs n y := by
  exact fun y hn lo hi => CliqueMore.occurs_of_mem (CliqueMore.small_target room hn lo hi)

#print axioms small_construction

/-- The table. Every integer above n and below 2^E₀ occurs. -/
theorem table :
    (∀ y, 512 < y → y < 2^382 → Occurs 512 y) ∧
    (∀ y, 1024 < y → y < 2^869 → Occurs 1024 y) ∧
    (∀ y, 1153 < y → y < 2^997 → Occurs 1153 y) := by
  have row {n e : ℕ} (h : (List.range e).all (CliqueMore.good n) = true) :
      ∀ y, n < y → y < 2^e → Occurs n y :=
    fun y h1 h2 => CliqueMore.occurs_of_mem (CliqueMore.table_row h y h1 h2)
  exact ⟨row CliqueMore.check_512, row CliqueMore.check_1024, row CliqueMore.check_1153⟩

#print axioms table

/-- The points of the cube on the subspace of a graph correspond to its cliques. -/
theorem graph_section {n : ℕ} (G : SimpleGraph (Fin n)) :
    Module.finrank ℝ (LinearMap.range (outputs G)) = n ∧
      points (LinearMap.range (outputs G)) = cliqueCount G := by
  exact ⟨CliqueMore.section_rank G, CliqueMore.section_points G⟩

#print axioms graph_section

/-- The example in dimension 1153. There are 27704 pairs, and the subspace lies in dimension
1153 + 27704 = 28857. -/
theorem large_section :
    (∃ G : SimpleGraph (Fin 1153), cliqueCount G = 10^300+2026 ∧ Fintype.card (Missing G) = 27704) ∧
    ∃ W : Submodule ℝ (Fin 28857 → ℝ), Module.finrank ℝ W = 1153 ∧ points W = 10^300+2026 := by
  obtain ⟨G, h1, h2⟩ := CliqueMore.graph_1153
  have hc : cliqueCount G = 10^300+2026 := by rw [← h1]; unfold cliqueCount; congr
  have hp : Fintype.card (Missing G) = 27704 := by rw [← h2, Fintype.card_subtype]
  obtain ⟨W, w1, w2⟩ := CliqueMore.numbered G (N := 28857) (by rw [hp])
  exact ⟨⟨G, hc, hp⟩, W, w1, w2.trans hc⟩

#print axioms large_section

/-- The main theorem as the paper states it, for the number of counts, for the end of the first
interval and for the number of binary places. -/
theorem main_form :
    HasForm (fun n => n - logb 2 #(spectrum n)) ∧ HasForm (fun n => n - logb 2 (endpoint n)) ∧
    HasForm (fun n => (n:ℝ) - width n) := by
  have h := _root_.CliqueCounts.second_order
  exact ⟨CliqueMore.form_of_expansion (h.mono fun n h => h.1),
    CliqueMore.form_of_expansion (h.mono fun n h => h.2.2),
    CliqueMore.form_of_expansion (h.mono fun n h => h.2.1)⟩

#print axioms main_form

/-- The two expressions in the main theorem agree for every bounded term e. -/
theorem expansion {e : ℕ → ℝ} (he : e =O[atTop] fun _ => (1:ℝ)) :
    (fun n => (L n)^2/(2*(u n - v n + e n)) - (L n)^2/(2*u n) - (L n)^2*v n/(2*(u n)^2)) =O[atTop]
      fun n => (L n)^2/(u n)^2 := by
  exact CliqueMore.expansion_form he

#print axioms expansion

end FiniteMath.Verification.CliqueExamples
