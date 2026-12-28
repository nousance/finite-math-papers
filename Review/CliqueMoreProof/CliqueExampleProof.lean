module

public import Review.CliqueMoreProof.CliqueExampleDefs
public import Review.CliqueMoreProof.CliquePad
public import Review.CliqueMoreProof.CliqueFinite
public import Mathlib.Tactic.FinCases

@[expose] public section
/-!
# The small examples
-/
namespace CliqueMore
open Finset FiniteMath.Verification.CliqueExamples

open scoped Classical in
lemma cliqueCount_cl {n : ℕ} (H : SimpleGraph (Fin n)) (G : SimpleGraph ℕ)
    (h : ∀ i j : Fin n, H.Adj i j ↔ G.Adj i j) : cliqueCount H = cl G (range n) := by
  rw [← card_cl G H h]
  unfold cliqueCount
  congr

lemma bits_full (n : ℕ) : bits (2^n-1) = range n := by
  ext i
  rw [mem_bits, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, mem_range]

theorem cliqueCount_rows {n : ℕ} (H : SimpleGraph (Fin n)) (r : ℕ → ℕ)
    (h : ∀ i j : Fin n, H.Adj i j ↔ (lower r).Adj i j) : cliqueCount H = count r 1 n (2^n-1) := by
  rw [cliqueCount_cl H _ h, ← bits_full]
  exact (count_eq (m := 0) (by decide) (by simp) n _ (Nat.sub_lt (Nat.two_pow_pos n) (by decide))).symm

/-- Evaluated rows of a graph with a core. -/
def rowOf (m : ℕ) (below : ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  ∑ y ∈ range x, if x < m ∨ y ∈ below (x-m) then 2^y else 0

lemma sum_test (f : ℕ → Prop) [DecidablePred f] (K p : ℕ) :
    (∑ y ∈ range K, if f y then 2^y else 0) < 2^K ∧
      ((∑ y ∈ range K, if f y then 2^y else 0).testBit p = true ↔ p < K ∧ f p) := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [sum_range_succ]
    set s := ∑ y ∈ range K, if f y then 2^y else 0
    constructor
    · rw [pow_succ]; split_ifs <;> omega
    split_ifs with h
    · rw [add_comm]
      rcases lt_trichotomy p K with hp | rfl | hp
      · rw [Nat.testBit_two_pow_add_gt hp, h2]
        exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨hp, h.2⟩⟩
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h1]
        simp [h]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by rw [pow_succ]; omega) (Nat.pow_le_pow_right (by decide) hp))]
        simp; omega
    · rw [add_zero, h2]
      constructor
      · exact fun h => ⟨by omega, h.2⟩
      · rintro ⟨h3, h4⟩
        exact ⟨lt_of_le_of_ne (by omega) (fun e => h (e ▸ h4)), h4⟩

lemma withCore_rows (m k : ℕ) (below : ℕ → Finset ℕ) (i j : Fin (m+k)) :
    (withCore m k below).Adj i j ↔ (lower fun x => ((List.range (m+k)).map (rowOf m below)).getD x 0).Adj i j := by
  have get (x : Fin (m+k)) : ((List.range (m+k)).map (rowOf m below)).getD x 0 = rowOf m below x := by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp
  have test (x y : Fin (m+k)) : (rowOf m below x).testBit y = true ↔ y.val < x.val ∧ (x.val < m ∨ y.val ∈ below (x.val-m)) :=
    (sum_test _ _ _).2
  change _ ↔ (_ ∧ _) ∨ (_ ∧ _)
  simp only [get, test, withCore, SimpleGraph.fromRel_adj, ne_eq, Fin.lt_def, Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · exact .inl ⟨h.1, h⟩
    · exact .inr ⟨h.1, h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by omega, .inl h2⟩
    · exact ⟨by omega, .inr h2⟩

/-- Count the cliques of a graph with a core by evaluation. -/
def coreCount (m k : ℕ) (below : ℕ → Finset ℕ) : ℕ :=
  count (fun x => ((List.range (m+k)).map (rowOf m below)).getD x 0) 1 (m+k) (2^(m+k)-1)

theorem withCore_count (m k : ℕ) (below : ℕ → Finset ℕ) :
    cliqueCount (withCore m k below) = coreCount m k below :=
  cliqueCount_rows _ _ (withCore_rows m k below)

/-! ## Thirteen, fifteen and eighteen vertices -/

/-- The counts for all 32 choices of data on 13 vertices. -/
def counts13 : List ℕ := (List.range 32).map fun w => coreCount 7 6 (exampleBelow 7 w)

theorem counts13_eq : counts13 = [396, 397, 414, 415, 408, 409, 434, 435, 468, 469, 486, 487, 480, 481, 506,
    507, 444, 445, 462, 463, 456, 457, 482, 483, 548, 549, 566, 567, 560, 561, 586, 587] := by decide +kernel

theorem block_count {w : ℕ} (hw : w < 32) : cliqueCount (blockExample 7 w) = counts13.getD w 0 := by
  rw [blockExample, withCore_count, counts13, List.getD_eq_getElem _ _ (by simpa using hw)]
  simp

theorem count_586 : cliqueCount (blockExample 7 30) = 586 := by
  rw [block_count (by decide), counts13_eq]; rfl

theorem count_970 : cliqueCount (blockExample 9 30) = 970 := by
  rw [blockExample, withCore_count]; decide +kernel

theorem count_2026 : cliqueCount (corrected 30) = 2026 := by
  rw [corrected]
  exact (withCore_count 9 9 _).trans (by decide +kernel)

theorem toggles : ∀ w < 32, ∀ p < 5, w.testBit p = false →
    counts13.getD (w+2^p) 0 ≡ counts13.getD w 0 + 2^p [MOD 2^(p+1)] := by
  rw [counts13_eq]; decide +kernel

theorem residues : ∀ y < 32, ∃ w < 32, counts13.getD w 0 % 32 = y := by
  rw [counts13_eq]; decide +kernel

/-! ## Three vertices -/

/-- The adjacency matrix of three vertices. -/
def matrix3 (a b c : Bool) (i j : Fin 3) : Bool :=
  match i.val, j.val with
  | 0, 1 => a
  | 1, 0 => a
  | 0, 2 => b
  | 2, 0 => b
  | 1, 2 => c
  | 2, 1 => c
  | _, _ => false

lemma matrix3_rows : ∀ (a b c : Bool) (i j : Fin 3), matrix3 a b c i j = true ↔
    (lower fun i => [0, a.toNat, b.toNat+2*c.toNat].getD i 0).Adj i j := by decide +kernel

theorem three (y : ℕ) : Occurs 3 y ↔ y ∈ ({4, 5, 6, 8} : Finset ℕ) := by
  constructor
  · rintro ⟨G, rfl⟩
    have key : ∀ a b c : Bool, count (fun i => [0, a.toNat, b.toNat+2*c.toNat].getD i 0) 1 3 (2^3-1) ∈
        ({4, 5, 6, 8} : Finset ℕ) := by decide +kernel
    classical
    have h := key (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 1 2))
    rw [← cliqueCount_rows G] at h
    · exact h
    intro i j
    rw [← matrix3_rows]
    have h1 : G.Adj 1 0 ↔ G.Adj 0 1 := G.adj_comm 1 0
    have h2 : G.Adj 2 0 ↔ G.Adj 0 2 := G.adj_comm 2 0
    have h3 : G.Adj 2 1 ↔ G.Adj 1 2 := G.adj_comm 2 1
    have h4 (i : Fin 3) : ¬G.Adj i i := G.loopless.irrefl i
    match i, j with
    | 0, 0 => exact iff_of_false (h4 0) (by simp [matrix3])
    | 1, 1 => exact iff_of_false (h4 1) (by simp [matrix3])
    | 2, 2 => exact iff_of_false (h4 2) (by simp [matrix3])
    | 0, 1 => exact decide_eq_true_iff.symm
    | 0, 2 => exact decide_eq_true_iff.symm
    | 1, 2 => exact decide_eq_true_iff.symm
    | 1, 0 => exact h1.trans decide_eq_true_iff.symm
    | 2, 0 => exact h2.trans decide_eq_true_iff.symm
    | 2, 1 => exact h3.trans decide_eq_true_iff.symm
  · intro h
    have from' (L : List ℕ) (hy : count (fun i => L.getD i 0) 1 3 (2^3-1) = y) : Occurs 3 y :=
      ⟨finGraph L 3, (cliqueCount_rows _ _ fun _ _ => Iff.rfl).trans hy⟩
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact from' [0, 0, 0] (by decide +kernel)
    · exact from' [0, 1, 0] (by decide +kernel)
    · exact from' [0, 1, 1] (by decide +kernel)
    · exact from' [0, 1, 3] (by decide +kernel)

/-! ## Replacement -/

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n)

lemma replace_old (i j : Fin n) : (replace G x y).Adj i.castSucc j.castSucc ↔
    G.Adj i j ∧ ¬(i = x ∧ j = y) ∧ ¬(i = y ∧ j = x) := by
  rw [replace, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (⟨a, b, ha, hb, h⟩ | ⟨h, _⟩) | (⟨a, b, ha, hb, h⟩ | ⟨h, _⟩)⟩
    · obtain rfl := Fin.castSucc_injective _ ha
      obtain rfl := Fin.castSucc_injective _ hb
      exact h
    · exact absurd h (Fin.castSucc_ne_last _)
    · obtain rfl := Fin.castSucc_injective _ ha
      obtain rfl := Fin.castSucc_injective _ hb
      exact ⟨h.1.symm, fun e => h.2.2 ⟨e.2, e.1⟩, fun e => h.2.1 ⟨e.2, e.1⟩⟩
    · exact absurd h (Fin.castSucc_ne_last _)
  · intro h
    exact ⟨fun e => h.1.ne (Fin.castSucc_injective _ e), .inl (.inl ⟨i, j, rfl, rfl, h⟩)⟩

lemma replace_new (j : Fin n) : (replace G x y).Adj (Fin.last n) j.castSucc ↔ G.Adj x j ∧ G.Adj y j := by
  rw [replace, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (⟨a, b, ha, hb, h⟩ | ⟨_, a, ha, h⟩) | (⟨a, b, ha, hb, h⟩ | ⟨h, _⟩)⟩
    · exact absurd ha.symm (Fin.castSucc_ne_last _)
    · obtain rfl := Fin.castSucc_injective _ ha; exact h
    · exact absurd hb.symm (Fin.castSucc_ne_last _)
    · exact absurd h (Fin.castSucc_ne_last _)
  · exact fun h => ⟨(Fin.castSucc_ne_last _).symm, .inl (.inr ⟨rfl, j, rfl, h⟩)⟩

theorem replace_count (h : G.Adj x y) : cliqueCount (replace G x y) = cliqueCount G := by
  have m1 {k : ℕ} (H : SimpleGraph (Fin k)) (i j : Fin k) : H.Adj i j ↔ (H.map Fin.valEmbedding).Adj i j :=
    (SimpleGraph.map_adj_apply (G := H) (f := Fin.valEmbedding)).symm
  rw [cliqueCount_cl _ _ (m1 (replace G x y)), cliqueCount_cl _ _ (m1 G), range_add_one]
  refine cl_replace (x := x.val) (y := y.val) (mem_range.mpr x.isLt) (mem_range.mpr y.isLt) (by simp) ((m1 G x y).mp h) ?_ ?_
  · intro a ha b hb
    have e := m1 (replace G x y) (Fin.castSucc ⟨a, mem_range.mp ha⟩) (Fin.castSucc ⟨b, mem_range.mp hb⟩)
    have e' := m1 G ⟨a, mem_range.mp ha⟩ ⟨b, mem_range.mp hb⟩
    simp only [Fin.val_castSucc] at e e'
    rw [← e, ← e', replace_old]
    simp only [Fin.ext_iff]
  · intro a ha
    have e := m1 (replace G x y) (Fin.last n) (Fin.castSucc ⟨a, mem_range.mp ha⟩)
    have e1 := m1 G x ⟨a, mem_range.mp ha⟩
    have e2 := m1 G y ⟨a, mem_range.mp ha⟩
    simp only [Fin.val_castSucc, Fin.val_last] at e e1 e2
    rw [← e, ← e1, ← e2, replace_new]
end

/-! ## The finite inequality -/

lemma occurs_of_mem {n y : ℕ} (h : y ∈ CliqueCounts.spectrum n) : Occurs n y := by
  obtain ⟨G, hG⟩ := CliqueCounts.mem_spectrum.mp h
  refine ⟨G, ?_⟩
  rw [← hG]
  unfold cliqueCount CliqueCounts.cliques
  congr

lemma covers_chain (m b : ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (a : ℕ), Tile m a l b → Chain m a l b
  | [], _, h => h
  | (_, _, _) :: l, _, h => ⟨h.1, covers_chain m b l _ h.2⟩

end CliqueMore
