module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Review.CliqueCountProof.CliqueSecond

@[expose] public section

/-! # How many clique counts are possible?

Count all cliques of a graph on `n` vertices, including the empty one, and
collect the integers that occur. The statements concern the number of these
integers, the first interval of consecutive ones and the largest power of two
for which every residue occurs. All logarithms are to base two. -/

noncomputable section
namespace FiniteMath.Review.CliqueCounts

open Finset Filter Real
open scoped Classical Topology

/-- The number of cliques of a graph, counting the empty clique. -/
def cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun S : Finset V => G.IsClique (S : Set V))

/-- All clique counts of simple graphs on exactly `n` labelled vertices. -/
def spectrum (n : ℕ) : Finset ℕ := univ.image fun G : SimpleGraph (Fin n) => cliqueCount G

/-- Every integer from `n + 1`, the least clique count, through `t` occurs. -/
def Initial (n t : ℕ) : Prop := ∀ y, n < y → y ≤ t → y ∈ spectrum n

/-- The last integer before the first gap. `first_gap` checks this reading. -/
def endpoint (n : ℕ) : ℕ := Nat.findGreatest (Initial n) (2^n)

/-- Every residue class modulo `2^b` contains a clique count. -/
def Covers (n b : ℕ) : Prop := ∀ y : ℕ, ∃ x ∈ spectrum n, x ≡ y [MOD 2^b]

/-- The largest such `b`. `full_width` checks this reading. -/
def width (n : ℕ) : ℕ := Nat.findGreatest (Covers n) n

/-- The deficit `d` agrees with the first two terms, with explicit errors. -/
def Precise (n : ℕ) (d : ℝ) : Prop :=
  let L := logb 2 n
  let u := logb 2 L
  let v := logb 2 u
  0 < d ∧ |L^2/(2*d) - (u-v)| ≤ 512 ∧ |d - L^2/(2*u) - L^2*v/(2*u^2)| ≤ 1024*L^2/u^2

def overhead (s g : ℕ) : ℕ := 2*g + 4*2^s
def buffer (N s g : ℕ) : ℕ := N + overhead s g + 2*(N+s+2*overhead s g+g+1)+1
/-- Vertices that the construction uses beyond the length of the target. -/
def reserve (N s g : ℕ) : ℕ :=
  g + N*(N+s+2*overhead s g)/(2*s) + buffer N s g + 4*2^s*g + 3

private theorem spectrum_eq : spectrum = _root_.CliqueCounts.spectrum := rfl

private theorem initial_eq : Initial = _root_.CliqueCounts.Initial := rfl

private theorem covers_eq : Covers = _root_.CliqueCounts.Covers := rfl

private theorem endpoint_eq : endpoint = _root_.CliqueCounts.endpoint := rfl

private theorem width_eq : width = _root_.CliqueCounts.width := rfl

theorem first_gap (n : ℕ) :
    n + 1 ≤ endpoint n ∧ Initial n (endpoint n) ∧ endpoint n + 1 ∉ spectrum n := by
  rw [initial_eq,endpoint_eq,spectrum_eq]
  exact _root_.CliqueCounts.first_gap n

#print axioms first_gap

theorem full_width (n : ℕ) : Covers n (width n) ∧ ¬Covers n (width n + 1) := by
  rw [covers_eq,width_eq]
  exact _root_.CliqueCounts.full_width n

#print axioms full_width

/-- The main theorem. The three deficits have the same first two terms. -/
theorem second_order : ∀ᶠ n : ℕ in atTop,
    Precise n (n - logb 2 #(spectrum n)) ∧ Precise n (n - logb 2 (endpoint n)) ∧
    Precise n (n - width n) := by
  rw [spectrum_eq,endpoint_eq,width_eq]
  filter_upwards [_root_.CliqueCounts.second_order] with n h
  exact ⟨⟨h.1.1.1,h.1.1.2,h.1.2⟩,⟨h.2.2.1.1,h.2.2.1.2,h.2.2.2⟩,⟨h.2.1.1.1,h.2.1.1.2,h.2.1.2⟩⟩

#print axioms second_order

/-- The leading terms alone. -/
theorem leading :
    let scale := fun n : ℕ => logb 2 (logb 2 n) / (logb 2 n)^2
    Tendsto (fun n : ℕ => (n - logb 2 #(spectrum n)) * scale n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n : ℕ => (n - logb 2 (endpoint n)) * scale n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n : ℕ => ((n:ℝ) - width n) * scale n) atTop (𝓝 (1/2)) := by
  intro scale
  rw [spectrum_eq,endpoint_eq,width_eq]
  refine ⟨?_,?_,?_⟩
  · exact _root_.CliqueCounts.spectrum_limit.congr fun n => mul_div_assoc _ _ _
  · exact _root_.CliqueCounts.interval_limit.congr fun n => mul_div_assoc _ _ _
  · exact _root_.CliqueCounts.residue_limit.congr fun n => mul_div_assoc _ _ _

#print axioms leading

/-- A finite upper bound on the number of clique counts. -/
theorem few_counts {n s : ℕ} (hn : 0 < n) (hs : 16 ≤ s)
    (lo : 12*(2:ℝ)^s ≤ logb 2 n) (hi : logb 2 n ≤ s*(2:ℝ)^s) :
    (logb 2 n - 12*(2:ℝ)^s)^2/(2*((s:ℝ)+8)) - 2 ≤ (n:ℝ) - logb 2 #(spectrum n) := by
  rw [spectrum_eq]
  exact _root_.CliqueCounts.Window.explicit hn hs lo hi

#print axioms few_counts

/-- A finite sufficient condition for a whole interval of clique counts. -/
theorem interval {n t N g s : ℕ} (hn : n ≤ 2^N) (hg : N < 2^g) (hs : 0 < s) (hp : 0 < g)
    (ht : t + reserve N s g ≤ n) : Initial n (2^t) := by
  rw [initial_eq]
  exact _root_.CliqueCounts.initial_interval hn hg hs hp ht

#print axioms interval

end FiniteMath.Review.CliqueCounts
