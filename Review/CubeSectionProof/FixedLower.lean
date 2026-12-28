module

public import Review.CubeSectionProof.FixedUpper
public import Review.CubeSectionProof.GraphLabels

@[expose] public section
/-!
# Counts above a fixed threshold, on graphs and on arbitrary sections

The labelling construction realizes the same number of independent
parameters on either family and, from d = 3, in their difference.
-/
noncomputable section
namespace CubeSections
open Finset CliqueCounts Cuts
open scoped Classical

def graphTail (k : ℕ) (α : ℝ) := {n ∈ (spectrum k : Set ℕ) | α * 2^k ≤ (n:ℝ)}

def linearTail (k : ℕ) (α : ℝ) := {n ∈ linearSizes k | α * 2^k ≤ (n:ℝ)}

variable {d t k : ℕ} {α : ℝ}

lemma graph_subset (k : ℕ) (α : ℝ) : graphTail k α ⊆ linearTail k α := by
  rintro n ⟨hn,ha⟩
  obtain ⟨G,rfl⟩ := mem_spectrum.mp hn
  exact ⟨(clique_section G).mem,ha⟩

lemma upper_subset (k : ℕ) (α : ℝ) : linearTail k α ⊆ upperTail k α :=
  fun _ h => ⟨linear_subset k h.1,h.2⟩

lemma upper_finite (k : ℕ) (α : ℝ) : (upperTail k α).Finite :=
  (finite_sizes k).subset fun _ h => h.1

lemma linear_finite (k : ℕ) (α : ℝ) : (linearTail k α).Finite :=
  (upper_finite k α).subset (upper_subset k α)

lemma above_threshold (h : α*2^d ≤ 1) (hk : d ≤ k) {n : ℕ} (hn : 2^(k-d) ≤ n) :
    α * 2^k ≤ (n:ℝ) := by
  calc
    _ = α*2^d*2^(k-d) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hk]
    _ ≤ (2:ℝ)^(k-d) := by simpa using
      mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^(k-d))
    _ ≤ _ := by exact_mod_cast hn

private lemma labelled_graphs {V : Type} [Fintype V] [DecidableEq V]
    (h : α*2^Fintype.card V ≤ 1) (ht : 0 < t) {m : ℕ} (hm : unitSize (Fintype.card V) t ≤ m) :
    t^(2^Fintype.card V-1) ≤ (graphTail (Fintype.card V + m) α).ncard := by
  have cost (j : Choices V t) : Cost m (loss ∅ ∅ j) := (rooted_cost ht j).pad hm
  have inj : Function.Injective (amount m ∅ ∅ (V := V) (t := t)) :=
    fun j k he => recover_amount (cost j) (cost k) he
  have sub : Set.range (amount m ∅ ∅ (V := V) (t := t)) ⊆ graphTail (Fintype.card V + m) α := by
    rintro _ ⟨j,rfl⟩
    obtain ⟨hl,hg⟩ := rooted_graph ht hm j
    exact ⟨hg,above_threshold h (Nat.le_add_right _ _) (by rwa [Nat.add_sub_cancel_left])⟩
  have hh := Set.ncard_le_ncard sub ((linear_finite _ _).subset (graph_subset _ _))
  rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,choices_card] at hh

lemma graph_lower (h : α*2^d ≤ 1) (ht : 0 < t) (hk : d + Cuts.price d*t ≤ k) :
    t^(2^d-1) ≤ (graphTail k α).ncard := by
  have he : unitSize d t ≤ Cuts.price d*t := by
    let p := (d+1)/2
    let q := d+1-p
    have he : Cuts.price d*t = (2*(p*q)+1)*unitSize d t := by
      unfold p q Cuts.price unitSize
      ring
    rw [he]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h' := labelled_graphs (V := Fin d) (m := k-d) (α := α) (by simpa) ht (by
    rw [Fintype.card_fin]
    omega)
  simpa [Nat.add_sub_of_le (by omega : d ≤ k)] using h'

theorem extra_lower (h : α*2^d ≤ 1) (hd : 3 ≤ d) (ht : 0 < t) (hk : d + Cuts.price d*t ≤ k) :
    t^(2^d-1) ≤ (linearTail k α \ graphTail k α).ncard := by
  apply (prescribed hd ht hk).trans
  apply Set.ncard_le_ncard _ ((linear_finite k α).subset Set.sdiff_subset)
  exact fun n hn => ⟨⟨hn.1,above_threshold h (by omega) hn.2.1.le⟩,fun h => hn.2.2 h.1⟩

end CubeSections
