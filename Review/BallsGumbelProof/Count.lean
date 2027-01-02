module

public import Review.BallsGumbelProof.Fields
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! # Counting indices that overlap a tuple -/

noncomputable section
namespace BallsGumbel
open Finset
open scoped Classical

/-- The indices on the given sides. -/
def indices (sides : Finset Bool) (n h : ℕ) : Finset (Index n) := sides ×ˢ powersetCard h univ

/-- Their number. -/
def number (sides : Finset Bool) (h n : ℕ) : ℕ := #sides * n.choose h

variable {sides : Finset Bool} {n h k : ℕ}

lemma mem_indices {I : Index n} : I ∈ indices sides n h ↔ I.1 ∈ sides ∧ #I.2 = h := by simp [indices, mem_powersetCard]

lemma card_indices : #(indices sides n h) = number sides h n := by simp [indices, number]

abbrev Idx (sides : Finset Bool) (h n : ℕ) := {I : Index n // I ∈ indices sides n h}

lemma card_idx : Fintype.card (Idx sides h n) = number sides h n := by
  rw [Fintype.card_coe, card_indices]

lemma idx_card (I : Idx sides h n) : #I.1.2 = h := (mem_indices.1 I.2).2

lemma shared_comm (I J : Index n) : shared I J = shared J I := by
  unfold shared; rw [inter_comm]; simp only [eq_comm]

/-- Sharing all lines means equality. -/
lemma shared_lt {I J : Index n} (hI : #I.2 = h) (hJ : #J.2 = h) (h0 : 0 < h) (hIJ : I ≠ J) : shared I J < h := by
  unfold shared
  split_ifs with q
  · refine lt_of_le_of_ne ((card_le_card inter_subset_left).trans hI.le) fun e => hIJ ?_
    have a : I.2 ∩ J.2 = I.2 := eq_of_subset_of_card_le inter_subset_left (by rw [hI, e])
    have b : I.2 ∩ J.2 = J.2 := eq_of_subset_of_card_le inter_subset_right (by rw [hJ, e])
    exact Prod.ext q (a.symm.trans b)
  · exact h0

/-- Pairwise without common lines. -/
def Apart (L : Fin k → Index n) : Prop := ∀ i j, i ≠ j → shared (L i) (L j) = 0

/-- The number of sets with j lines in common with an apart tuple. -/
lemma overlap_count (L : Fin k → Index n) (hL : ∀ i, #(L i).2 = h) (d : Apart L) (j : ℕ) :
    #{J ∈ indices sides n h | ∑ i, shared J (L i) = j} ≤ 2 * (2 ^ (k * h) * n ^ (h - j)) := by
  set U : Bool → Finset (Fin n) := fun s => (univ.filter fun i => (L i).1 = s).biUnion fun i => (L i).2 with hU
  have cU : ∀ s, #(U s) ≤ k * h := fun s => by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => (hL i).le).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp))
  have key : ∀ J : Index n, ∑ i, shared J (L i) = #(J.2 ∩ U J.1) := fun J => by
    rw [hU, inter_biUnion, card_biUnion]
    · rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      unfold shared; simp only [eq_comm]
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, mem_filter] at ha hb
      have q := d a b hab
      unfold shared at q
      rw [ite_eq_left (ha.trans hb.symm), card_eq_zero] at q
      exact (disjoint_iff_inter_eq_empty.2 q).mono inter_subset_right inter_subset_right
  calc _ ≤ #((univ : Finset Bool).biUnion fun s => ((U s).powerset ×ˢ powersetCard (h - j) univ).image fun P => ((s, P.1 ∪ P.2) : Index n)) := by
        refine card_le_card fun J hJ => ?_
        rw [mem_filter, mem_indices, key] at hJ
        rw [mem_biUnion]
        refine ⟨J.1, mem_univ _, mem_image.2 ⟨(J.2 ∩ U J.1, J.2 \ U J.1), ?_, ?_⟩⟩
        · rw [mem_product, mem_powerset, mem_powersetCard]
          refine ⟨inter_subset_right, subset_univ _, ?_⟩
          have := card_inter_add_card_sdiff J.2 (U J.1)
          dsimp only; omega
        · exact Prod.ext rfl (by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto)
    _ ≤ ∑ s : Bool, 2 ^ (k * h) * n ^ (h - j) := by
        refine card_biUnion_le.trans (sum_le_sum fun s _ => card_image_le.trans ?_)
        rw [card_product, card_powerset, card_powersetCard, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (cU s)) (Nat.choose_le_pow _ _)
    _ = _ := by simp

lemma overlap_le (L : Fin k → Index n) (d : Apart L) {J : Index n} (hJ : #J.2 = h) : ∑ i, shared J (L i) ≤ h := by
  set U : Finset (Fin n) := (univ.filter fun i => (L i).1 = J.1).biUnion fun i => (L i).2 with hU
  have : ∑ i, shared J (L i) = #(J.2 ∩ U) := by
    rw [hU, inter_biUnion, card_biUnion]
    · rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      unfold shared; simp only [eq_comm]
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, mem_filter] at ha hb
      have q := d a b hab
      unfold shared at q
      rw [ite_eq_left (ha.trans hb.symm), card_eq_zero] at q
      exact (disjoint_iff_inter_eq_empty.2 q).mono inter_subset_right inter_subset_right
  rw [this, ← hJ]; exact card_le_card inter_subset_left

/-- Sums over the overlapping indices by the number of common lines. -/
lemma overlap_sum (L : Fin k → Index n) (hL : ∀ i, #(L i).2 = h) (d : Apart L) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∑ J ∈ indices sides n h with ∑ i, shared J (L i) ≠ 0, F (∑ i, shared J (L i)) ≤
      ∑ j ∈ Icc 1 h, 2 * (2 ^ (k * h) * (n : ℝ) ^ (h - j)) * F j := by
  have m : ∀ J ∈ {J ∈ indices sides n h | ∑ i, shared J (L i) ≠ 0}, ∑ i, shared J (L i) ∈ Icc 1 h := fun J hJ => by
    rw [mem_filter, mem_indices] at hJ
    exact mem_Icc.2 ⟨Nat.pos_of_ne_zero hJ.2, overlap_le L d hJ.1.2⟩
  rw [← sum_fiberwise_of_maps_to m]
  refine sum_le_sum fun j hj => ?_
  rw [sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF j)
  have := (card_le_card (filter_subset_filter (fun J => ∑ i, shared J (L i) = j)
    (filter_subset (fun J => ∑ i, shared J (L i) ≠ 0) (indices sides n h)))).trans (overlap_count (sides := sides) L hL d j)
  exact_mod_cast this

/-- The apart tuples. -/
def apart (sides : Finset Bool) (h n k : ℕ) : Finset (Fin k → Idx sides h n) := univ.filter fun L => Apart fun i => (L i).1

lemma apart_le : #(apart sides h n k) ≤ number sides h n ^ k :=
  (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fun, card_idx, Fintype.card_fin])

lemma apart_step (hn : 0 < n) : (#(apart sides h n k) : ℝ) * (number sides h n - h * (2 * (2 ^ (k * h) * (n : ℝ) ^ (h - 1)))) ≤ #(apart sides h n (k + 1)) := by
  have e : ∀ L ∈ apart sides h n k, (number sides h n : ℝ) - h * (2 * (2 ^ (k * h) * (n : ℝ) ^ (h - 1))) ≤
      #{J : Idx sides h n | ∑ i, shared J.1 (L i).1 = 0} := by
    intro L hL
    have hL := (mem_filter.1 hL).2
    have s := overlap_sum (sides := sides) (h := h) (fun i => (L i).1) (fun i => idx_card _) hL (fun _ => 1) fun _ => zero_le_one
    have c : #{J : Idx sides h n | ∑ i, shared J.1 (L i).1 = 0} + #{J ∈ indices sides n h | ∑ i, shared J (L i).1 ≠ 0} = number sides h n := by
      rw [← card_indices, ← card_filter_add_card_filter_not (s := indices sides n h) (fun J => ∑ i, shared J (L i).1 = 0)]
      congr 1
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1; ext J; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists]
      exact ⟨fun ⟨a, b, c, d⟩ => d ▸ ⟨b, c⟩, fun ⟨a, b⟩ => ⟨J, a, b, rfl⟩⟩
    have c' : (#{J : Idx sides h n | ∑ i, shared J.1 (L i).1 = 0} : ℝ) + #{J ∈ indices sides n h | ∑ i, shared J (L i).1 ≠ 0} = number sides h n := by
      exact_mod_cast c
    rw [sum_const, nsmul_eq_mul, mul_one] at s
    have t : ∑ j ∈ Icc 1 h, 2 * (2 ^ (k * h) * (n : ℝ) ^ (h - j)) * 1 ≤ h * (2 * (2 ^ (k * h) * (n : ℝ) ^ (h - 1))) := by
      refine (sum_le_card_nsmul _ _ (2 * (2 ^ (k * h) * (n : ℝ) ^ (h - 1))) fun j hj => ?_).trans (le_of_eq (by simp))
      rw [mul_one]
      have : (n : ℝ) ^ (h - j) ≤ (n : ℝ) ^ (h - 1) := pow_le_pow_right₀ (by exact_mod_cast hn) (by have := mem_Icc.1 hj; omega)
      gcongr
    linarith
  have inj : #((apart sides h n k).sigma fun L => {J : Idx sides h n | ∑ i, shared J.1 (L i).1 = 0}) ≤ #(apart sides h n (k + 1)) := by
    refine card_le_card_of_injOn (fun s => Fin.cons s.2 s.1) ?_ ?_
    · intro s hs
      have hs := mem_sigma.1 hs
      have h1 := (mem_filter.1 hs.1).2
      have h2 := (mem_filter.1 hs.2).2
      rw [sum_eq_zero_iff] at h2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      intro i j
      refine Fin.cases (Fin.cases (fun q => absurd rfl q) (fun j _ => ?_) j) (fun i => Fin.cases (fun _ => ?_) (fun j q => ?_) j) i
      · simpa using h2 j (mem_univ _)
      · simpa [shared_comm] using h2 i (mem_univ _)
      · simpa using h1 i j fun r => q (congrArg Fin.succ r)
    · rintro ⟨L, J⟩ _ ⟨L', J'⟩ _ q
      have := Fin.cons_inj.1 q
      obtain ⟨a, b⟩ := this
      dsimp only at a b; subst a; subst b; rfl
  rw [card_sigma] at inj
  calc _ = ∑ L ∈ apart sides h n k, ((number sides h n : ℝ) - h * (2 * (2 ^ (k * h) * (n : ℝ) ^ (h - 1)))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ L ∈ apart sides h n k, (#{J : Idx sides h n | ∑ i, shared J.1 (L i).1 = 0} : ℝ) := sum_le_sum e
    _ ≤ _ := by exact_mod_cast inj

end BallsGumbel
