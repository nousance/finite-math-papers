module

public import Review.MarginPolyProof.Orbit
public import Review.MarginGainProof.OneSide

@[expose] public section

/-! # Counting at the first marked precision

A bad starting array is handled separately by the one-relation estimate.
For later marks we charge the predecessor. The exceptional sets of residue
classes need only have small cardinality, with no distributional hypothesis
on an actual relation of a random table. -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginLowRank MarginGain
open scoped Classical

variable {n d s S K : ℕ} {C : ℝ}

def Both (w : Lift n) : Prop :=
  ∀ u : ZMod 2, ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ < #{i | par (w (some i)) = u}

def Relation (X : Table n n) (w : Lift n) : Prop :=
  ∀ j, ∑ i, (if X i j then w (some i) else 0) = w none

lemma extract {X : Table n n} (h : LongRel 1 (scaleW 1 n) X) :
    ∃ w : Lift n, Normal w ∧ Both w ∧ Relation X w := by
  obtain ⟨i₀, ι, V, -, h1, h2, h3⟩ := h
  obtain ⟨q, hq⟩ := h2 0
  let w : Lift n := fun o => o.elim q (fun i => V i 0)
  refine ⟨w, ⟨⟨i₀, (h1 0).1⟩, ⟨ι 0, by simpa [w] using (h1 0).2 0⟩⟩, ?_, hq⟩
  intro u
  have h := h3 (fun _ => 1) (by intro e; exact one_ne_zero (congrFun e 0)) u
  simp only [scaleW, Fin.sum_univ_one, mul_one, Nat.add_lt_add_iff_right] at h
  exact h

lemma relation_balance {X : Table n n} {w : Lift n} (reg : Reg d d X) (rel : Relation X w) :
    Balanced d w := by
  calc (n : OddQ) * w none = ∑ j : Fin n, ∑ i, (if X i j then w (some i) else 0) := by
          unfold Relation at rel
          simp [rel, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← reg.1 i, Nat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro j _
      cases X i j <;> simp

lemma relation_slice {X : Table n n} {w : Lift n} (reg : Reg d d X) (rel : Relation X w)
    (s : ℕ) : X ∈ slice d (reduce s w) := by
  refine mem_filter.2 ⟨mem_univ _, reg, fun j => ?_⟩
  unfold admits reduce
  rw [← rel j, map_sum]
  apply sum_congr rfl
  intro i _
  cases h : X i j <;> simp [h]

def prev (u : Point n (s + 1)) : Point n s :=
  fun i => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ s)) (ZMod (2 ^ s)) (u i)

lemma prev_reduce (w : Lift n) (s : ℕ) : prev (reduce (s + 1) w) = reduce s w :=
  funext fun i => red_cast (Nat.le_succ s) (w i)

/-- The mark at step s is at modulus 2^(s+1). -/
abbrev Marks (n : ℕ) := ∀ s : ℕ, Finset (Point n (s + 1))

/-- Exceptional starting coefficient vectors. Only the set at S is used. -/
abbrev Exception (n : ℕ) := ∀ s : ℕ, (Fin n → ZMod (2 ^ s)) → Prop

/-- Analytic input on torus moments. It only concerns residue classes of
coefficient vectors and targets satisfying the reduced rational equation.
No singularity or rank event enters the hypothesis. -/
def Continuation (C : ℝ) (n d S K : ℕ) (E : Exception n) (M : Marks n) : Prop :=
  ∀ w : Lift n, Balanced d w → Normal w → Both w →
    ¬ E S (fun i => red S (w (some i))) →
      ∀ t, S ≤ t → t ≤ K →
        (∀ j, S ≤ j → j < t → reduce (j + 1) w ∉ M j) → Small C d (reduce t w)

/-- Slices at unmarked predecessors of marked points. -/
def charged (C : ℝ) (d s : ℕ) (M : Marks n) : Finset (Table n n) :=
  ((M s).filter (fun u => Small C d (prev u))).biUnion fun u => slice d (prev u)

def charges (C : ℝ) (d S K : ℕ) (M : Marks n) : Finset (Table n n) :=
  (Ico S K).biUnion fun s => charged C d s M

/-- Deterministic first-mark decomposition. -/
theorem cover {E : Exception n} {M : Marks n} (h : Continuation C n d S K E M)
    (hSK : S ≤ K) {X : Table n n} (reg : Reg d d X) (long : LongRel 1 (scaleW 1 n) X) :
    OneRel (fun s u => s = S → E s u) X ∨ X ∈ charges C d S K M ∨ X ∈ survivors C n d K := by
  obtain ⟨w, norm, both, rel⟩ := extract long
  by_cases bad : E S (fun i => red S (w (some i)))
  · left
    exact ⟨fun i => w (some i), norm.1, norm.2, both, ⟨w none, rel⟩,
      fun s _ hs => by subst s; exact bad⟩
  right
  have bal := relation_balance reg rel
  have h' := h w bal norm both bad
  by_cases failure : ∃ j, S ≤ j ∧ j < K ∧ reduce (j + 1) w ∈ M j
  · left
    let s := Nat.find failure
    obtain ⟨hs, hsK, mem⟩ := Nat.find_spec failure
    have sm : Small C d (reduce s w) :=
      h' s hs hsK.le fun j hj hj' hmem =>
        Nat.find_min failure hj' ⟨hj, hj'.trans hsK, hmem⟩
    refine mem_biUnion.2 ⟨s, mem_Ico.2 ⟨hs, hsK⟩, mem_biUnion.2
      ⟨reduce (s + 1) w, mem_filter.2 ⟨mem, ?_⟩, ?_⟩⟩
    · rw [prev_reduce]; exact sm
    · rw [prev_reduce]; exact relation_slice reg rel s
  · right
    have sm := h' K hSK le_rfl fun j hj hj' hmem => failure ⟨j, hj, hj', hmem⟩
    exact mem_filter.2 ⟨mem_univ _, w, bal, norm, sm, relation_slice reg rel K⟩

/-- A stronger bound than needed, chosen to make the cost of a marked step at most C/b. -/
def Budget (d S K : ℕ) (M : Marks n) : Prop :=
  ∀ s, S ≤ s → s < K → #(M s) * n.choose d * 2 ^ s ≤ (2 ^ s) ^ n

theorem charged_count (hC : 0 ≤ C) {M : Marks n}
    (hm : #(M s) * n.choose d * 2 ^ s ≤ (2 ^ s) ^ n) :
    (n.choose d : ℝ) * #(charged C d s M) ≤ C * total n d := by
  let F := (M s).filter fun u => Small C d (prev u)
  have low : (#(charged C d s M) : ℝ) ≤ ∑ u ∈ F, (#(slice d (prev u)) : ℝ) := by
    unfold charged
    exact_mod_cast card_biUnion_le
  have budget : (#F : ℝ) * n.choose d * 2 ^ s ≤ ((2 : ℝ) ^ s) ^ n := by
    have := Nat.mul_le_mul_right (2 ^ s) (Nat.mul_le_mul_right (n.choose d) (card_filter_le
      (M s) (fun u => Small C d (prev u))))
    exact_mod_cast this.trans hm
  have hT := total_nonneg n d
  apply le_of_mul_le_mul_left _ (show 0 < ((2 : ℝ) ^ s) ^ n by positivity)
  rw [mul_left_comm]
  calc _ ≤ (n.choose d : ℝ) * (((2 : ℝ) ^ s) ^ n * ∑ u ∈ F, (#(slice d (prev u)) : ℝ)) := by gcongr
    _ ≤ (n.choose d : ℝ) * ∑ _ ∈ F, C * (2 : ℝ) ^ s * total n d := by
      rw [mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ hu => small_count (mem_filter.1 hu).2)
        (Nat.cast_nonneg _)
    _ = (#F * n.choose d * 2 ^ s : ℝ) * (C * total n d) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

theorem charges_count (hC : 0 ≤ C) {M : Marks n} (hm : Budget d S K M) (hK : K ≤ n) :
    (n.choose d : ℝ) * #(charges C d S K M) ≤ n * (C * total n d) := by
  have hT := total_nonneg n d
  have steps : (#(Ico S K) : ℝ) ≤ n := by
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : K - S ≤ n)
  calc _ ≤ (n.choose d : ℝ) * ∑ s ∈ Ico S K, (#(charged C d s M) : ℝ) :=
        mul_le_mul_of_nonneg_left (by unfold charges; exact_mod_cast card_biUnion_le)
          (Nat.cast_nonneg _)
    _ ≤ ∑ _ ∈ Ico S K, C * total n d := by
      rw [mul_sum]
      exact sum_le_sum fun s hs => charged_count hC (hm s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2)
    _ = #(Ico S K) * (C * total n d) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

end MarginPoly
