module

public import Review.SymmLawsEdgesProof.Rank
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # From tables of bits to labelled graphs -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

/-- The real adjacency matrix. -/
def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

/-- `N(n,m,= t)` or `N(n,m,≤ t)`. -/
def count (n m t : ℕ) (exactRank : Bool) : ℕ :=
  {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m ∧
    if exactRank then (adjacency G).rank = t else (adjacency G).rank ≤ t}.ncard

/-- The graph with a symmetric table. -/
def toGraph {I : Type} (X : I → I → Bool) (hs : ∀ i j, X i j = X j i) (h0 : ∀ i, X i i = false) :
    SimpleGraph I where
  Adj i j := X i j = true
  symm := ⟨fun i j h => by rw [hs]; exact h⟩
  loopless := ⟨fun i h => by rw [h0] at h; exact absurd h (by simp)⟩

theorem twice_edges {I : Type} [Fintype I] (G : SimpleGraph I) :
    2 * G.edgeSet.ncard = ∑ i, ∑ j, if G.Adj i j then 1 else 0 := by
  have := G.sum_degrees_eq_twice_card_edges
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, ← this]
  refine sum_congr rfl fun i _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]

theorem relabel_sum {I : Type} [Fintype I] {n : ℕ} (e : Fin n ≃ I) (f : I → I → ℕ) :
    ∑ i, ∑ j, f (e i) (e j) = ∑ i, ∑ j, f i j := by
  rw [← e.sum_comp]; exact sum_congr rfl fun i _ => e.sum_comp _

/-- Append a hub joined to the old vertices as in `w` and a leaf joined to the hub. -/
def full {J : Type} (A : J → J → Bool) (w : J → Bool) : Option (Option J) → Option (Option J) → Bool
  | some (some i), some (some j) => A i j
  | some (some i), some none => w i
  | some none, some (some j) => w j
  | some none, none => true
  | none, some none => true
  | _, _ => false

theorem full_rank {J : Type} [Fintype J] (A : J → J → Bool) (w : J → Bool) :
    (real (full A w)).rank = (real A).rank + 2 := by
  rw [← FiniteMath.Verification.SymmetricRepair.attach_rank (real A) (fun i => if w i = true then 1 else 0)
    (fun i => if w i = true then 1 else 0) 0]
  congr 1
  ext i j
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp [real, full, FiniteMath.Verification.SymmetricRepair.attach]
  all_goals congr

theorem bit_nat (b : Bool) {_ : Decidable (b = true)} : (if b = true then 1 else 0) = b.toNat := by
  cases b <;> simp

theorem full_sum {J : Type} [Fintype J] (A : J → J → Bool) (w : J → Bool) :
    ∑ i, ∑ j, (if full A w i j = true then 1 else 0) =
      ∑ i, ∑ j, (if A i j = true then 1 else 0) + 2 * ones w + 2 := by
  simp only [ones, bit_nat]
  simp only [Fintype.sum_option, full, sum_add_distrib, Bool.toNat_false, Bool.toNat_true,
    sum_const_zero, add_zero, zero_add]
  ring

/-- Pair the `a` pivotal positions with old neighbours of the hub, choose `y` ones elsewhere. -/
theorem family_count {F J : Type} [Fintype F] [Fintype J] {n m r y z : ℕ} (hn : n = Fintype.card J + 2)
    (C : (F → Bool) → J → J → Bool) (hs : ∀ x i j, C x i j = C x j i) (h0 : ∀ x i, C x i i = false)
    (hinj : Function.Injective C) (hsum : ∀ x, ∑ i, ∑ j, (if C x i j = true then 1 else 0) = 2*(z + ones x))
    (R : Finset F) (hR : R.card ≤ Fintype.card J)
    (hrep : ∀ x : F → Bool, ∃ x' : F → Bool, (∀ f ∉ R, x' f = x f) ∧ (real (C x')).rank = r)
    (hm : m = z + 1 + R.card + y) :
    (Fintype.card F + Fintype.card J - 2*R.card).choose y ≤ count n m (r+2) true := by
  obtain ⟨par⟩ : Nonempty (↥R ↪ J) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  refine (pair_count y R par (fun x => (real (C x)).rank = r) hrep).trans ?_
  have fs : ∀ x w i j, full (C x) w i j = full (C x) w j i := by
    intro x w i j
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [full, hs x]
  have f0 : ∀ x w i, full (C x) w i i = false := by
    intro x w i
    rcases i with _ | _ | i <;> simp [full, h0]
  let e : Fin n ≃ Option (Option J) := (Fintype.equivFinOfCardEq (by simp [hn])).symm
  let g : (F → Bool) × (J → Bool) → SimpleGraph (Fin n) := fun p =>
    toGraph (fun i j => full (C p.1) p.2 (e i) (e j)) (fun i j => fs _ _ _ _) (fun i => f0 _ _ _)
  have ginj : Function.Injective g := by
    rintro ⟨x, w⟩ ⟨x', w'⟩ h
    have h1 : ∀ i j, full (C x) w i j = full (C x') w' i j := by
      intro i j
      have := congrArg (fun G : SimpleGraph (Fin n) => G.Adj (e.symm i) (e.symm j)) h
      simp only [g, toGraph, Equiv.apply_symm_apply, eq_iff_iff] at this
      exact Bool.eq_iff_iff.2 this
    have h2 : x = x' := hinj (by funext i j; exact h1 (some (some i)) (some (some j)))
    have h3 : w = w' := by funext i; exact h1 (some (some i)) (some none)
    rw [h2, h3]
  unfold count
  rw [← card_image_of_injective _ ginj, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro G hG
  obtain ⟨⟨x, w⟩, hp, rfl⟩ := mem_image.1 (mem_coe.1 hG)
  simp only [mem_filter, mem_univ, true_and] at hp
  obtain ⟨hr, ho⟩ := hp
  refine ⟨?_, ?_⟩
  · have h1 := twice_edges (g (x, w))
    have h2 := relabel_sum e fun i j => if full (C x) w i j = true then 1 else 0
    have h3 := full_sum (C x) w
    rw [hsum] at h3
    have h4 : ∑ i, ∑ j, (if (g (x, w)).Adj i j then 1 else 0) = ∑ i, ∑ j, if full (C x) w (e i) (e j) = true then 1 else 0 :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl
    omega
  · simp only [ite_true]
    have : adjacency (g (x, w)) = (real (full (C x) w)).submatrix e e := by
      ext i j; exact if_congr Iff.rfl rfl rfl
    rw [this, rank_submatrix, full_rank, hr]

end FiniteMath.SymmLaws
