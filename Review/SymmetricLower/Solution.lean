module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Review.SymmetricRepair.Solution

@[expose] public section

/-! # Finite lower bounds for symmetric binary matrices

Paper 11, Propositions 2.1 and 2.4. Rank is over the rationals, both
counts use labelled vertices and there is no implicit order threshold.
The parameter `hollow` forces zeros on the diagonal when it is true.
The parameter `exactRank` asks for rank exactly `t` when it is true. -/

noncomputable section
namespace FiniteMath.Verification.SymmetricLower
open Finset
open scoped Classical

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

variable {n : ℕ}

def rational (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

def freeEdges (n a b : ℕ) : ℕ :=
  a.choose 2 + a * (n - a) + b.choose 2

/-- The first `a` vertices are hubs. The next `b` form the inner block. -/
def allowed (a b : ℕ) (i j : Fin n) : Prop :=
  i.val < a ∨ j.val < a ∨ (i.val < a+b ∧ j.val < a+b)

def edges (n a b : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ allowed a b p.1 p.2

def supported (X : Board n) (a b : ℕ) : Prop :=
  Good X true ∧ ∀ i j, X i j = true → allowed a b i j

private lemma ceiling_add (A B : Matrix (Fin n) (Fin n) ℚ) :
    (A+B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin (A+B), ← Matrix.finrank_range_mulVecLin A,
    ← Matrix.finrank_range_mulVecLin B, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma ceiling_rows (A : Matrix (Fin n) (Fin n) ℚ) {k : ℕ}
    (hz : ∀ i j, k ≤ i.val → A i j = 0) : A.rank ≤ k := by
  let s := univ.filter fun i : Fin n => i.val < k
  have hs : Function.support A.row ⊆ s := by
    rw [Function.support_subset_iff']
    intro i hi
    have h : k ≤ i.val := Nat.le_of_not_gt fun hlt => hi (mem_filter.mpr ⟨mem_univ i, hlt⟩)
    funext j
    exact hz i j h
  calc
    A.rank ≤ s.card := A.rank_le_card_of_support_subset s hs
    _ ≤ (range k).card := by
      refine card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
      intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    _ = k := card_range k

private theorem ceiling (a b : ℕ) (X : Board n) (hx : supported X a b) :
    (rational X).rank ≤ 2*a+b := by
  -- The hub rows have rank at most a. The other rows use only the first a+b columns.
  let A : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => if i.val < a then rational X i j else 0
  let B := rational X - A
  have hA : A.rank ≤ a := by
    apply ceiling_rows
    intro i j hi
    simp [A, Nat.not_lt.mpr hi]
  have hB : B.rank ≤ a+b := by
    rw [← Matrix.rank_transpose]
    apply ceiling_rows
    intro j i hj
    by_cases hi : i.val < a
    · simp [B, A, hi]
    · have hzero : X i j ≠ true := by
        intro h
        rcases hx.2 i j h with h1 | h2 | ⟨_, h3⟩ <;> omega
      simp [B, A, hi, rational, hzero]
  calc
    (rational X).rank = (B+A).rank := by rw [show B+A = rational X from sub_add_cancel _ _]
    _ ≤ B.rank + A.rank := ceiling_add _ _
    _ ≤ a+b+a := Nat.add_le_add hB hA
    _ = 2*a+b := by omega

/-- The hollow clique has zero kernel except in order one. -/
private theorem witness_clique (b : ℕ) (hb : b ≠ 1) :
    ((Matrix.of fun _ _ : Fin b => (1 : ℚ)) - 1).det ≠ 0 := by
  let J := Matrix.of fun _ _ : Fin b => (1 : ℚ)
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (J - 1).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  have he (i : Fin b) : (∑ j, v j) = v i := by
    simpa [J, Matrix.mulVec, dotProduct] using congrFun hv i
  have hs : (∑ _ : Fin b, ∑ j, v j) = ∑ i, v i :=
    sum_congr rfl fun i _ => he i
  have hz : ((b : ℚ) - 1) * (∑ j, v j) = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    simpa using hs
  have hb' : (b : ℚ) ≠ 1 := by exact_mod_cast hb
  funext i
  exact (he i).symm.trans ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hb'))

private theorem witness (n a b : ℕ) (h : 2*a+b ≤ n) (hb : b ≠ 1) :
    ∃ X : Board n, supported X a b ∧ 2*a+b ≤ (rational X).rank := by
  -- Each hub is paired with its own leaf after the clique.
  let X : Board n := fun i j => decide (
    (i.val < a ∧ j.val = a+b+i.val) ∨
    (j.val < a ∧ i.val = a+b+j.val) ∨
    (a ≤ i.val ∧ i.val < a+b ∧ a ≤ j.val ∧ j.val < a+b ∧ i.val ≠ j.val))
  refine ⟨X, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j
      apply Bool.eq_iff_iff.mpr
      simp only [X, decide_eq_true_eq]
      omega
    · intro _ i
      simp only [X, decide_eq_false_iff_not]
      omega
    · intro i j hij
      simp only [X, decide_eq_true_eq] at hij
      unfold allowed
      omega
  let hub : Fin a → Fin n := fun i => ⟨i.val, by omega⟩
  let leaf : Fin a → Fin n := fun i => ⟨a+b+i.val, by omega⟩
  let inner : Fin b → Fin n := fun i => ⟨a+i.val, by omega⟩
  let f := Sum.elim (Sum.elim hub leaf) inner
  let g := Sum.elim (Sum.elim leaf hub) inner
  -- Exchange hubs and leaves on the column side to get an identity block.
  have hm : (rational X).submatrix f g =
      Matrix.fromBlocks (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) ℚ) 0 0
        ((Matrix.of fun _ _ : Fin b => (1 : ℚ)) - 1) := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [rational, X, f, g, hub, leaf, inner, Matrix.one_apply, Fin.ext_iff] <;>
      first | omega | split_ifs <;> first | rfl | omega | norm_num
  have hd : ((rational X).submatrix f g).det ≠ 0 := by
    rw [hm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact witness_clique b hb
  have hr := (rational X).rank_submatrix_le f g
  rw [Matrix.rank_of_det_ne_zero hd] at hr
  simpa [Fintype.card_sum, two_mul] using hr

private theorem size_edges (n a b : ℕ) (h : a+b ≤ n) :
    (edges n a b).card = freeEdges n a b := by
  let H := univ.filter (fun i : Fin n => i.val < a)
  let S := univ.filter (fun i : Fin n => i.val < a+b)
  let clique := fun U : Finset (Fin n) => (U ×ˢ U).filter (fun p => p.1 < p.2)
  have sub : H ⊆ S := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (Nat.le_add_right a b)⟩
  have hubs : H.card = a := Fin.card_filter_val_lt.trans (min_eq_right (by omega))
  have inner : (S \ H).card = b := by
    rw [card_sdiff_of_subset sub, hubs]
    have hs : S.card = a+b := Fin.card_filter_val_lt.trans (min_eq_right h)
    rw [hs, Nat.add_sub_cancel_left]
  -- An increasing pair is internal to the hubs, leaves a hub, or lies in the inner block.
  have split : edges n a b = (clique H ∪ H ×ˢ Hᶜ) ∪ clique (S \ H) := by
    ext p
    rw [edges, mem_filter]
    simp only [allowed, clique, mem_union, mem_filter, mem_product, mem_compl, mem_sdiff,
      H, S, mem_univ, true_and, Fin.lt_def]
    omega
  have cross : Disjoint (clique H) (H ×ˢ Hᶜ) := by
    rw [disjoint_left]
    intro p hp hq
    exact mem_compl.mp (mem_product.mp hq).2 (mem_product.mp (mem_filter.mp hp).1).2
  have separate : Disjoint (clique H ∪ H ×ˢ Hᶜ) (clique (S \ H)) := by
    rw [disjoint_left]
    intro p hp hq
    apply (mem_sdiff.mp (mem_product.mp (mem_filter.mp hq).1).1).2
    rcases mem_union.mp hp with hu | hu
    · exact (mem_product.mp (mem_filter.mp hu).1).1
    · exact (mem_product.mp hu).1
  rw [split, card_union_of_disjoint separate, card_union_of_disjoint cross]
  simp only [clique, card_product_filter_lt, card_product, card_compl, Fintype.card_fin,
    hubs, inner, freeEdges]

private theorem fill (n a b : ℕ) :
    ∃ X : (↥(edges n a b) → Bool) → Board n,
      (∀ u, supported (X u) a b) ∧
      (∀ u (p : ↥(edges n a b)), X u p.val.1 p.val.2 = u p) ∧
      (∀ Y : Board n, supported Y a b → ∃ u, X u = Y) ∧
      (∀ i j, ∃ s : Finset ↥(edges n a b), s.card ≤ 1 ∧
        DependsOn (fun u => rational (X u) i j) (s : Set ↥(edges n a b))) := by
  let pair (i j : Fin n) := (min i j, max i j)
  have hmem (i j : Fin n) :
      pair i j ∈ edges n a b ↔ i ≠ j ∧ allowed a b i j := by
    simp only [pair, edges, mem_filter, mem_univ, true_and, min_lt_max]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · have swap : allowed a b j i ↔ allowed a b i j := by
        unfold allowed
        rw [or_left_comm, and_comm]
      rw [min_eq_right h, max_eq_left h, swap]
  let read (u : ↥(edges n a b) → Bool) (p : Fin n × Fin n) :=
    if hp : p ∈ edges n a b then u ⟨p, hp⟩ else false
  let X (u : ↥(edges n a b) → Bool) : Board n := fun i j => read u (pair i j)
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j
      exact congrArg (read u) (Prod.ext (min_comm i j) (max_comm i j))
    · intro _ i
      have h : pair i i ∉ edges n a b := by simp [hmem]
      exact dite_eq_right h
    · intro i j hij
      by_cases h : pair i j ∈ edges n a b
      · exact ((hmem i j).mp h).2
      · simp [X, read, h] at hij
  · intro u p
    have hlt := (mem_filter.mp p.property).2.1
    have hp : pair p.val.1 p.val.2 = p.val :=
      Prod.ext (min_eq_left hlt.le) (max_eq_right hlt.le)
    change read u (pair p.val.1 p.val.2) = u p
    rw [hp]
    exact dite_eq_left p.property
  · intro Y hY
    refine ⟨fun p => Y p.val.1 p.val.2, ?_⟩
    funext i j
    by_cases h : pair i j ∈ edges n a b
    · simp only [X, read, dite_eq_left h, pair]
      rcases le_total i j with hij | hij
      · rw [min_eq_left hij, max_eq_right hij]
      · rw [min_eq_right hij, max_eq_left hij, hY.1.1 j i]
    · have hv : Y i j = false := by
        refine Bool.eq_false_iff.mpr fun hij => h ((hmem i j).mpr ⟨?_, hY.2 i j hij⟩)
        intro he
        subst j
        rw [hY.1.2 rfl i] at hij
        contradiction
      simp only [X, read, dite_eq_right h, hv]
  · intro i j
    by_cases h : pair i j ∈ edges n a b
    · refine ⟨{⟨pair i j, h⟩}, by simp, ?_⟩
      intro u v he
      have hp := he ⟨pair i j, h⟩ (by simp)
      simp only [rational, Matrix.of_apply, X, read, dite_eq_left h, hp]
    · refine ⟨∅, by simp, ?_⟩
      intro u v _
      simp only [rational, Matrix.of_apply, X, read, dite_eq_right h]

/-- Counting twice avoids division, and the added terms avoid truncated differences. -/
private theorem budget_twice_edges (n a b : ℕ) (ha : a ≤ n) :
    2 * freeEdges n a b + a^2 + a + b = 2*a*n + b^2 := by
  have pair (m : ℕ) : 2 * m.choose 2 + m = m^2 := by
    rw [Nat.two_mul_choose_two]
    cases m with
    | zero => rfl
    | succ k => rw [Nat.succ_sub_one]; ring
  have h : a * (n - a) + a * a = a * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ha]
  unfold freeEdges
  linarith only [pair a, pair b, h]

private theorem budget (n t : ℕ) (ht : 2 ≤ t) (hn : t ≤ n) :
    ∃ a b : ℕ, 2*a+b=t ∧ b ≠ 1 ∧
      max (4*t^2) (4*n*t-t^2) ≤ 16*n + 8 * (freeEdges n a b - t) := by
  have paid (a b : ℕ) : freeEdges n a b ≤ freeEdges n a b - t + t := by omega
  rcases le_total (4*n*t-t^2) (4*t^2) with h | h
  · -- The principal block alone suffices.
    rw [max_eq_left h]
    refine ⟨0, t, by omega, by omega, ?_⟩
    linarith only [ht, hn, paid 0 t, budget_twice_edges n 0 t (Nat.zero_le _)]
  · -- Use hubs together with an inner triangle for odd rank.
    rw [max_eq_right h]
    obtain ⟨a, b, hab, hb⟩ : ∃ a b : ℕ, 2*a+b=t ∧ (b=0 ∨ b=3) := by
      by_cases he : t % 2 = 0
      · exact ⟨t/2, 0, by omega, Or.inl rfl⟩
      · exact ⟨(t-3)/2, 3, by omega, Or.inr rfl⟩
    refine ⟨a, b, hab, by omega, ?_⟩
    rw [Nat.sub_le_iff_le_add]
    have he := budget_twice_edges n a b (by omega)
    have hp := paid a b
    subst t
    rcases hb with rfl | rfl <;> linarith only [hn, he, hp, Nat.zero_le a]

/-- A fixed list of positions suffices for *every* assignment elsewhere.
The last-stage bits may depend on the input. Realizing the choices at the
specified positions also lets the original choice be read back. -/
theorem reserve (n a b : ℕ) (h : 2*a+b ≤ n) (hb : b ≠ 1) :
    ∃ R : Finset ↥(edges n a b), R.card ≤ 2*a+b ∧
      ∀ u : ↥(edges n a b) → Bool, ∃ X : Board n,
        supported X a b ∧ (rational X).rank = 2*a+b ∧
        ∀ p : ↥(edges n a b), p ∉ R → X p.val.1 p.val.2 = u p := by
  obtain ⟨X, hs, rd, surj, dep⟩ := fill n a b
  obtain ⟨Y, hy, hr⟩ := witness n a b h hb
  obtain ⟨v, rfl⟩ := surj Y hy
  have ht := hr.antisymm (ceiling a b _ hy)
  obtain ⟨R, _, _, bound, change⟩ :=
    SymmetricRepair.repair_rank (fun u => rational (X u)) dep v
  refine ⟨R, bound.trans ht.ge, fun u => ?_⟩
  obtain ⟨w, he, _, hw⟩ := change u
  exact ⟨X w, hs w, (ceiling a b _ (hs w)).antisymm (ht.le.trans hw),
    fun p hp => (rd w p).trans (he p hp)⟩

#print axioms reserve

/-- Fixed input positions and a construction. The first chooses distinct edges before
seeing the bits. The second builds an admissible graph and the bits can
be decoded by reading precisely those entries, in order. -/
theorem prescribe (n a b : ℕ) (h : 2*a+b ≤ n) (hb : b ≠ 1) :
    ∃ (f : Fin (freeEdges n a b - (2*a+b)) ↪ ↥(edges n a b))
      (build : (Fin (freeEdges n a b - (2*a+b)) → Bool) → Board n),
      ∀ u, supported (build u) a b ∧ (rational (build u)).rank = 2*a+b ∧
        ∀ i, build u (f i).val.1 (f i).val.2 = u i := by
  obtain ⟨R, hr, fix⟩ := reserve n a b h hb
  have hsize : Fintype.card (Fin (freeEdges n a b - (2*a+b))) ≤ Fintype.card ↥(Rᶜ) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_compl, Fintype.card_coe, size_edges n a b (by omega)]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hsize
  let f := g.trans (Function.Embedding.subtype (· ∈ Rᶜ))
  let lift := fun (u : Fin (freeEdges n a b - (2*a+b)) → Bool) =>
    Function.extend f u (fun _ => false)
  choose build ok rank read using fun u => fix (lift u)
  refine ⟨f, build, fun u => ⟨ok u, rank u, fun i => ?_⟩⟩
  exact (read u (f i) (mem_compl.mp (g i).property)).trans
    (f.injective.extend_apply _ _ i)

#print axioms prescribe

/-- Allow all edges meeting a fixed set of `a` hubs, and all edges inside
a disjoint set of `b` vertices. At most `2a+b` dimensions are used. -/
theorem cumulative (n a b : ℕ) (h : a + b ≤ n) (hollow : Bool) :
    2 ^ freeEdges n a b ≤ (family n (2*a+b) hollow false).card := by
  obtain ⟨X, hs, rd, _, _⟩ := fill n a b
  have inj : Function.Injective X := by
    intro u v eq
    funext p
    rw [← rd u p, ← rd v p, eq]
  have mem (u) : X u ∈ family n (2*a+b) hollow false := by
    refine mem_filter.mpr ⟨mem_univ _, ⟨(hs u).1.1, fun _ => (hs u).1.2 rfl⟩, ?_⟩
    simpa using ceiling a b _ (hs u)
  have card := Fintype.card_le_of_injective (fun u => (⟨X u, mem u⟩ :
    ↥(family n (2*a+b) hollow false))) (fun _ _ e => inj (congrArg Subtype.val e))
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, size_edges n a b h] using card

#print axioms cumulative

/-- If `2a+b≤n` and `b≠1`, changing at most `2a+b` prescribed edge bits
suffices to attain this rank. The count below is the resulting bound. -/
theorem exact_family (n a b : ℕ) (h : 2*a+b ≤ n) (hb : b ≠ 1) (hollow : Bool) :
    2 ^ (freeEdges n a b - (2*a+b)) ≤ (family n (2*a+b) hollow true).card := by
  obtain ⟨f, X, ok⟩ := prescribe n a b h hb
  have inj : Function.Injective X := by
    intro u v eq
    funext i
    rw [← (ok u).2.2 i, ← (ok v).2.2 i, eq]
  have mem (u) : X u ∈ family n (2*a+b) hollow true := by
    obtain ⟨hs, hr, _⟩ := ok u
    exact mem_filter.mpr ⟨mem_univ _, ⟨hs.1.1, fun _ => hs.1.2 rfl⟩, by simpa using hr⟩
  have card := Fintype.card_le_of_injective (fun u => (⟨X u, mem u⟩ :
    ↥(family n (2*a+b) hollow true))) (fun _ _ e => inj (congrArg Subtype.val e))
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin] using card

#print axioms exact_family

/-- In bits, log count ≥ max(t²/2, nt/2-t²/8) − 2n. Clear eighths before
exponentiating so the statement uses only integers, with both diagonal
conventions and both kinds of rank constraint. -/
theorem lower (n t : ℕ) (ht : 2 ≤ t) (hn : t ≤ n) (hollow exactRank : Bool) :
    2 ^ max (4*t^2) (4*n*t-t^2) ≤
      2 ^ (16*n) * (family n t hollow exactRank).card ^ 8 := by
  obtain ⟨a, b, rfl, hb, h⟩ := budget n t ht hn
  have hc : 2 ^ (freeEdges n a b - (2*a+b)) ≤ (family n (2*a+b) hollow exactRank).card := by
    cases exactRank with
    | true => exact exact_family n a b hn hb hollow
    | false =>
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)).trans
        (cumulative n a b (by omega) hollow)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ?_
  rw [pow_add, mul_comm 8, pow_mul _ _ 8]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 8)

#print axioms lower

private theorem endpoint_zero_iff (X : Board n) :
    (rational X).rank = 0 ↔ X = fun _ _ => false := by
  constructor
  · intro hr
    funext i j
    cases h : X i j with
    | false => rfl
    | true =>
      let M := (rational X).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
      have hd : M.det ≠ 0 := by
        rw [Matrix.det_fin_one]
        change rational X i j ≠ 0
        simp [rational, h]
      have hm : M.rank ≤ 0 := ((rational X).rank_submatrix_le _ _).trans hr.le
      rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hm
      exact (by decide : ¬ (1 : ℕ) ≤ 0) hm |>.elim
  · rintro rfl
    have h : rational (n := n) (fun _ _ => false) = 0 := by
      ext i j
      simp [rational]
    rw [h, Matrix.rank_zero]

/-- The all-zero matrix is the only rank-zero matrix. -/
theorem zero (n : ℕ) (hollow : Bool) : (family n 0 hollow true).card = 1 := by
  refine Finset.card_eq_one.mpr ⟨fun _ _ => false, ?_⟩
  ext X
  rw [family, mem_filter, and_iff_right (mem_univ _), mem_singleton]
  change Good X hollow ∧ (rational X).rank = 0 ↔ _
  rw [endpoint_zero_iff]
  refine ⟨And.right, ?_⟩
  rintro rfl
  exact ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩

private def endpointProduct (v : Fin n → Bool) : Board n := fun i j => v i && v j

private theorem endpoint_injective : Function.Injective (endpointProduct (n := n)) := by
  intro u v h
  funext i
  simpa [endpointProduct] using congrFun (congrFun h i) i

/-- A vanishing principal minor determines each bit from the diagonal. -/
private theorem endpoint_form (X : Board n) (hs : ∀ i j, X i j = X j i)
    (hr : (rational X).rank = 1) : X = endpointProduct (fun i => X i i) := by
  funext i j
  let M := (rational X).submatrix ![i, j] ![i, j]
  have hd : M.det = 0 := by
    by_contra h
    have hm : M.rank ≤ 1 := ((rational X).rank_submatrix_le _ _).trans hr.le
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hm
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hm
  rw [Matrix.det_fin_two] at hd
  change rational X i i * rational X j j - rational X i j * rational X j i = 0 at hd
  simp only [rational, Matrix.of_apply, ← hs i j] at hd
  change X i j = (X i i && X j j)
  cases hi : X i i <;> cases hj : X j j <;> cases hij : X i j <;> simp [hi, hj, hij] at hd ⊢

private theorem endpoint_nonempty (X : Board n) (hs : ∀ i j, X i j = X j i)
    (hr : (rational X).rank = 1) : (fun i => X i i) ≠ fun _ => false := by
  intro hz
  have h := endpoint_form X hs hr
  rw [hz] at h
  exact Nat.zero_ne_one (((endpoint_zero_iff X).mpr h).symm.trans hr)

/-- A nonempty graph has rank at least two. -/
theorem one_hollow (n : ℕ) : (family n 1 true true).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro X hX
  obtain ⟨hg, hr⟩ := (mem_filter.mp hX).2
  exact endpoint_nonempty X hg.1 hr (funext (hg.2 rfl))

private theorem endpoint_rank_one (v : Fin n → Bool) (hv : v ≠ fun _ => false) :
    (rational (endpointProduct v)).rank = 1 := by
  let w : Fin n → ℚ := fun i => if v i then 1 else 0
  have h : rational (endpointProduct v) = Matrix.vecMulVec w w := by
    ext i j
    rw [Matrix.vecMulVec_apply]
    cases hi : v i <;> cases hj : v j <;> simp [rational, endpointProduct, w, hi, hj]
  apply le_antisymm
  · rw [h]
    exact Matrix.rank_vecMulVec_le _ _
  · apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    apply hv
    apply endpoint_injective
    exact (endpoint_zero_iff _).mp hz

/-- With the diagonal free, each nonempty vertex subset gives one matrix of rank one. -/
theorem one_free (n : ℕ) : (family n 1 false true).card = 2^n-1 := by
  let S := (univ : Finset (Fin n → Bool)).erase (fun _ => false)
  have h : family n 1 false true = S.image endpointProduct := by
    ext X
    rw [family, mem_filter, and_iff_right (mem_univ _), mem_image]
    change Good X false ∧ (rational X).rank = 1 ↔ _
    constructor
    · rintro ⟨hg, hr⟩
      exact ⟨fun i => X i i, mem_erase.mpr ⟨endpoint_nonempty X hg.1 hr, mem_univ _⟩,
        (endpoint_form X hg.1 hr).symm⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨?_, ?_⟩, endpoint_rank_one v (mem_erase.mp hv).1⟩
      · exact fun i j => Bool.and_comm (v i) (v j)
      · simp
  rw [h, card_image_of_injective _ endpoint_injective]
  simp only [S, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

#print axioms zero
#print axioms one_hollow
#print axioms one_free

end FiniteMath.Verification.SymmetricLower
