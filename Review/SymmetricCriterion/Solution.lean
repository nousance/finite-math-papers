module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Ring
public import Review.SymmetricQuadratic.Solution

@[expose] public section

/-! # A linear obstruction for hollow symmetric and alternating matrices

In any field the absence of a primitive integer relation forces a bound on
the order in terms of the rank. Only the upper triangle must lie in L for
the alternating case. The primitivity and entry conditions are the same as
in the separate square-root construction. -/

noncomputable section
namespace FiniteMath.Verification.SymmetricCriterion
open Matrix Finset
open scoped Classical
variable {K : Type} [Field K]

/-- Integer coefficients, with their sum equal to one over the integers. -/
def Primitive (L : Finset K) : Prop :=
  ∃ z : K → ℤ, (∑ l ∈ L, z l) = 1 ∧ (∑ l ∈ L, z l • l) = 0

def Allowed (L : Finset K) (skew : Bool) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, i < j → A i j ∈ L) ∧
    ∀ i j, A j i = if skew then -A i j else A i j

/-- The integer coefficient sums that occur on zero relations form a subgroup. -/
private theorem totals (L : Finset K) (hn : ¬Primitive L) :
    ∃ D : AddSubgroup ℤ, (1 : ℤ) ∉ D ∧ ∀ (I : Type) [Fintype I] (a : I → ℤ) (l : I → ↥L),
      (∑ i, a i • (l i).val) = 0 → (∑ i, a i) ∈ D := by
  let D : AddSubgroup ℤ := {
    carrier := {t | ∃ z : K → ℤ, (∑ x ∈ L, z x) = t ∧ (∑ x ∈ L, z x • x) = 0}
    zero_mem' := ⟨fun _ => 0, by simp, by simp⟩
    add_mem' := by
      rintro t u ⟨z, hz, ez⟩ ⟨w, hw, ew⟩
      refine ⟨fun x => z x + w x, ?_, ?_⟩
      · rw [sum_add_distrib, hz, hw]
      · simp only [add_smul, sum_add_distrib, ez, ew, add_zero]
    neg_mem' := by
      rintro t ⟨z, hz, ez⟩
      refine ⟨fun x => -z x, ?_, ?_⟩
      · rw [sum_neg_distrib, hz]
      · simp only [neg_smul, sum_neg_distrib, ez, neg_zero]
  }
  refine ⟨D, hn, ?_⟩
  intro I inst a l h
  -- Collect all coefficients of each letter, including repeated letters.
  refine ⟨fun x => ∑ i, if (l i).val = x then a i else 0, ?_, ?_⟩
  · rw [sum_comm]
    simp
  · simp only [sum_smul, ite_smul, zero_smul]
    rw [sum_comm]
    simpa using h

private def signAt {n : ℕ} (skew : Bool) (i j : Fin n) : ℤ :=
  if i = j then 0 else if i < j then 1 else if skew then -1 else 1

private theorem propagate {n : ℕ} (skew : Bool) (D : AddSubgroup ℤ) (q : Fin n → ℤ)
    (h0 : ∀ i, i.val = 0 → q i = 0)
    (hs : ∀ i, ∑ j, signAt skew i j * q j ∈ D) :
    ∀ j, q j ∈ D := by
  cases n with
  | zero => exact fun j => Fin.elim0 j
  | succ n =>
    refine Fin.induction ?_ ?_
    · rw [h0 0 rfl]
      exact D.zero_mem
    intro i ih
    let c : ℤ := if skew then -1 else 1
    -- Consecutive rows agree away from their two diagonal positions.
    have diff (j : Fin (n + 1)) :
        signAt skew i.castSucc j * q j - signAt skew i.succ j * q j =
          (if i.succ = j then q j else 0) - (if i.castSucc = j then c * q j else 0) := by
      have h : i.castSucc < i.succ := Fin.castSucc_lt_succ
      by_cases e : i.castSucc = j
      · subst j
        simp [signAt, c, h.ne', h.not_gt]
      by_cases f : i.succ = j
      · subst j
        simp [signAt, e, h]
      simp [signAt, e, f, Fin.castSucc_lt_iff_succ_le, le_iff_lt_or_eq]
    have step := D.sub_mem (hs i.castSucc) (hs i.succ)
    rw [← sum_sub_distrib] at step
    simp_rw [diff, sum_sub_distrib] at step
    have old : c * q i.castSucc ∈ D := by
      cases skew
      · simpa [c] using ih
      · simpa [c] using D.neg_mem ih
    simpa using D.add_mem step old

/-- A basis chosen among the rows suffices to test whether a vector lies in the kernel. -/
private theorem spanning_rows {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) :
    ∃ S : Finset I, S.card ≤ A.rank ∧ ∀ v : J → K,
      (∀ i ∈ S, ∑ j, A i j * v j = 0) → ∀ i, ∑ j, A i j * v j = 0 := by
  obtain ⟨ι, f, hf, hspan, hind⟩ := exists_linearIndependent' K A.row
  let _ : Fintype ι := Fintype.ofInjective f hf
  refine ⟨univ.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hf, card_univ, ← finrank_span_eq_card hind,
      hspan, A.finrank_span_range_row]
  intro v hv i
  have hker : Submodule.span K (Set.range A.row) ≤
      LinearMap.ker ((dotProductBilin K K).flip v) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hv _ (mem_image_of_mem f (mem_univ j))
  exact hker (Submodule.subset_span (Set.mem_range_self i))

/-- The coefficients of an integer dependence can be chosen to generate all
of the additive group, so some coefficient avoids any prescribed proper subgroup. -/
private theorem integral_relation {I J : Type} [Fintype I] [Fintype J]
    (c : I → J → ℤ) (D : AddSubgroup ℤ) (hd : (1 : ℤ) ∉ D)
    (h : Fintype.card J < Fintype.card I) :
    ∃ q : I → ℤ, (∃ i, q i ∉ D) ∧ ∀ j, ∑ i, c i j * q i = 0 := by
  have dep : ¬LinearIndependent ℤ c := by
    intro hi
    exact h.not_ge (by simpa [Module.finrank_pi] using hi.fintype_card_le_finrank)
  obtain ⟨v, hv, i, hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨q, hvq, hq⟩ := Finset.extract_gcd v ⟨i, mem_univ i⟩
  refine ⟨q, ?_, ?_⟩
  · by_contra! hmem
    obtain ⟨z, hz⟩ := univ.gcd_eq_sum_mul q
    apply hd
    rw [← hq, hz]
    exact D.sum_mem fun i _ => by
      simpa [zsmul_eq_mul, mul_comm] using D.zsmul_mem (hmem i) (z i)
  · have hg : univ.gcd v ≠ 0 := by
      intro hzero
      exact hi ((Finset.gcd_eq_zero_iff.mp hzero) i (mem_univ _))
    intro j
    apply (mul_eq_zero.mp ?_).resolve_left hg
    rw [Finset.mul_sum]
    calc
      _ = ∑ i, v i * c i j := Finset.sum_congr rfl fun i _ => by
        rw [hvq i (mem_univ i), mul_assoc, mul_comm (c i j)]
      _ = 0 := by
        simpa [sum_apply, Pi.smul_apply, zsmul_eq_mul] using congrFun hv j

/-- The obstruction holds uniformly over both choices of sign and over all fields. -/
theorem linear_bound (L : Finset K) (hn : ¬Primitive L) {n : ℕ} {skew : Bool}
    (A : Matrix (Fin n) (Fin n) K) (h : Allowed L skew A) :
    n ≤ L.card * A.rank + 1 := by
  by_contra! bad
  have n2 : 1 < n := by omega
  let o : Fin n := ⟨0, by omega⟩
  let e : Fin n := ⟨1, n2⟩
  have base : A o e ∈ L := h.2.1 o e (by show (0 : ℕ) < 1; decide)
  obtain ⟨D, hd, hsum⟩ := totals L hn
  -- The chosen symbol on the diagonal will have coefficient zero.
  have rep : ∀ i j : Fin n, ∃ l : ↥L, A i j = signAt skew i j • l.val := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨⟨_, h.2.1 i j hij⟩, by simp [signAt, hij, hij.ne]⟩
    · exact ⟨⟨_, base⟩, by simp [signAt, h.1 i]⟩
    · refine ⟨⟨_, h.2.1 j i hji⟩, ?_⟩
      rw [h.2.2 j i]
      cases skew <;> simp [signAt, hji.ne', hji.not_gt]
  choose letter hl using rep
  obtain ⟨S, hs, hspan⟩ := spanning_rows A
  -- One equation per chosen row and symbol. One more fixes the first coefficient.
  let c (j : Fin n) : Option (↥S × ↥L) → ℤ
    | none => if j = o then 1 else 0
    | some (i, l) => if letter i.val j = l then signAt skew i.val j else 0
  have hc : Fintype.card (Option (↥S × ↥L)) < Fintype.card (Fin n) := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_fin, Nat.mul_comm S.card]
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) 1) bad
  obtain ⟨q, ⟨j, hj⟩, hq⟩ := integral_relation c D hd hc
  have first : q o = 0 := by simpa [c] using hq none
  apply hj
  apply propagate skew D q _ _ j
  · intro i hi
    exact (show i = o from Fin.ext hi) ▸ first
  · intro i
    apply hsum (Fin n) (fun j => signAt skew i j * q j) (letter i)
    have lift (a : Fin n) :
        ∑ b, (signAt skew a b * q b) • (letter a b).val =
        ∑ b, A a b * (q b : K) := by
      apply sum_congr rfl
      intro b _
      rw [hl a b, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
      ring
    rw [lift]
    refine hspan (fun b => (q b : K)) ?_ i
    intro a ha
    rw [← lift]
    have hz : ∑ l : ↥L, (∑ b, c b (some (⟨a, ha⟩, l)) * q b) • l.val = 0 := by
      simp [hq]
    simp only [Finset.sum_smul] at hz
    rw [sum_comm] at hz
    convert hz using 1
    apply sum_congr rfl
    intro b _
    simp [c, ite_mul, ite_smul]

#print axioms linear_bound

/-- Along any sequence of orders with a common square-root rank bound,
the orders stay bounded unless the alphabet admits a primitive relation. -/
theorem primitive_of_growth (L : Finset K) (skew : Bool)
    (hg : ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ A : Matrix (Fin n) (Fin n) K,
      Allowed L skew A ∧ A.rank ^ 2 ≤ C * n) :
    Primitive L := by
  by_contra hn
  obtain ⟨C, hC⟩ := hg
  obtain ⟨n, hn2, A, h, hr⟩ := hC (4 * L.card ^ 2 * C + 3)
  have hlin := linear_bound L hn A h
  have upper : n ≤ 2 * L.card * A.rank := by
    rw [mul_assoc]
    omega
  have pos : 0 < n := by omega
  have lower : 4 * L.card ^ 2 * C < n := by omega
  have bound : n*n ≤ 4 * L.card ^ 2 * C * n := calc
    _ ≤ (2 * L.card * A.rank)^2 := by rw [sq]; exact Nat.mul_le_mul upper upper
    _ = 4 * L.card ^ 2 * A.rank ^ 2 := by ring
    _ ≤ 4 * L.card ^ 2 * (C * n) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right lower pos)) bound

#print axioms primitive_of_growth

/-- Exact criterion for square-root rank at every order, for each prescribed
sign of the transpose rule. -/
theorem all_orders_iff (L : Finset K) (skew : Bool) :
    Primitive L ↔ ∃ C : ℕ, ∀ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) K,
      Allowed L skew A ∧ A.rank ^ 2 ≤ C * n := by
  constructor
  · intro h
    obtain ⟨C, hc⟩ := SymmetricQuadratic.rank_bound L h
    exact ⟨C, fun n => hc n skew⟩
  · rintro ⟨C, hc⟩
    exact primitive_of_growth L skew ⟨C, fun N => ⟨N, le_rfl, hc N⟩⟩

#print axioms all_orders_iff

end FiniteMath.Verification.SymmetricCriterion
