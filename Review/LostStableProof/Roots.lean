module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Sequences
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-!
# Roots of two monic polynomials that are close

The number of roots in an open set does not change along a segment of monic polynomials
without roots on the boundary.
-/

noncomputable section
open Finset Polynomial Filter Topology
open scoped Classical
namespace LostStable

variable {s : ℕ}

/-- The value ∏ (z − xᵢ). -/
def pr (x : Fin s → ℂ) (z : ℂ) : ℂ := ∏ i, (z - x i)

/-- The polynomial ∏ (X − xᵢ). -/
def poly (x : Fin s → ℂ) : ℂ[X] := ∏ i, (X - C (x i))

theorem poly_eval (x : Fin s → ℂ) (z : ℂ) : (poly x).eval z = pr x z := by
  simp [poly, pr, eval_prod]

theorem poly_monic (x : Fin s → ℂ) : (poly x).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem poly_degree (x : Fin s → ℂ) : (poly x).natDegree = s := by
  rw [poly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

/-- Every convex combination of two products is a product. -/
theorem exists_roots (x y : Fin s → ℂ) (t : ℂ) :
    ∃ w : Fin s → ℂ, ∀ z, pr w z = (1-t) * pr x z + t * pr y z := by
  let Q : ℂ[X] := poly x + C t * (poly y - poly x)
  have dlt : (C t * (poly y - poly x)).degree < (poly x).degree := by
    by_cases ht : t = 0
    · simp only [ht, map_zero, zero_mul, degree_zero]
      rw [degree_eq_natDegree (poly_monic x).ne_zero]
      exact WithBot.bot_lt_coe _
    rw [degree_C_mul ht]
    refine degree_sub_lt_right ?_ (poly_monic x).ne_zero ?_
    · rw [degree_eq_natDegree (poly_monic x).ne_zero, degree_eq_natDegree (poly_monic y).ne_zero,
        poly_degree, poly_degree]
    · rw [(poly_monic x).leadingCoeff, (poly_monic y).leadingCoeff]
  have mQ : Q.Monic := (poly_monic x).add_of_left dlt
  have dQ : Q.natDegree = s := by
    rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt dlt), poly_degree]
  have sQ : Q.Splits := IsAlgClosed.splits Q
  have len : Q.roots.toList.length = s := by
    rw [Multiset.length_toList, ← sQ.natDegree_eq_card_roots, dQ]
  refine ⟨fun i => Q.roots.toList.get (i.cast len.symm), fun z => ?_⟩
  have e : Q.eval z = (1-t) * pr x z + t * pr y z := by
    simp only [Q, eval_add, eval_mul, eval_sub, eval_C, poly_eval]
    ring
  rw [← e, sQ.eval_eq_prod_roots_of_monic mQ]
  conv_rhs => rw [← Multiset.coe_toList Q.roots]
  rw [Multiset.map_coe, Multiset.prod_coe]
  generalize Q.roots.toList = l at len ⊢
  calc pr (fun i => l.get (i.cast len.symm)) z = ∏ j : Fin l.length, (z - l.get j) :=
        Equiv.prod_comp (finCongr len.symm) fun j => z - l.get j
    _ = (List.ofFn fun j => z - l.get j).prod := (List.prod_ofFn).symm
    _ = _ := by
      congr 1
      exact List.ext_get (by simp) fun n h1 h2 => by simp

/-- How many of the numbers lie in V. -/
def cnt (V : Set ℂ) (w : Fin s → ℂ) : ℕ := (univ.filter fun i => w i ∈ V).card

/-- The number depends only on the product. -/
theorem cnt_eq (V : Set ℂ) {w w' : Fin s → ℂ} (h : ∀ z, pr w z = pr w' z) : cnt V w = cnt V w' := by
  have e : poly w = poly w' := Polynomial.funext fun z => by rw [poly_eval, poly_eval, h]
  have r (w : Fin s → ℂ) : cnt V w = (poly w).roots.countP (· ∈ V) := by
    have : (poly w).roots = univ.val.map w := roots_multiset_prod_X_sub_C (univ.val.map w) |> fun h => by
      rw [← h, Multiset.map_map]
      rfl
    rw [this, Multiset.countP_map]
    rfl
  rw [r, r, e]

theorem pr_near {x : Fin s → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) (z : ℂ) :
    ‖pr x z - z^s‖ ≤ (‖z‖+1)^s - ‖z‖^s := by
  induction s with
  | zero => simp [pr]
  | succ s ih =>
    have h := ih (x := fun i => x i.castSucc) fun i => hx _
    have e : pr x z - z^(s+1) = (pr (fun i => x i.castSucc) z - z^s) * (z - x (Fin.last s)) -
        z^s * x (Fin.last s) := by
      unfold pr
      rw [Fin.prod_univ_castSucc]
      ring
    have h1 : ‖z - x (Fin.last s)‖ ≤ ‖z‖ + 1 :=
      (norm_sub_le _ _).trans (add_le_add_right (hx _) _)
    rw [e]
    calc _ ≤ ‖pr (fun i => x i.castSucc) z - z^s‖ * ‖z - x (Fin.last s)‖ + ‖z‖^s * ‖x (Fin.last s)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ((‖z‖+1)^s - ‖z‖^s) * (‖z‖+1) + ‖z‖^s * 1 := by
          refine add_le_add (mul_le_mul h h1 (norm_nonneg _) ((norm_nonneg _).trans h)) ?_
          exact mul_le_mul_of_nonneg_left (hx _) (by positivity)
      _ = _ := by ring

/-- Roots of convex combinations are bounded. -/
theorem roots_bounded {x y : Fin s → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) {z : ℂ} (h : (1-(t:ℂ)) * pr x z + t * pr y z = 0) : ‖z‖ ≤ 2*s := by
  by_contra! k
  have e : z^s = -((1-(t:ℂ)) * (pr x z - z^s) + t * (pr y z - z^s)) := by linear_combination h
  have z0 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) k
  have n1 : ‖1-(t:ℂ)‖ = 1 - t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.2])]
  have n2 : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
  have b : ‖z‖^s ≤ (‖z‖+1)^s - ‖z‖^s := by
    conv_lhs => rw [← norm_pow, e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, n1, n2]
    have a1 := mul_le_mul_of_nonneg_left (pr_near hx z) (by linarith [ht.2] : 0 ≤ 1-t)
    have a2 := mul_le_mul_of_nonneg_left (pr_near hy z) ht.1
    linarith
  -- Bernoulli
  have bern := one_add_mul_le_pow (a := -(1/(‖z‖+1))) (by
    have : 1/(‖z‖+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith) s
  have e2 : 1 + -(1/(‖z‖+1)) = ‖z‖/(‖z‖+1) := by field_simp; ring
  rw [e2, div_pow] at bern
  have p : 0 < (‖z‖+1)^s := by positivity
  rw [le_div_iff₀ p] at bern
  have half : (1:ℝ)/2 < 1 + s * -(1/(‖z‖+1)) := by
    have : (s:ℝ) * (1/(‖z‖+1)) < 1/2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  nlinarith

/-- Without roots on the boundary of an open set, the ends of the segment have the same number
of roots in the set. -/
theorem same_count {x y : Fin s → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) {V : Set ℂ}
    (hV : IsOpen V) (bd : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ frontier V,
      (1-(t:ℂ)) * pr x z + t * pr y z ≠ 0) : cnt V x = cnt V y := by
  choose W hW using fun t : Set.Icc (0:ℝ) 1 => exists_roots x y (t.1:ℂ)
  have root (t) (i) : (1-(t.1:ℂ)) * pr x (W t i) + t.1 * pr y (W t i) = 0 := by
    rw [← hW]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  let f : Set.Icc (0:ℝ) 1 → ℕ := fun t => cnt V (W t)
  have cont : Continuous f := by
    refine continuous_iff_seqContinuous.mpr fun u t hu => ?_
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have cpt : IsCompact (Set.pi Set.univ fun _ : Fin s => Metric.closedBall (0:ℂ) (2*s)) :=
      isCompact_univ_pi fun _ => isCompact_closedBall _ _
    obtain ⟨w, _, ms, hms, lim⟩ := cpt.tendsto_subseq (x := fun n => W (u (ns n))) fun n i _ => by
      rw [mem_closedBall_zero_iff]
      exact roots_bounded hx hy (u (ns n)).2 (root _ i)
    refine ⟨ms, ?_⟩
    have ut : Tendsto (fun n => u (ns (ms n))) atTop (𝓝 t) := hu.comp (hns.comp hms.tendsto_atTop)
    have ut' : Tendsto (fun n => (((u (ns (ms n))).1 : ℝ) : ℂ)) atTop (𝓝 (t.1:ℂ)) :=
      (Complex.continuous_ofReal.comp continuous_subtypeVal).continuousAt.tendsto.comp ut
    have same (z) : pr w z = pr (W t) z := by
      have l1 : Tendsto (fun n => pr (W (u (ns (ms n)))) z) atTop (𝓝 (pr w z)) := by
        unfold pr
        exact tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub ((tendsto_pi_nhds.mp lim) i)
      have l2 : Tendsto (fun n => pr (W (u (ns (ms n)))) z) atTop (𝓝 (pr (W t) z)) := by
        simp only [hW]
        exact ((tendsto_const_nhds.sub ut').mul_const _).add (ut'.mul_const _)
      exact tendsto_nhds_unique l1 l2
    have off (i) : w i ∉ frontier V := fun k => by
      refine bd t.1 t.2 (w i) k ?_
      rw [← hW, ← same]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have ev (i) : ∀ᶠ n in atTop, (W (u (ns (ms n))) i ∈ V ↔ w i ∈ V) := by
      have li := (tendsto_pi_nhds.mp lim) i
      by_cases h : w i ∈ V
      · filter_upwards [li.eventually (hV.mem_nhds h)] with n hn
        exact ⟨fun _ => h, fun _ => hn⟩
      · have : w i ∈ (closure V)ᶜ := fun k => off i (by
          rw [hV.frontier_eq]; exact ⟨k, h⟩)
        filter_upwards [li.eventually (isClosed_closure.isOpen_compl.mem_nhds this)] with n hn
        exact ⟨fun k => absurd (subset_closure k) hn, fun k => absurd k h⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.mpr ev] with n hn
    change cnt V (W t) = cnt V _
    rw [← cnt_eq V same]
    unfold cnt
    congr 1
    ext i
    simp [hn i]
  have : f ⟨0, by simp⟩ = f ⟨1, by simp⟩ :=
    cont.isConst_of_preconnectedSpace _ _
  have e0 : f ⟨0, by simp⟩ = cnt V x := cnt_eq V fun z => by rw [hW]; simp
  have e1 : f ⟨1, by simp⟩ = cnt V y := cnt_eq V fun z => by rw [hW]; simp
  rw [← e0, ← e1, this]

end LostStable
