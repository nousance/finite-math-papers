module

public import Review.SymmLawsMainProof.Base
public import Review.SymmLawsLossProof.Final
public import Review.SymmWeightProof.Theorem

@[expose] public section

/-! # The upper bound for graphs with a prescribed edge count -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open FiniteMath.SymmCount (Board family rational Good omega Catalogues CharBound)
open FiniteMath.SymmWeight (IsSym bwt bitAt bitAt_mk)
open scoped Classical

/-- The weights: `x/λ` for an edge, `(f-x)/λ` for a nonedge. -/
def edgeW {n : ℕ} (w₁ w₀ : ℝ) (z : Sym2 (Fin n)) (b : Bool) : ℝ :=
  if z.IsDiag then 1 else if b = true then w₁ else w₀

theorem edgeW_sym {n : ℕ} {w₁ w₀ : ℝ} (h1 : 0 ≤ w₁) (h1' : w₁ ≤ 1) (h0 : 0 ≤ w₀) (h0' : w₀ ≤ 1) :
    IsSym (w₁+w₀) (edgeW (n := n) w₁ w₀) := by
  refine ⟨fun z b => ?_, fun z b => ?_, fun z hz => ?_⟩
  · unfold edgeW; split; norm_num; split <;> assumption
  · unfold edgeW; split; norm_num; split <;> assumption
  · simp [edgeW, hz]

def board {n : ℕ} (G : SimpleGraph (Fin n)) : Board n := fun i j => decide (G.Adj i j)

theorem edges_pairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard = ((univ : Finset (Fin n × Fin n)).filter fun q => q.1 < q.2 ∧ G.Adj q.1 q.2).card := by
  have h1 := twice_edges G
  rw [sym_sum (fun i j => if G.Adj i j then 1 else 0) (fun i j => by simp only [G.adj_comm]) (by simp)] at h1
  have h2 : ∑ p : Pairs n, (if G.Adj p.1.1 p.1.2 then 1 else 0) =
      ((univ : Finset (Fin n × Fin n)).filter fun q => q.1 < q.2 ∧ G.Adj q.1 q.2).card := by
    rw [card_filter, sum_congr rfl fun p _ => ite_and _ _ _ _,
      ← sum_filter (s := univ) (p := fun p : Fin n × Fin n => p.1 < p.2)]
    exact (Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2) (univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp) fun p : Fin n × Fin n => if G.Adj p.1 p.2 then 1 else 0).symm
  omega

theorem bwt_board {n : ℕ} (G : SimpleGraph (Fin n)) (w₁ w₀ : ℝ) :
    bwt (edgeW w₁ w₀) (board G) = w₁^G.edgeSet.ncard * w₀^(n.choose 2 - G.edgeSet.ncard) := by
  unfold bwt
  rw [SymmRate.pairs_prod _ fun z hz => by simp [edgeW, hz]]
  have e : ∀ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
      edgeW w₁ w₀ s(q.1, q.2) (bitAt (board G) s(q.1, q.2)) = if G.Adj q.1 q.2 then w₁ else w₀ := by
    intro q hq
    have hd : ¬ (s(q.1, q.2) : Sym2 (Fin n)).IsDiag := by
      rw [Sym2.mk_isDiag_iff]; exact (mem_filter.1 hq).2.ne
    rw [bitAt_mk (fun i j => by simp only [board, G.adj_comm])]
    simp [edgeW, hd, board]
  rw [prod_congr rfl e, prod_ite, prod_const, prod_const]
  have c1 : (((univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2)).filter fun q => G.Adj q.1 q.2).card = G.edgeSet.ncard := by
    rw [edges_pairs, filter_filter]
  have c2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2)) (p := fun q => G.Adj q.1 q.2)
  rw [SymmRate.pairs_card, c1] at c2
  rw [c1]
  congr 2
  omega

theorem adjacency_rank {n : ℕ} (G : SimpleGraph (Fin n)) : (rational (board G)).rank ≤ (adjacency G).rank := by
  refine (SymmRate.rank_real (board G) (fun i j => by simp only [board, G.adj_comm])).trans (le_of_eq ?_)
  congr 1
  ext i j
  simp [adjacency, board]

theorem mass_le {n m t : ℕ} (w₁ w₀ : ℝ) (h1 : 0 ≤ w₁) (h1' : w₁ ≤ 1) (h0 : 0 ≤ w₀) (h0' : w₀ ≤ 1) :
    (count n m t false : ℝ) * (w₁^m * w₀^(n.choose 2 - m)) ≤ ∑ X ∈ family n t true false, bwt (edgeW w₁ w₀) X := by
  set S : Set (SimpleGraph (Fin n)) := {G | G.edgeSet.ncard = m ∧
    if false then (adjacency G).rank = t else (adjacency G).rank ≤ t} with hS
  have bi : Function.Injective (board (n := n)) := by
    intro G G' h
    ext i j
    have := congrFun (congrFun h i) j
    simpa [board] using this
  have hc : count n m t false = ((Set.toFinite S).toFinset.image board).card := by
    rw [card_image_of_injective _ bi, ← Set.ncard_eq_toFinset_card]
    rfl
  rw [hc, ← nsmul_eq_mul, ← sum_const]
  have hsub : (Set.toFinite S).toFinset.image board ⊆ family n t true false := by
    intro X hX
    obtain ⟨G, hG, rfl⟩ := mem_image.1 hX
    obtain ⟨-, h2⟩ := (Set.Finite.mem_toFinset _).1 hG
    simp only [Bool.false_eq_true, ite_false] at h2
    unfold family
    rw [mem_filter]
    refine ⟨mem_univ _, ⟨fun i j => by simp only [board, G.adj_comm], fun _ i => by simp [board]⟩, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    exact (adjacency_rank G).trans h2
  refine le_trans (sum_le_sum fun X hX => ?_)
    (sum_le_sum_of_subset_of_nonneg hsub fun X _ _ => (edgeW_sym h1 h1' h0 h0').bwt_nonneg X)
  obtain ⟨G, hG, rfl⟩ := mem_image.1 hX
  rw [bwt_board, ((Set.Finite.mem_toFinset _).1 hG).1]

theorem lead_free {n t : ℕ} (htn : t ≤ n) : lead n t ≤ free n t + n/2 := by
  have hr : (t:ℝ) ≤ n := by exact_mod_cast htn
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have h : lead n t ≤ (n:ℝ)^2/2 := max_le (by gcongr) (by nlinarith)
  unfold free
  rw [choose_real]
  rcases min_cases ((n:ℝ)*(n-1)/2) (lead n t) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
  · nlinarith
  · linarith

theorem upper {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (hN : Catalogues) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n m t : ℕ) (η : ℝ), 0 < η → η < 1/2 → 2 ≤ t → t ≤ n → 0 < free n t →
      η * (n.choose 2 : ℕ) ≤ m → (m:ℝ) ≤ (1-η) * (n.choose 2 : ℕ) → 0 < count n m t false →
      lg (count n m t false) ≤ bits n m t + K*((n:ℝ)*t*omega t) + n := by
  obtain ⟨K, K0, hK⟩ := upper_mass_base hc hN 1 zero_le_one
  refine ⟨K, K0, ?_⟩
  intro n m t η η0 η1 ht htn f0 hm1 hm2 N0
  obtain ⟨x, hE, a1, a2, a3, a4, a5, a6, a7⟩ := alloc η0 η1 f0 hm1 hm2
  have mM : m ≤ n.choose 2 := by
    have : (m:ℝ) ≤ (n.choose 2 : ℕ) := hm2.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose 2)])
    exact_mod_cast this
  rw [hE]
  have hlead := lead_free htn
  set f := free n t with hf
  set M : ℝ := ((n.choose 2 : ℕ):ℝ) with hM
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) a1
  have y0 : 0 < f - x := by nlinarith
  set l := max x (f-x) with hl
  have l0 : 0 < l := lt_max_of_lt_left x0
  have w1p : 0 < x/l := by positivity
  have w0p : 0 < (f-x)/l := by positivity
  have w1l : x/l ≤ 1 := (div_le_one l0).2 (le_max_left _ _)
  have w0l : (f-x)/l ≤ 1 := (div_le_one l0).2 (le_max_right _ _)
  set κ := lg (f/l) with hκ
  have e2 : (2:ℝ)^κ = x/l + (f-x)/l := by
    rw [hκ, lg, Real.rpow_logb two_pos (by norm_num) (by positivity)]; field_simp; ring
  have κ0 : 0 < κ := Real.logb_pos one_lt_two ((one_lt_div l0).2 (max_lt (by linarith) (by linarith)))
  have κ1 : κ ≤ 1 := by
    have : f/l ≤ 2 := by
      rw [div_le_iff₀ l0]; linarith [le_max_left x (f-x), le_max_right x (f-x)]
    exact (lg_mono (by positivity) this).trans (le_of_eq (Real.logb_self_eq_one one_lt_two))
  have key := (mass_le (n := n) (m := m) (t := t) _ _ w1p.le w1l w0p.le w0l).trans
    (hK κ κ0 κ1 n t true _ (by rw [e2]; exact edgeW_sym w1p.le w1l w0p.le w0l) ht htn)
  have Nr : (0:ℝ) < count n m t false := by exact_mod_cast N0
  have h1 := lg_mono (by positivity) key
  unfold lg at h1
  rw [Real.logb_mul Nr.ne' (by positivity), Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_pow, Real.logb_rpow two_pos (by norm_num), Nat.cast_sub mM] at h1
  have g : gain x (f-x) = κ*f - x*Real.logb 2 (x/l) - (f-x)*Real.logb 2 ((f-x)/l) := by
    rw [gain_pos x0 y0, hκ]
    unfold lg
    rw [add_sub_cancel, Real.logb_div f0.ne' x0.ne', Real.logb_div f0.ne' y0.ne', Real.logb_div f0.ne' l0.ne',
      Real.logb_div x0.ne' l0.ne', Real.logb_div y0.ne' l0.ne']
    ring
  have m1 : (m:ℝ)*Real.logb 2 (x/l) = x*Real.logb 2 (x/l) := by
    rcases le_total (m:ℝ) (f/2) with h | h
    · rw [a5 h]
    · have : l = x := by
        refine max_eq_left ?_
        rcases le_total (m:ℝ) (M-f/2) with h' | h'
        · rw [a6 h h']; linarith
        · linarith [a7 h']
      rw [this, div_self x0.ne', Real.logb_one, mul_zero, mul_zero]
  have m2 : (M-m)*Real.logb 2 ((f-x)/l) = (f-x)*Real.logb 2 ((f-x)/l) := by
    rcases le_total (M-f/2) (m:ℝ) with h | h
    · rw [a7 h]
    · have : l = f-x := by
        refine max_eq_right ?_
        rcases le_total (f/2) (m:ℝ) with h' | h'
        · rw [a6 h' h]; linarith
        · rw [a5 h']; linarith
      rw [this, div_self y0.ne', Real.logb_one, mul_zero, mul_zero]
  rw [m1, m2] at h1
  have h3 : κ*SymmCount.lead n t ≤ κ*f + n := by
    have h4 : κ*SymmCount.lead n t ≤ κ*(f + n/2) := mul_le_mul_of_nonneg_left hlead κ0.le
    have h5 : κ*((n:ℝ)/2) ≤ 1*((n:ℝ)/2) := by gcongr
    have : (0:ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  rw [g]
  unfold lg
  linarith

end FiniteMath.SymmLaws
