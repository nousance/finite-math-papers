module

public import FiniteMath.ExactWalk.RealWalkField
public import Review.ExpansionConditionalMeanProof.Inputs
public import Review.WalkExtraProof.BlockCount
public import Review.WalkNextProof.Shapes

@[expose] public section

/-!
# Scores of real spaces

The walk on the coordinate vectors modulo V returns to zero exactly on V. Over the
rational numbers this walk has the coordinates of a rational matrix of possibly larger
rank. So a score of at least c forces the largest fair mass also for real spaces.
-/

noncomputable section
namespace FiniteMath.WalkMean

open Finset Module
open scoped Classical
open FiniteMath.Boundary.Verification.Equality

variable {m k : ℕ} {p : ℝ}

def score (p : ℝ) (V : Space m) : ℝ :=
  (2 * pairMass p)^(m - finrank ℝ V) * fair V / mass p V

theorem pairMass_eq (p : ℝ) : pairMass p = WalkNext.alpha p := rfl

theorem fair_nonneg (V : Space m) : 0 ≤ fair V := by unfold fair; positivity

theorem dim_le (V : Space m) : finrank ℝ V ≤ m := by
  simpa using V.finrank_le

theorem mass_pos (hp : 0 < p) (hle : p ≤ 1/32) (V : Space m) : 0 < mass p V := by
  have hq : 0 < 1 - 2*p := by linarith
  have hw : ∀ a : Fin 3, 0 < ![1-2*p,p,p] a := by
    intro a; fin_cases a
    · exact hq
    · exact hp
    · exact hp
  refine sum_pos' (fun y _ => ?_) ⟨fun _ => 0, mem_univ _, ?_⟩
  · split
    · exact prod_nonneg fun i _ => (hw _).le
    · exact le_rfl
  · have h : (fun _ : Fin m => ![(0:ℝ),1,-1] 0) ∈ V := by
      have : (fun _ : Fin m => ![(0:ℝ),1,-1] 0) = 0 := by funext i; simp
      rw [this]; exact V.zero_mem
    rw [ite_eq_left h]
    exact prod_pos fun i _ => hw _

theorem score_nonneg (hp : 0 < p) (hle : p ≤ 1/32) (V : Space m) : 0 ≤ score p V := by
  have := WalkNext.alpha_pos p
  exact div_nonneg (mul_nonneg (by rw [pairMass_eq]; positivity) (fair_nonneg V))
    (mass_pos hp hle V).le

theorem score_le_one (hp : 0 < p) (hle : p ≤ 1/32) (V : Space m) : score p V ≤ 1 := by
  rw [score, div_le_one (mass_pos hp hle V)]
  exact (sign_sections m (m - finrank ℝ V) V (by have := dim_le V; omega)).2.2 p hp.le hle

/-! ### The walk modulo V -/

def residues (V : Space m) (i : Fin m) : (Fin m → ℝ) ⧸ V := V.mkQ (Pi.single i 1)

theorem residues_sum (V : Space m) (x : Fin m → ℤ) :
    ∑ i, x i • residues V i = 0 ↔ (fun i => (x i : ℝ)) ∈ V := by
  have h : ∑ i, x i • residues V i = V.mkQ (fun i => (x i : ℝ)) := by
    have h1 : (fun i => (x i : ℝ)) = ∑ i, x i • (Pi.single i 1 : Fin m → ℝ) := by
      funext j
      rw [Finset.sum_apply, sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    rw [h1, map_sum]
    exact sum_congr rfl fun i _ => (map_zsmul V.mkQ (x i) _).symm
  rw [h, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem residues_dim (V : Space m) :
    finrank ℝ (Submodule.span ℝ (Set.range (residues V))) = m - finrank ℝ V := by
  have h1 : Set.range (residues V) = V.mkQ '' Set.range fun i : Fin m => (Pi.single i 1 : Fin m → ℝ) := by
    rw [← Set.range_comp]; rfl
  have h2 : Submodule.span ℝ (Set.range fun i : Fin m => (Pi.single i 1 : Fin m → ℝ)) = ⊤ := by
    have := (Pi.basisFun ℝ (Fin m)).span_eq
    rwa [show (⇑(Pi.basisFun ℝ (Fin m)) : Fin m → Fin m → ℝ) = fun i => Pi.single i 1 from
      funext fun i => by simp] at this
  rw [h1, ← Submodule.map_span, h2, Submodule.map_top, LinearMap.range_eq_top.mpr V.mkQ_surjective,
    finrank_top]
  have := V.finrank_quotient_add_finrank
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  omega

def bitOf : Bool ≃ LazyWalk.Bit where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv := by decide
  right_inv := by decide

def stepOf : Fin 3 ≃ LazyWalk.Step where
  toFun := ![none, some 1, some 0]
  invFun
    | none => 0
    | some a => if a = 1 then 1 else 2
  left_inv := by decide
  right_inv := by decide

theorem fair_walk (V : Space m) : LazyWalk.Exact.vectorSignMass (residues V) 0 = fair V := by
  rw [LazyWalk.Exact.vectorSignMass, fair, Fintype.card_fin, card_filter]
  push_cast
  congr 1
  symm
  refine Finset.sum_equiv (Equiv.piCongrRight fun _ => bitOf) (by intro x; simp) fun y _ => ?_
  have h : (fun i => ((LazyWalk.sign (bitOf (y i)) : ℤ) : ℝ)) = signs y := by
    funext i
    have h1 : LazyWalk.sign 1 = 1 := by decide
    have h0 : LazyWalk.sign 0 = -1 := by decide
    cases hy : y i <;> simp [bitOf, signs, hy, h0, h1]
  have h2 := residues_sum V fun i => LazyWalk.sign (bitOf (y i))
  rw [h] at h2
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, h2]

theorem mass_walk (p : ℝ) (V : Space m) :
    LazyWalk.Exact.vectorLazyMass p (residues V) = mass p V := by
  rw [LazyWalk.Exact.vectorLazyMass, mass]
  symm
  refine Finset.sum_equiv (Equiv.piCongrRight fun _ => stepOf) (by intro x; simp) fun y _ => ?_
  have hj : ∀ a : Fin 3, ((LazyWalk.jump (stepOf a) : ℤ) : ℝ) = ![(0:ℝ),1,-1] a := by
    have h1 : LazyWalk.sign 1 = 1 := by decide
    have h0 : LazyWalk.sign 0 = -1 := by decide
    intro a; fin_cases a <;> simp [stepOf, LazyWalk.jump, h0, h1]
  have hw : ∀ a : Fin 3, LazyWalk.weight p (stepOf a) = ![1-2*p,p,p] a := by
    intro a; fin_cases a <;> rfl
  have h2 := residues_sum V fun i => LazyWalk.jump (stepOf (y i))
  simp only [hj] at h2
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, h2, hw, mul_ite, mul_one, mul_zero]

/-- A score of at least c is attained only at the largest fair mass. -/
theorem maximal_of_score (hp : 0 < p) (hle : p ≤ 1/32) (V : Space m)
    (h : WalkNext.pinScore p ≤ score p V) : V ∈ maximizers m (m - finrank ℝ V) := by
  have hZ := mass_pos hp hle V
  have hc := (WalkNext.pinScore_bounds hp hle).1
  have hα := WalkNext.alpha_pos p
  let d := m - finrank ℝ V
  have h : WalkNext.pinScore p * mass p V ≤ (2 * WalkNext.alpha p)^d * fair V := by
    rwa [score, le_div_iff₀ hZ] at h
  refine ((sign_sections m d V (by have := dim_le V; omega)).2.1).mpr ?_
  have hm : 0 < fair V := by
    refine (fair_nonneg V).lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero] at h
    exact absurd h (not_le.mpr (mul_pos hc hZ))
  obtain ⟨r, A, z, hr, hs, hl, hz, _⟩ := LazyWalk.Exact.exists_walk_coordinates (residues V) 0
  rw [fair_walk] at hs
  have hl : LazyWalk.lazyMass p A = mass p V := (hl p).trans (mass_walk p V)
  have hd : d ≤ A.rank := by
    have hdd : d = _ := (residues_dim V).symm
    rw [hr, hdd]
    exact LazyWalk.Exact.span_finrank_le_rat ℝ (residues V)
  have hbase : 1 < 2 * WalkNext.alpha p := by unfold WalkNext.alpha; nlinarith
  have hcmp := LazyWalk.Exact.comparison hp.le hle A z
  rw [hs, hl] at hcmp
  have hcmp : (2 * WalkNext.alpha p)^A.rank * fair V ≤ mass p V := hcmp
  have hgap := WalkNext.alpha_gap hp hle
  have hgap : 1 < 5/4 * WalkNext.alpha p * WalkNext.pinScore p := hgap
  have heq : d = A.rank := by
    by_contra hne
    have h1 := pow_le_pow_right₀ hbase.le (show d + 1 ≤ A.rank by omega)
    rw [pow_succ] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hm.le
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * WalkNext.alpha p)
    have h4 : 0 < (WalkNext.alpha p * WalkNext.pinScore p) * mass p V := by positivity
    nlinarith
  have hfull := WalkNext.full_of_score hp hle z _ A rfl (hs ▸ hm) (by
    rw [hs, hl, ← heq]; exact h)
  rw [hs, ← heq] at hfull
  rw [one_div, inv_pow]
  exact eq_inv_of_mul_eq_one_right hfull

/-! ### The two leading families -/

theorem score_maximizer (V : Space m) (h : V ∈ maximizers m k) :
    score p V = pairMass p ^ k / mass p V := by
  have hd := (mem_filter.mp h).2
  rw [score, hd.2, show m - finrank ℝ V = k by omega, ← mul_pow]
  congr 2
  ring

theorem score_pairs (hp : 0 < p) (hle : p ≤ 1/32) (V : Space m) (h : V ∈ maximizers m k)
    (ha : (active V).card = 2*k) : score p V = 1 := by
  have h2 := ((intrinsic_equality m k V h p hp hle).2.1).mpr ha
  rw [score_maximizer V h, h2]
  exact div_self (pow_pos (WalkNext.alpha_pos p) k).ne'

theorem maximal_walk (V : Space m) (h : V ∈ maximizers m k) : WalkExtra.Maximal k V := by
  obtain ⟨hd, hf⟩ := (mem_filter.mp h).2
  refine ⟨hd, ?_⟩
  rw [fair, div_eq_iff (by positivity)] at hf
  have h2 : (1/2:ℝ)^k * 2^m = 2^(m-k) := by
    have : m = (m - k) + k := by omega
    conv_lhs => rw [this, pow_add]
    rw [mul_left_comm, ← mul_pow]; norm_num
  rw [h2] at hf
  exact_mod_cast hf

theorem score_triple (hp : 0 < p) (hle : p ≤ 1/32) (V : Space m) (h : V ∈ maximizers m k)
    (hk : 2 ≤ k) (ha : (active V).card = 2*k - 1) : score p V = WalkNext.tripleScore p := by
  have hM := maximal_walk V h
  have hkm : k ≤ m := by have := hM.1; omega
  obtain ⟨f, e, hf, rfl⟩ := WalkExtra.maximal_glue hM
  have hcase := ((WalkExtra.active_cases (f := f) (e := e) (k := k) hf
    (by rw [Fintype.card_fin]; omega)).2.2).mp (by
      change (active _).card + 1 = 2*k
      omega)
  obtain ⟨h3, h2, hall⟩ := hcase
  have hmass : mass p (WalkExtra.glue f e) =
      ∏ b, ((1-2*p)^WalkExtra.fiber f b + 2*p^WalkExtra.fiber f b) :=
    WalkExtra.mass_glue (f := f) (e := e) p hf
  have hprod : ∏ b, ((1-2*p)^WalkExtra.fiber f b + 2*p^WalkExtra.fiber f b) =
      WalkNext.alpha p ^ (univ.filter fun b => WalkExtra.fiber f b = 2).card *
        WalkNext.same p 3 ^ (univ.filter fun b => WalkExtra.fiber f b = 3).card := by
    rw [← prod_const, ← prod_const, prod_filter, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    change WalkNext.same p _ = _
    have h1 := hall b
    have h0 := WalkExtra.fiber_pos hf b
    rcases show WalkExtra.fiber f b = 1 ∨ WalkExtra.fiber f b = 2 ∨ WalkExtra.fiber f b = 3 by omega
      with hb | hb | hb
    · rw [hb, WalkNext.same_one]; norm_num
    · rw [hb, WalkNext.same_two]; norm_num
    · rw [hb]; norm_num
  have hs := WalkNext.same_pos hp.le hle 3
  have hα := WalkNext.alpha_pos p
  have h2' : (univ.filter fun b => WalkExtra.fiber f b = 2).card = k - 2 := by omega
  have hpow : WalkNext.alpha p ^ k = WalkNext.alpha p ^ 2 * WalkNext.alpha p ^ (k-2) := by
    rw [← pow_add]; congr 1; omega
  rw [score_maximizer _ h, hmass, hprod, h3, pow_one, pairMass_eq, h2', hpow,
    WalkNext.tripleScore]
  change _ = _ / WalkNext.same p 3
  field_simp

end FiniteMath.WalkMean
