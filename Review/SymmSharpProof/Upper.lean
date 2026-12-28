module

public import Review.SymmSharpProof.Lists

@[expose] public section

/-! # The weighted upper bound from the two endpoint catalogues -/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {s n R p : ℕ} {β B C P κ : ℝ} {u : Fin s → Bool → ℝ}

def levelConstant (β B κ C : ℝ) := 2*C + costC β B κ + 3*κ + 5

theorem levelConstant_nonneg (β0 : 0 < β) (B0 : 0 ≤ B) (κ0 : 0 ≤ κ) (C0 : 0 ≤ C) :
    0 ≤ levelConstant β B κ C := by
  have := costC_nonneg β0 B0 κ0
  unfold levelConstant; positivity

theorem interpolate {s j R : ℝ} (j0 : 0 ≤ j) (j1 : 2*j ≤ s) :
    s^2/2 - j*s/4 - s*margin s j/100 + R*j ≤ lead (R+s) s := by
  have m : 0 ≤ margin s j := le_min j0 (by linarith)
  have ms := mul_nonneg (show 0 ≤ s by linarith) m
  rcases le_total R (s/4) with h | h
  · exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left h j0]) (le_max_left _ _)
  · exact le_trans (by nlinarith only [ms, mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ s/2-j)])
      (le_max_right _ _)

/-- Use base 2 throughout. `κ` converts a unit of the leading term
into bits. -/
def expense (β B κ C P : ℝ) :=
  levelConstant β B κ C + listConstant β B P κ + κ + 1

theorem expense_nonneg (β0 : 0 < β) (B0 : 0 ≤ B) (κ0 : 0 ≤ κ) (C0 : 0 ≤ C) (P0 : 0 ≤ P) :
    0 ≤ expense β B κ C P := by
  have := levelConstant_nonneg β0 B0 κ0 C0
  have := listConstant_nonneg β0 B0 P0 κ0
  unfold expense; positivity

theorem combine (h : Regime β B s) (κ0 : 0 < κ) (C0 : 0 ≤ C) {P : ℝ}
    (R j : ℕ) (hj : 2*j ≤ s) :
    levelCost β B κ C s j + s +
      (R*(κ*((j:ℝ)+1)) + ((R:ℝ)/s+1)*(listConstant β B P κ*((s:ℝ)^2/scaleT s))) ≤
    κ*lead (R+s) s + expense β B κ C P * (((R:ℝ)+s)*s/scaleT s) := by
  let n : ℝ := R+s
  have s0 : (0:ℝ) < s := by linarith [h.sR]
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have T0 : 0 < scaleT s := by linarith
  have main := mul_le_mul_of_nonneg_left
    (interpolate (R := R) (by positivity : 0 ≤ (j:ℝ)) (by exact_mod_cast hj : 2*(j:ℝ) ≤ s)) κ0.le
  have n0 : 0 ≤ n := by unfold n; positivity
  have ns : (s:ℝ) ≤ n := by unfold n; simp
  have small : n ≤ n*s/scaleT s := by
    rw [mul_div_assoc]; exact le_mul_of_one_le_right n0 h.one_le_quot
  have rank : (s:ℝ)^2 / scaleT s ≤ n*s/scaleT s := by rw [sq]; gcongr
  have name := mul_le_mul_of_nonneg_left rank (levelConstant_nonneg h.β0 h.B0 κ0.le C0)
  have eq : ((R:ℝ)/s+1)*(listConstant β B P κ*((s:ℝ)^2/scaleT s)) =
      listConstant β B P κ * (n*s/scaleT s) := by unfold n; field_simp
  have list := mul_le_mul_of_nonneg_left (show (R:ℝ) ≤ n*s/scaleT s by
    exact le_trans (by unfold n; simp) small) κ0.le
  rw [eq]
  unfold levelCost expense levelConstant n at *
  linarith

theorem pair_mass (h : Regime β B s) (κ0 : 0 < κ) (hu : IsGrid ((2:ℝ)^κ) u)
    (peel : Peels p P s) (P0 : 0 ≤ P) (T : scaleT s ≤ little s)
    (C0 : 0 ≤ C) (low : EndCatalogue p κ C u false) (high : EndCatalogue p κ C u true)
    {σ : Sym2 (Fin s) → Bool → ℝ} (hσ : IsSym ((2:ℝ)^κ) σ) (R : ℕ) :
    ∑ U ∈ pivots s, bwt σ U * compMass U R (fun _ => u) ≤
      (2:ℝ)^(s + (κ*lead (R+s) s + expense β B κ C P * (((R:ℝ)+s)*s/scaleT s))) := by
  let L := fun j => (pivots s).filter (fun U => level p κ u U = j)
  let W := κ*lead (R+s) s + expense β B κ C P * (((R:ℝ)+s)*s/scaleT s)
  have each : ∀ j, ∑ U ∈ L j, bwt σ U * compMass U R (fun _ => u) ≤ (2:ℝ)^W := by
    intro j
    rcases (L j).eq_empty_or_nonempty with e | ⟨V,hV⟩
    · rw [e,sum_empty]; positivity
    have hj := level_half (p := p) (κ := κ) (u := u) V
    rw [(mem_filter.1 hV).2] at hj
    let F := R*(κ*((j:ℝ)+1)) + ((R:ℝ)/s+1)*(listConstant β B P κ*((s:ℝ)^2/scaleT s))
    have b : ∀ U ∈ L j, compMass U R (fun _ => u) ≤ (2:ℝ)^F := by
      intro U hx
      obtain ⟨hU,eq⟩ := mem_filter.1 hx
      have bd := list_mass h κ0 hu hU peel P0 T R
      rwa [eq] at bd
    calc _ ≤ ∑ U ∈ L j, bwt σ U * (2:ℝ)^F :=
          sum_le_sum fun U hx => mul_le_mul_of_nonneg_left (b U hx) (hσ.bwt_nonneg U)
      _ ≤ (2:ℝ)^(levelCost β B κ C s j + s) * (2:ℝ)^F := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (level_mass h κ0.le hσ C0 low high j) (by positivity)
      _ ≤ _ := by
          rw [← Real.rpow_add two_pos]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (combine (P := P) h κ0 C0 R j hj)
  have cov : ∀ U ∈ pivots s, ∃ j ∈ range (s+1), U ∈ L j := fun U hU =>
    ⟨level p κ u U, mem_range.2 (Nat.lt_succ_of_le (Nat.findGreatest_le _)), mem_filter.2 ⟨hU,rfl⟩⟩
  refine (sum_cover _ _ _ _ (fun U => mul_nonneg (hσ.bwt_nonneg U)
    (sum_nonneg fun z _ => Finset.prod_nonneg fun _ _ => hu.wgt_nonneg _)) cov).trans
    ((sum_le_sum (fun j _ => each j)).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Real.rpow_add two_pos (s:ℝ) W]
  refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ (2:ℝ)^W by positivity)
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.lt_two_pow_self (n := s)

/-- A homogeneous off-diagonal law. The diagonal can still vary. -/
def ConstantOff (f : Bool → ℝ) (σ : Sym2 (Fin n) → Bool → ℝ) :=
  ∀ z, ¬ z.IsDiag → σ z = f

theorem exact_at (h : Regime β B s) (κ0 : 0 < κ) {f : Bool → ℝ}
    (hu : IsGrid ((2:ℝ)^κ) (fun _ : Fin s => f))
    (peel : Peels p P s) (P0 : 0 ≤ P) (T : scaleT s ≤ little s)
    (C0 : 0 ≤ C) (low : EndCatalogue p κ C (fun _ : Fin s => f) false)
    (high : EndCatalogue p κ C (fun _ : Fin s => f) true)
    {σ : Sym2 (Fin n) → Bool → ℝ} (hσ : IsSym ((2:ℝ)^κ) σ)
    (hf : ConstantOff f σ) (sn : s ≤ n) (hol : Bool) :
    ∑ X ∈ family n s hol true, bwt σ X ≤
      (2:ℝ)^(κ*lead n s + (expense β B κ C P + 2)*((n:ℝ)*s/scaleT s)) := by
  let R := n-s
  let W := (s:ℝ) + (κ*lead (R+s) s + expense β B κ C P * (((R:ℝ)+s)*s/scaleT s))
  have key := pivot_mass sn hol hσ ((2:ℝ)^W) (by
    intro I J i j ij
    have off : (fun k l => σ s(I l, J k)) = (fun _ : Fin R => fun _ : Fin s => f) := by
      funext k l
      exact hf _ fun h' => ij l k (by rwa [Sym2.mk_isDiag_iff] at h')
    rw [off]
    exact pair_mass h κ0 hu peel P0 T C0 low high (hσ.comap i) R)
  have ch : (n.choose s : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.choose_le_two_pow n s
  refine key.trans ((mul_le_mul_of_nonneg_right ch (by positivity)).trans ?_)
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have eq : (R:ℝ)+s = n := by exact_mod_cast Nat.sub_add_cancel sn
  have small : (n:ℝ) ≤ n*s/scaleT s := by
    rw [mul_div_assoc]; exact le_mul_of_one_le_right (by positivity) h.one_le_quot
  unfold W; rw [eq]
  linarith [Nat.cast_le (α := ℝ) |>.mpr sn]

/-- The two catalogue inputs refer solely to subspaces of the cube,
at the fixed atom weights f. -/
def Endpoints (p : ℕ) (κ : ℝ) (f : Bool → ℝ) : Prop :=
  ∃ (C : ℝ) (s₀ : ℕ), 0 ≤ C ∧ ∀ s : ℕ, s₀ ≤ s →
    EndCatalogue p κ C (fun _ : Fin s => f) false ∧ EndCatalogue p κ C (fun _ : Fin s => f) true

def Bits (κ : ℝ) (f : Bool → ℝ) :=
  (∀ b, 0 ≤ f b) ∧ (∀ b, f b ≤ 1) ∧ f true + f false ≤ (2:ℝ)^κ

theorem exact_mass {ℓ c : ℕ} [Fact ℓ.Prime] (hc : CharBound ℓ c) (hp : 2 ≤ p)
    {f : Bool → ℝ} (κ0 : 0 < κ) (bits : Bits κ f) (ep : Endpoints p κ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n s : ℕ) (hol : Bool) (σ : Sym2 (Fin n) → Bool → ℝ),
      IsSym ((2:ℝ)^κ) σ → ConstantOff f σ → 1 ≤ s → s ≤ n →
      ∑ X ∈ family n s hol true, bwt σ X ≤ (2:ℝ)^(κ*lead n s + K*((n:ℝ)*s/scaleT s)) := by
  obtain ⟨β,B,s₁,β0,B0,-,reg⟩ := exists_regime hc
  obtain ⟨P,P0,peel⟩ := exists_peel p hp
  obtain ⟨C,s₂,C0,ends⟩ := ep
  obtain ⟨s₃,T⟩ := eventually_little
  let s₀ := max s₁ (max s₂ s₃)
  let K := expense β B κ C P + 2
  have K0 : 0 ≤ K := by unfold K; linarith [expense_nonneg β0 B0 κ0.le C0 P0]
  have T₀ := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s₀)
  refine ⟨K+(2+2*κ)*scaleT s₀, by positivity, fun n s hol σ hσ off s1 sn => ?_⟩
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have V0 : 0 ≤ (n:ℝ)*s/scaleT s := by positivity
  rcases le_or_gt s₀ s with hi | lo
  · obtain ⟨e₁,e₂⟩ := ends s (by omega)
    have grid : IsGrid ((2:ℝ)^κ) (fun _ : Fin s => f) := ⟨fun _ => bits.1,fun _ => bits.2.1,fun _ => bits.2.2⟩
    refine (exact_at (reg s (by omega)) κ0 grid (peel s s1) P0 (T s (by omega)) C0 e₁ e₂
      hσ off sn hol).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) V0) _
  · refine (trivial_mass sn s1 hol κ0.le hσ).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have tt : scaleT s ≤ scaleT s₀ := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by exact_mod_cast Nat.add_le_add_right lo.le 2)
    have x : (n:ℝ)*s ≤ scaleT s₀ * ((n:ℝ)*s/scaleT s) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right tt V0)
      rw [mul_div_cancel₀ _ (by linarith : scaleT s ≠ 0)]
    have lead0 : 0 ≤ lead n s := le_trans (by positivity) (le_max_left _ _)
    linarith only [mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 2+2*κ),
      mul_nonneg K0 V0, mul_nonneg κ0.le lead0]

/-- Uniform comparison of the error scales when summing over all ranks. -/
theorem scale_mono {s t : ℝ} (s1 : 1 ≤ s) (st : s ≤ t) :
    s/scaleT s ≤ 3*(t/scaleT t) := by
  have sp : 0 < s := by linarith
  have tp : 0 < t := by linarith
  have a := one_le_scaleT sp.le
  have b := one_le_scaleT tp.le
  have r : 1 ≤ t/s := (one_le_div sp).2 st
  have pos : 0 < t/s := by positivity
  have eq : (s+2)*(t/s) = t+2*(t/s) := by field_simp
  have h : scaleT t ≤ scaleT s + Real.logb 2 (t/s) := by
    rw [scaleT, scaleT, ← Real.logb_mul (by linarith) pos.ne']
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have l : Real.logb 2 (t/s) ≤ 2*(t/s) := by
    have l2 : (1:ℝ)/2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
      norm_num at this ⊢; linarith
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.log_le_sub_one_of_pos pos]
  have tt : scaleT t ≤ 3*(t/s)*scaleT s := by nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  refine (mul_le_mul_of_nonneg_left tt sp.le).trans (le_of_eq ?_)
  field_simp

theorem order_le {t : ℕ} (n : ℕ) (ht : 1 ≤ t) :
    (n:ℝ) ≤ 2*((n:ℝ)*t/scaleT t) := by
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) t)
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left (scaleT_le ht) (Nat.cast_nonneg (α := ℝ) n)]

/-- Cumulative rank. The constants do not depend on n or t. -/
theorem upper_mass {ℓ c : ℕ} [Fact ℓ.Prime] (hc : CharBound ℓ c) (hp : 2 ≤ p)
    {f : Bool → ℝ} (κ0 : 0 < κ) (bits : Bits κ f) (ep : Endpoints p κ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (hol : Bool) (σ : Sym2 (Fin n) → Bool → ℝ),
      IsSym ((2:ℝ)^κ) σ → ConstantOff f σ → 2 ≤ t → t ≤ n →
      ∑ X ∈ family n t hol false, bwt σ X ≤ (2:ℝ)^(κ*lead n t + K*((n:ℝ)*t/scaleT t)) := by
  obtain ⟨K,K0,hK⟩ := exact_mass hc hp κ0 bits ep
  refine ⟨3*K+2, by positivity, fun n t hol σ hσ off ht tn => ?_⟩
  have nt : (t:ℝ) ≤ n := by exact_mod_cast tn
  have n0 : (0:ℝ) ≤ n := by positivity
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) t)
  let V := (n:ℝ)*t/scaleT t
  have V0 : 0 ≤ V := by unfold V; positivity
  have L0 : 0 ≤ lead n t := le_trans (by positivity) (le_max_left _ _)
  have one : ∀ s ≤ t, ∑ X ∈ family n s hol true, bwt σ X ≤ (2:ℝ)^(κ*lead n t + 3*K*V) := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have h1 : ∑ X ∈ family n 0 hol true, bwt σ X ≤ ((family n 0 hol true).card : ℝ) := by
        rw [← nsmul_one, ← sum_const]
        exact sum_le_sum fun X _ => prod_le_one₀ (fun z _ => hσ.nonneg _ _) fun z _ => hσ.le_one _ _
      refine (h1.trans (by exact_mod_cast rank_zero_card n hol)).trans (Real.one_le_rpow one_le_two ?_)
      positivity
    · refine (hK n s hol σ hσ off hs0 (hs.trans tn)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs0
      have st : (s:ℝ) ≤ t := by exact_mod_cast hs
      have h1 := mul_le_mul_of_nonneg_left (lead_mono (by linarith) st nt) κ0.le
      have h2 : (n:ℝ)*s/scaleT s ≤ 3*V := by
        unfold V
        rw [mul_div_assoc, mul_div_assoc, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (scale_mono s1 st) n0
      linarith [mul_le_mul_of_nonneg_left h2 K0]
  have tV := nt.trans (order_le n (by omega : 1 ≤ t))
  have t2 : (t:ℝ)+1 ≤ (2:ℝ)^(t:ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := t))
  calc ∑ X ∈ family n t hol false, bwt σ X
      ≤ ∑ s ∈ range (t+1), ∑ X ∈ family n s hol true, bwt σ X :=
        sum_cover _ _ _ _ hσ.bwt_nonneg fun X hX => by
          obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
          simp only [Bool.false_eq_true, ite_false] at h2
          exact ⟨(rational X).rank, mem_range.2 (Nat.lt_succ_of_le h2),
            mem_filter.2 ⟨mem_univ _, h1, by simp⟩⟩
    _ ≤ ∑ _s ∈ range (t+1), (2:ℝ)^(κ*lead n t + 3*K*V) :=
        sum_le_sum fun s hs => one s (Nat.lt_succ_iff.1 (mem_range.1 hs))
    _ = ((t:ℝ)+1) * (2:ℝ)^(κ*lead n t + 3*K*V) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2:ℝ)^(t:ℝ) * (2:ℝ)^(κ*lead n t + 3*K*V) := by gcongr
    _ = (2:ℝ)^((t:ℝ) + (κ*lead n t + 3*K*V)) := by rw [← Real.rpow_add two_pos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by unfold V; linarith)

end FiniteMath.SymmWeight.Sharp
