module

public import Review.SymmSharpProof.Dense

@[expose] public section

/-! # Compatible lists at the level certified by comparable dimensions -/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {s R q p : ℕ} {β B C κ H : ℝ} {u : Fin s → Bool → ℝ} {U : Board s}

theorem eventually_little : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → scaleT s ≤ little s := by
  obtain ⟨s₀, -, cond⟩ := eventually_scale (1/2) 0 (by norm_num)
  refine ⟨s₀, fun s hs => ?_⟩
  have sqm : scaleT s ^ 2 ≤ (s:ℝ)^((1:ℝ)/2) := (cond s hs).2
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  rw [little, le_div_iff₀ (by positivity)]
  calc scaleT s * scaleT s ^ 2 ≤ (scaleT s ^ 2)^2 := by
        rw [sq (scaleT s ^ 2)]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ ((s:ℝ)^((1:ℝ)/2))^2 := by gcongr
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem sparse_price (h : Regime β B s) :
    dens β s < 1 ∧ 1 ≤ lights β 2 s ∧
      (1 + (s:ℝ)*2^s)*dens β s ^ lights β 2 s ≤ 1 := by
  have s1 := h.sR
  have η0 := h.dens_pos
  have h₁ : 2 ≤ (2:ℝ)^s := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h.hs
  have h₂ : 1 + (s:ℝ)*2^s ≤ (s:ℝ) * ((2:ℝ)^((2:ℝ)))^s := by
    rw [Real.rpow_two, pow_right_comm]
    have a := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^s)
    nlinarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (s:ℝ)),
      mul_le_mul_of_nonneg_right s1 (by positivity : 0 ≤ (2:ℝ)^s)]
  have h₃ := (mul_le_mul_of_nonneg_right h₂ (pow_nonneg η0.le (lights β 2 s))).trans
    (h.lights_small (by norm_num : (0:ℝ) ≤ 2) le_rfl)
  refine ⟨?_,?_,h₃⟩
  · rw [dens, div_lt_one (by positivity)]
    linarith [h.large]
  · by_contra! h₀
    rw [show lights β 2 s = 0 by omega, pow_zero, mul_one] at h₃
    linarith [show 0 < (s:ℝ)*2^s by positivity]

theorem count_prod {a : ℝ} (hu : IsGrid a u) (X : State s R) :
    count U u X ≤ ∏ i, mass (wgt u) (X i) := by
  unfold count mass weight
  rw [prod_univ_sum X (fun _ x => wgt u x)]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun z _ _ => wt_nonneg hu z)
  exact Fintype.mem_piFinset.2 (mem_filter.1 hz).2.1

theorem bill_le {a A : ℝ} (hu : IsGrid a u) (H1 : 1 ≤ H) (A1 : 1 ≤ A)
    (rs : R ≤ s) (X : State s R) :
    bill u H A q X ≤ A^s * ∏ i, ticket u H (X i) := by
  calc _ ≤ ∏ i, A * ticket u H (X i) := by
        refine prod_le_prod₀ (fun _ _ => price_nonneg hu H1 A1 _ _) fun i _ => ?_
        rw [price, mul_comm]
        exact mul_le_mul_of_nonneg_right (by split <;> linarith) (ticket_nonneg hu H1 _)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ A1 rs)
        (prod_nonneg fun i _ => ticket_nonneg hu H1 (X i))

theorem potential_le (κ0 : 0 < κ) (hu : IsGrid ((2:ℝ)^κ) u)
    (rs : R ≤ s) {X : State s R} {d : ℕ} (dims : ∀ i, dim (X i) ≤ d) (r : ℕ) :
    potential (total u q X) r ≤ (2:ℝ)^((scaleT s + κ*d)*r) := by
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have bound : total u q X ≤ (2:ℝ)^(scaleT s + κ*d) := by
    calc _ ≤ ∑ _i : Fin R, (2:ℝ)^(κ*d) := by
          refine sum_le_sum fun i _ => ((mass_mono hu.wgt_nonneg (active_sub _ _)).trans
            (cube_mass κ0.le hu (X i))).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (dims i)) κ0.le
      _ = R*(2:ℝ)^(κ*d) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
        rw [Real.rpow_add two_pos, scaleT, Real.rpow_logb two_pos (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ) |>.mpr rs]) (by positivity)
  rw [← pow_two]
  exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    (max_le (Real.one_le_rpow one_le_two (by positivity)) bound) _

/-- Running cost for m halvings starting at dimension d. -/
def overhead (β B C κ : ℝ) (s m d : ℕ) :=
  (m:ℝ)*(s*((8+B+C)*little s) + scaleT s*lights β 2 s) + 2*d*κ*lights β 2 s

theorem stages (h : Regime β B s) (κ0 : 0 < κ) (hu : IsGrid ((2:ℝ)^κ) u)
    (hU : U ∈ pivots s) (peel : Peels p C s) (C0 : 0 ≤ C) (T : scaleT s ≤ little s)
    (rs : R ≤ s) (m d : ℕ) (dm : d < 2^m)
    (X : State s R) (dims : ∀ i, dim (X i) ≤ d) :
    count U u X ≤ (2:ℝ)^overhead β B C κ s m d * ∏ i, ticket u (threshold p κ u U) (X i) := by
  induction m generalizing d X with
  | zero =>
    have d0 : d = 0 := by simpa using dm
    have zero : ∀ i, dim (X i) = 0 := fun i => Nat.eq_zero_of_le_zero (d0 ▸ dims i)
    simpa [overhead, d0, ticket, zero] using count_prod (U := U) hu X
  | succ m ih =>
    rw [pow_succ] at dm
    let q := d/2
    let H := threshold p κ u U
    have H1 : 1 ≤ H := Real.one_le_rpow one_le_two (by positivity)
    obtain ⟨η1,r1,cost⟩ := sparse_price h
    obtain ⟨A2,ea,-⟩ := factor_bounds h C0 T
    have A1 : 1 ≤ stageFactor B C s := by linarith
    have next := ih q (by omega)
    have key := stage_bound hu H1 (by positivity) r1 A2 h.dens_pos η1
      (le_trans (by linarith [h.sR]) ea) cost next
      (stage_split h κ0 hu hU peel C0 T rs) X (fun i => by have := dims i; omega)
    have upper := bill_le (q := q) hu H1 A1 rs X
    have p0 := (potential_pos (total u q X) (lights β 2 s)).le
    have b0 := bill_nonneg hu H1 A1 q X
    have hi := potential_le (q := q) κ0 hu rs dims (lights β 2 s)
    refine key.trans ((mul_le_mul (mul_le_mul_of_nonneg_left upper (by positivity)) hi p0
      (mul_nonneg (by positivity) (b0.trans upper))).trans ?_)
    rw [stageFactor, pow_two, ← mul_assoc, ← Real.rpow_add two_pos, mul_right_comm,
      ← Real.rpow_add two_pos]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      (prod_nonneg fun i _ => ticket_nonneg hu H1 (X i))
    have qd : 2*(q:ℝ) ≤ d := by exact_mod_cast (by omega : 2*q ≤ d)
    unfold overhead
    push_cast
    linarith [mul_le_mul_of_nonneg_right qd (by positivity : 0 ≤ κ*lights β 2 s)]

def listConstant (β B C κ : ℝ) :=
  2*(8+B+C) + (2+2*κ)*(4*(2+1)/β+1)

theorem listConstant_nonneg (β0 : 0 < β) (B0 : 0 ≤ B) (C0 : 0 ≤ C) (κ0 : 0 ≤ κ) :
    0 ≤ listConstant β B C κ := by unfold listConstant; positivity

theorem overhead_le (h : Regime β B s) (κ0 : 0 < κ) (C0 : 0 ≤ C) :
    overhead β B C κ s ⌈scaleT s⌉₊ s ≤ listConstant β B C κ * ((s:ℝ)^2 / scaleT s) := by
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have T0 : 0 < scaleT s := by linarith
  have B0 := h.B0
  have b0 := h.β0
  have m : (⌈scaleT s⌉₊:ℝ) ≤ 2*scaleT s := by linarith [Nat.ceil_lt_add_one T0.le]
  have t2 := h.sq.trans h.xs
  have l := h.lights_le (by norm_num : (0:ℝ) ≤ 2)
  let L := 4*((2:ℝ)+1)/β+1
  have h₁ : (⌈scaleT s⌉₊:ℝ) * (s*((8+B+C)*little s)) ≤
      2*(8+B+C)*((s:ℝ)^2/scaleT s) := by
    refine (mul_le_mul_of_nonneg_right m (by unfold little; positivity)).trans (le_of_eq ?_)
    unfold little; field_simp
  have h₂ : (⌈scaleT s⌉₊:ℝ) * scaleT s ≤ 2*s := by
    nlinarith [mul_le_mul_of_nonneg_right m T0.le]
  have h₃ : (⌈scaleT s⌉₊:ℝ)*scaleT s*lights β 2 s ≤ 2*s*(L*(s/scaleT s)) :=
    mul_le_mul h₂ l (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left l (show 0 ≤ 2*s*κ by positivity)
  unfold overhead listConstant
  unfold L at h₃
  simp only [div_eq_mul_inv] at h₁ h₃ h₄ ⊢
  linarith only [h₁, h₃, h₄]

theorem batch_count (h : Regime β B s) (κ0 : 0 < κ) (hu : IsGrid ((2:ℝ)^κ) u)
    (hU : U ∈ pivots s) (peel : Peels p C s) (C0 : 0 ≤ C) (T : scaleT s ≤ little s)
    (rs : R ≤ s) :
    compMass U R (fun _ => u) ≤
      (2:ℝ)^(R*(κ*((level p κ u U:ℝ)+1)) + listConstant β B C κ*((s:ℝ)^2/scaleT s)) := by
  let X : State s R := fun _ => univ
  have eq : compMass U R (fun _ => u) = count U u X := by
    unfold compMass count legal mass
    refine sum_congr ?_ fun _ _ => rfl
    ext z; rw [mem_filter, mem_filter]
    refine and_congr_right fun _ => ⟨fun hz => ⟨fun _ => mem_univ _,fun i j hij => ?_⟩,
      fun hz i j hij => hz.2 i j hij.ne⟩
    rcases lt_or_gt_of_ne hij with lt | gt
    · exact hz i j lt
    · exact (compatible_symm (mem_filter.1 hU).2.1.1 _ _).2 (hz j i gt)
  have width : ∀ i, dim (X i) ≤ s := fun i => by
    have d := Submodule.finrank_le (diffs (X i))
    rw [Module.finrank_fin_fun] at d
    exact d
  have steps : s < 2^⌈scaleT s⌉₊ := by
    have b := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil (scaleT s))
    rw [scaleT, Real.rpow_logb two_pos (by norm_num) (by positivity), Real.rpow_natCast] at b
    exact_mod_cast (show (s:ℝ) < 2^⌈scaleT s⌉₊ by unfold scaleT; linarith)
  rw [eq]
  refine (stages h κ0 hu hU peel C0 T rs _ _ steps X width).trans ?_
  have H1 : 1 ≤ threshold p κ u U := Real.one_le_rpow one_le_two (by positivity)
  have each : (∏ i, ticket u (threshold p κ u U) (X i)) ≤ (threshold p κ u U)^R := by
    have b := prod_le_prod₀ (s := univ) (fun i _ => ticket_nonneg hu H1 (X i))
      (fun i _ => ticket_le hu H1 (X i))
    rwa [prod_const, card_univ, Fintype.card_fin] at b
  refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (overhead_le h κ0 C0)) each
    (prod_nonneg fun i _ => ticket_nonneg hu H1 _) (by positivity)).trans (le_of_eq ?_)
  rw [threshold, pow_two, ← Real.rpow_add two_pos]
  congr 1; ring

/-- The list bound for all lengths. Only the rational rectangle and
peeling are used here. Neither endpoint catalogue is required. -/
theorem list_mass (h : Regime β B s) (κ0 : 0 < κ) (hu : IsGrid ((2:ℝ)^κ) u)
    (hU : U ∈ pivots s) (peel : Peels p C s) (C0 : 0 ≤ C) (T : scaleT s ≤ little s)
    (R : ℕ) :
    compMass U R (fun _ => u) ≤ (2:ℝ)^(R*(κ*((level p κ u U:ℝ)+1)) +
      ((R:ℝ)/s+1)*(listConstant β B C κ*((s:ℝ)^2/scaleT s))) := by
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have nonneg := listConstant_nonneg h.β0 h.B0 C0 κ0.le
  have s0 : (0:ℝ) < s := by linarith [h.sR]
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases le_or_gt R s with rs | sr
    · refine (batch_count h κ0 hu hU peel C0 T rs).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have : 0 ≤ (R:ℝ)/s*(listConstant β B C κ*((s:ℝ)^2/scaleT s)) := by positivity
      linarith
    · obtain ⟨R', rfl⟩ : ∃ R', R = s + R' := ⟨R-s, by omega⟩
      have b₁ := batch_count h κ0 hu hU peel C0 T le_rfl
      have b₂ := ih R' (by have := h.hs; omega)
      have n₂ : 0 ≤ compMass U R' (fun _ => u) :=
        sum_nonneg fun z _ => Finset.prod_nonneg fun _ _ => hu.wgt_nonneg _
      refine (comp_split U s R' (fun _ => u) (fun _ => hu)).trans
        ((mul_le_mul b₁ b₂ n₂ (by positivity)).trans (le_of_eq ?_))
      rw [← Real.rpow_add two_pos]
      congr 1
      push_cast; field_simp; ring

end FiniteMath.SymmWeight.Sharp
