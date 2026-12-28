module

public import Review.SymmSharpProof.Sparse
public import Review.SymmNamingProof.Peeling

@[expose] public section

/-! # A large dense active family yields a comparable pair

The intrinsic spread threshold is T³. Uniform peeling therefore costs
O(s/T²) bits at each of the O(T) stages.
-/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmCount FiniteMath.SymmNaming
open scoped Classical

variable {s R q p : ℕ} {β B C κ A η : ℝ} {u : Fin s → Bool → ℝ} {U : Board s}

def little (s : ℕ) : ℝ := (s:ℝ)/(scaleT s)^2

def Peels (p : ℕ) (C : ℝ) (s : ℕ) : Prop :=
  ∀ X : Finset (Cube s), X.Nonempty → ∃ Y ⊆ X, Spread p Y ∧
    (X.card:ℝ) ≤ (2:ℝ)^(C*little s) * Y.card

theorem exists_peel (p : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 1 ≤ s → Peels p C s := by
  obtain ⟨C,C0,peel⟩ := peeling_input p hp
  refine ⟨C,C0,fun s hs X hX => ?_⟩
  have T1 := one_le_scaleT (by positivity : 0 ≤ (s:ℝ))
  obtain ⟨Y,sub,ne,sp,le⟩ := peel_cube (peel s (scaleT s ^ 3) hs (one_le_pow₀ T1)) X hX
  refine ⟨Y, sub, ⟨ne, sp⟩, ?_⟩
  have x0 : (0:ℝ) < X.card := by exact_mod_cast hX.card_pos
  have y0 : (0:ℝ) < Y.card := by exact_mod_cast ne.card_pos
  rw [← div_le_iff₀ y0, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
  have T0 : 0 < scaleT s := by linarith
  refine le.trans (le_of_eq ?_)
  change C * (s * scaleT s) / (scaleT s)^3 = C*((s:ℝ)/scaleT s^2)
  field_simp

theorem retain (peel : Peels p C s) {X : Finset (Cube s)} (ne : X.Nonempty)
    (uniform : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ X, t ≤ wgt u x ∧ wgt u x ≤ 2*t) :
    ∃ Y ⊆ X, Spread p Y ∧ mass (wgt u) X ≤ 2 * (2:ℝ)^(C*little s) * mass (wgt u) Y := by
  obtain ⟨Y,sub,sp,card⟩ := peel X ne
  obtain ⟨t,t0,m⟩ := uniform
  refine ⟨Y,sub,sp,?_⟩
  have upper : mass (wgt u) X ≤ 2*t*X.card := by
    calc _ ≤ ∑ _x ∈ X, 2*t := sum_le_sum fun x hx => (m x hx).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have lower : t*Y.card ≤ mass (wgt u) Y := by
    calc _ = ∑ _x ∈ Y, t := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun x hx => (m x (sub hx)).1
  refine upper.trans ((mul_le_mul_of_nonneg_left card (by positivity)).trans ?_)
  linarith [mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 2 * (2:ℝ)^(C*little s))]

theorem below_next {X Y : Finset (Cube s)} (κ0 : 0 < κ) (hu : IsGrid ((2:ℝ)^κ) u)
    (hU : U ∈ pivots s) (sx : Spread p X) (sy : Spread p Y) (orth : Orth U X Y)
    (x₁ : q < dim X) (y₁ : q < dim Y) (x₂ : dim X ≤ 2*q+1) (y₂ : dim Y ≤ 2*q+1) :
    min (mass (wgt u) X) (mass (wgt u) Y) < (2:ℝ)^(κ*((level p κ u U:ℝ)+1)) := by
  by_contra! h
  let j := level p κ u U + 1
  have bound : (2:ℝ)^(κ*j) ≤ min (mass (wgt u) X) (mass (wgt u) Y) := by
    unfold j; push_cast; exact h
  obtain ⟨mx,my⟩ := le_min_iff.1 bound
  have low : ∀ Z : Finset (Cube s), (2:ℝ)^(κ*j) ≤ mass (wgt u) Z → j ≤ dim Z := by
    intro Z hz
    have h₁ := (Real.rpow_le_rpow_left_iff one_lt_two).1 (hz.trans (cube_mass κ0.le hu Z))
    exact_mod_cast (le_of_mul_le_mul_left h₁ κ0)
  have jx := low X mx
  have jy := low Y my
  have ds : dim X + dim Y ≤ s := orth_dims U hU X Y orth
  let d := min (dim X) (dim Y)
  have hit : AtLeast p κ u j U := by
    refine Or.inr ⟨d, by omega, by omega, X, Y, ⟨sx,mx,by omega,by omega,by omega⟩,
      ⟨sy,my,by omega,by omega,by omega⟩, orth⟩
  exact Nat.findGreatest_is_greatest (P := fun i => AtLeast p κ u i U)
    (Nat.lt_succ_self (level p κ u U)) (by change j ≤ s; omega) hit

/-- The factors paid once per stage, in their multiplicative form. -/
def surcharge (β B C : ℝ) (s : ℕ) : ℝ :=
  (2*s / dens β s) * loss β B (dens β s/2) s * (2 * (2:ℝ)^(C*little s))

theorem loss_bound (h : Regime β B s) (T : scaleT s ≤ little s) :
    loss β B (dens β s/2) s ≤ (2:ℝ)^((5+B)*little s) := by
  have s1 := h.sR
  have s0 : (0:ℝ) < s := by linarith
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have x0 : 0 < (s:ℝ)^β := by positivity
  have hB := h.B0
  have p1 : (s:ℝ)+2 = (2:ℝ)^(scaleT s) := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
  have e1 : 72*(s:ℝ)^2/(dens β s/2) ≤ (2:ℝ)^(5*little s) := by
    have : 72*(s:ℝ)^2/(dens β s/2) = (9/4)*((s:ℝ)^2*(s:ℝ)^β) := by unfold dens; field_simp; ring
    rw [this]
    calc (9/4)*((s:ℝ)^2*(s:ℝ)^β) ≤ (9/4)*((s:ℝ)^2*s) := by gcongr; exact h.xs
      _ ≤ ((s:ℝ)+2)^5 := by nlinarith [pow_pos s0 3, pow_pos s0 4, pow_pos s0 5, pow_pos s0 2]
      _ = (2:ℝ)^(5*scaleT s) := by
          rw [p1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have e2 : (s:ℝ)^(1-β) ≤ little s := by
    rw [Real.rpow_sub s0, Real.rpow_one, little]
    exact div_le_div_of_nonneg_left s0.le (by positivity) h.sq
  unfold loss
  rw [add_mul, Real.rpow_add two_pos]
  exact mul_le_mul e1 (Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)) (by positivity) (by positivity)

def stageFactor (B C : ℝ) (s : ℕ) := (2:ℝ)^((8+B+C)*little s)

theorem factor_bounds (h : Regime β B s) (C0 : 0 ≤ C) (T : scaleT s ≤ little s) :
    2 ≤ stageFactor B C s ∧ 2*s ≤ dens β s * stageFactor B C s ∧
      surcharge β B C s ≤ stageFactor B C s := by
  have s1 := h.sR
  have s0 : (0:ℝ) < s := by linarith
  have L1 := (one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)).trans T
  have L0 : 0 < little s := by linarith
  have B0 := h.B0
  have eta := h.dens_pos
  have front : 2*s/dens β s ≤ (2:ℝ)^(2*little s) := by
    have eq : 2*s/dens β s = (1/32)*(s*(s:ℝ)^β) := by unfold dens; field_simp; ring
    rw [eq]
    have p1 : (s:ℝ)+2 = (2:ℝ)^(scaleT s) := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
    calc (1/32)*(s*(s:ℝ)^β) ≤ (1/32)*(s*s) := by gcongr; exact h.xs
      _ ≤ ((s:ℝ)+2)^2 := by nlinarith
      _ = (2:ℝ)^(2*scaleT s) := by
          rw [p1, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have e : 2 ≤ (2:ℝ)^little s := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two L1
  refine ⟨e.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)),?_,?_⟩
  · rw [mul_comm (dens β s), ← div_le_iff₀ eta]
    exact front.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
  · have l := loss_bound h T
    have l0 := loss_nonneg (β := β) (B := B) (s := s) (half_pos eta)
    calc surcharge β B C s ≤ (2:ℝ)^(2*little s) * (2:ℝ)^((5+B)*little s) *
          ((2:ℝ)^little s * (2:ℝ)^(C*little s)) := by unfold surcharge; gcongr
      _ = stageFactor B C s := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          unfold stageFactor; congr 1; ring

def threshold (p : ℕ) (κ : ℝ) (u : Fin s → Bool → ℝ) (U : Board s) :=
  (2:ℝ)^(κ*((level p κ u U:ℝ)+1))

theorem stage_split (h : Regime β B s) (κ0 : 0 < κ) (hu : IsGrid ((2:ℝ)^κ) u)
    (hU : U ∈ pivots s) (peel : Peels p C s) (C0 : 0 ≤ C) (T : scaleT s ≤ little s)
    (rs : R ≤ s) (X : State s R) (dims : ∀ i, dim (X i) ≤ 2*q+1)
    (big : threshold p κ u U * stageFactor B C s < total u q X) :
    Reduces u (stageFactor B C s) q X ∨ Shrinks U u (dens β s) q X := by
  set A := stageFactor B C s
  set H := threshold p κ u U
  set w := total u q X
  set η := dens β s
  have H1 : 1 ≤ H := Real.one_le_rpow one_le_two (by positivity)
  obtain ⟨A2,ea,sur⟩ := factor_bounds h C0 T
  have A0 : 0 < A := by linarith
  have aw : A < w := (le_mul_of_one_le_left A0.le H1).trans_lt big
  have w0 := A0.trans aw
  have η0 := h.dens_pos
  have s1 := h.sR
  have s0 : (0:ℝ) < s := by linarith
  by_cases sparse : (∑ i, mass (wgt u) (heavyAt U u q η X i)) ≤ η * w
  · exact Or.inr (sparse_step hu rs sparse)
  obtain ⟨i,j,S,si,V,vj,mS,mV,hd⟩ := pair_labels hu h.hs rs η0 w0 (not_le.1 sparse)
  have tiny : ∀ Z : Finset (Cube s), η*w ≤ 2*s*mass (wgt u) Z →
      (4:ℝ)⁻¹^s ≤ η/2/8*mass (wgt u) Z := by
    intro Z m
    have one : 1 ≤ mass (wgt u) Z := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*(s:ℝ) by positivity)
      rw [mul_one]
      exact ea.trans ((mul_le_mul_of_nonneg_left aw.le η0.le).trans m)
    have e : η/(2*s) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [h.dens_le]
    have tiny' : (4:ℝ)⁻¹^s ≤ η/2/8*(η/(2*s)) := h.tiny.trans (le_of_eq (by field_simp; ring))
    exact tiny'.trans (mul_le_mul_of_nonneg_left (e.trans one) (by positivity))
  have cw : ∀ Z : Finset (Cube s), Z.card ≤ 2^s := fun Z => by simpa using card_le_univ Z
  obtain ⟨tb1,tb2⟩ := table_bounds h.hs U hU
  obtain ⟨S',s',V',v',nS,nV,lS,lV,uS,uV,t,ht⟩ := rect_mass h.hs h.rect (half_pos η0)
    (by rw [h.rpow_neg]; exact le_of_eq (by ring)) (cubeTable U) tb1 tb2 hu.wgt_nonneg
    hu.wgt_le_one hu.wgt_nonneg hu.wgt_le_one S V (cw _) (cw _) (tiny _ mS) (tiny _ mV)
    (hd.trans (successes_pair _ _ _ _).le)
  obtain ⟨Y,sy,spY,my⟩ := retain peel nS uS
  obtain ⟨Z,vz,spZ,mz⟩ := retain peel nV uV
  have pay : ∀ P Q L : Finset (Cube s), η*w ≤ 2*s*mass (wgt u) P →
      mass (wgt u) P ≤ loss β B (η/2) s * mass (wgt u) Q →
      mass (wgt u) Q ≤ 2*(2:ℝ)^(C*little s) * mass (wgt u) L →
      w ≤ A * mass (wgt u) L := by
    intro P Q L hp hq hl
    have hp' : w ≤ 2*s/η * mass (wgt u) P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ η0, mul_comm w]; exact hp
    refine hp'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right sur (mass_nonneg hu.wgt_nonneg _)))
    unfold surcharge
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hl (loss_nonneg (by positivity))))
      (by positivity)
  have wtY := pay S S' Y mS lS my
  have wtZ := pay V V' Z mV lV mz
  have subY := sy.trans (s'.trans (si.trans (active_sub _ _)))
  have subZ := vz.trans (v'.trans (vj.trans (active_sub _ _)))
  have orth : Orth U Y Z := by
    intro x hx x' hx' y hy y' hy'
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, ← cubeTable_apply,
      ← cubeTable_apply, ← cubeTable_apply, ← cubeTable_apply, ht _ (sy hx) _ (vz hy),
      ht _ (sy hx') _ (vz hy), ht _ (sy hx) _ (vz hy'), ht _ (sy hx') _ (vz hy')]
    simp
  have qi : q < dim (X i) := by
    by_contra! e
    have he : S = ∅ := subset_empty.mp (by simpa [active, not_lt.2 e] using si)
    rw [he, mass, sum_empty, mul_zero] at mS
    exact (not_lt.2 mS) (mul_pos η0 w0)
  have qj : q < dim (X j) := by
    by_contra! e
    have he : V = ∅ := subset_empty.mp (by simpa [active, not_lt.2 e] using vj)
    rw [he, mass, sum_empty, mul_zero] at mV
    exact (not_lt.2 mV) (mul_pos η0 w0)
  rcases le_or_gt (dim Y) q with low | y
  · exact Or.inl ⟨i, qi, Y, subY, low, wtY⟩
  rcases le_or_gt (dim Z) q with low | z
  · exact Or.inl ⟨j, qj, Z, subZ, low, wtZ⟩
  have final := below_next κ0 hu hU spY spZ orth y z ((dim_le subY).trans (dims i))
    ((dim_le subZ).trans (dims j))
  rw [mul_comm] at big
  exact False.elim ((not_le.2 final) (le_min (le_of_mul_le_mul_left (big.le.trans wtY) A0)
    (le_of_mul_le_mul_left (big.le.trans wtZ) A0)))

end FiniteMath.SymmWeight.Sharp
