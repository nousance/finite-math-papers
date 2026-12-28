module

public import FiniteMath.Corank.Uniform

@[expose] public section

/-!
# Few missing dimensions, with explicit constants

The parameters for the tolerance `1/u` are `δ = 1/u`, `τ = 1/u³`, a middle block of `n/(8u)`
coordinates, `L = 100u` and `T = 32 L 4^L`. Every condition of the finite argument holds as soon
as `2^(210u) k ≤ n`.
-/

noncomputable section
namespace CorankExtra.SmallCorank

variable {u n k : ℕ}

/-- All costs of the finite argument are small multiples of this one. -/
def unit (u k : ℕ) : ℕ := 2^24 * u^2 * 2^(200*u) * k

def moment (u : ℕ) : ℕ := 32 * (100*u) * 4^(100*u)

lemma moment_eq (u : ℕ) : moment u = 3200 * u * 2^(200*u) := by
  unfold moment
  rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, show 2*(100*u) = 200*u by ring]
  ring

private lemma sixth (hu : 16 ≤ u) : 2^30 * u^6 ≤ 2^(10*u) := by
  calc 2^30 * u^6 ≤ 2^(4*u) * (2^u)^6 := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 6
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- The middle block carries `8u³` times the unit. -/
lemma block (hu : 16 ≤ u) (hk : 2^(210*u) * k ≤ n) : 8 * u^3 * unit u k ≤ n / (8*u) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  refine le_trans ?_ hk
  have h := Nat.mul_le_mul_right (2^(200*u) * k) (sixth hu)
  calc 8 * u^3 * unit u k * (8*u) = 2^30 * u^6 * (2^(200*u) * k) := by unfold unit; ring
    _ ≤ 2^(10*u) * (2^(200*u) * k) := h
    _ = _ := by rw [← mul_assoc, ← pow_add]; congr 2; ring

/-- The unit against the individual costs. -/
lemma costs (hu : 16 ≤ u) (hk : 1 ≤ k) :
    let r := 2 * (66*(8*u+1) + 1 + 4*u) * k
    4 * r * moment u ≤ unit u k ∧ r * moment u ≤ unit u k ∧ 100*u*k + 1 ≤ unit u k ∧
      2 * ((66*(8*u+1)+1)*k + 4*u + 1) ≤ unit u k ∧ 100*u*(u*k) + u^2 ≤ unit u k ∧
      16 ≤ unit u k := by
  intro r
  have hp : 1 ≤ 2^(200*u) := Nat.one_le_two_pow
  have hu2 : u ≤ u^2 := Nat.le_self_pow two_ne_zero u
  have hy : u^2 * k ≤ u^2 * 2^(200*u) * k := by
    apply Nat.mul_le_mul_right
    exact Nat.le_mul_of_pos_right _ hp
  have hku : u^2 ≤ u^2 * k := Nat.le_mul_of_pos_right _ hk
  have huk : u * k ≤ u^2 * k := Nat.mul_le_mul_right k hu2
  have hk1 : k ≤ u * k := Nat.le_mul_of_pos_left k (by omega)
  have hunit : unit u k = 2^24 * (u^2 * 2^(200*u) * k) := by unfold unit; ring
  have hr : r ≤ 1080 * (u*k) := by
    have : 66*(8*u+1) + 1 + 4*u ≤ 540*u := by omega
    calc r ≤ 2 * (540*u) * k := by unfold r; gcongr
      _ = _ := by ring
  have hT : 4 * r * moment u ≤ unit u k := by
    rw [moment_eq, hunit]
    calc 4 * r * (3200 * u * 2^(200*u)) ≤ 4 * (1080 * (u*k)) * (3200 * u * 2^(200*u)) := by gcongr
      _ = 13824000 * (u^2 * 2^(200*u) * k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  have h256 : 256 ≤ u^2 := Nat.pow_le_pow_left hu 2
  refine ⟨hT, le_trans ?_ hT, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_le_mul_right _ (by omega)
  · rw [hunit, show 100*u*k = 100*(u*k) by ring]; omega
  · have e : (66*(8*u+1)+1)*k = 528*(u*k) + 67*k := by ring
    rw [hunit, e]; omega
  · rw [hunit, show 100*u*(u*k) = 100*(u^2*k) by ring]; omega
  · rw [hunit]; omega

private lemma decay (L : ℕ) : Grid.q L ^ (32 * L * 4^L) ≤ Real.exp (-L) := by
  have h4 : (0:ℝ) < 4^L := by positivity
  have hq : Grid.q L ≤ Real.exp (-(1 / (32 * 4^L))) := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    unfold Grid.q
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 L, pow_mul]
    field_simp
    ring
  refine (pow_le_pow_left₀ (Grid.q_nonneg L) hq _).trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  field_simp

private lemma half_power : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]

lemma grid_powers {L : ℕ} (hL : 1 ≤ L) :
    (2:ℝ)^L * Grid.q L ^ (32 * L * 4^L) ≤ 1 ∧ Grid.q L ^ (32 * L * 4^L) ≤ 1/2 := by
  have h2 : (2:ℝ)^L ≤ Real.exp L := by
    have h := pow_le_pow_left₀ (by norm_num) half_power L
    rwa [← Real.exp_natCast_mul, mul_one] at h
  have he : Real.exp (L:ℝ) * Real.exp (-L) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hd := decay L
  have h1 : (2:ℝ) ≤ 2^L := le_self_pow₀ (by norm_num) (by omega)
  have h0 := (Real.exp_pos (-(L:ℝ))).le
  constructor
  · refine (mul_le_mul h2 hd (pow_nonneg (Grid.q_nonneg L) _) (Real.exp_pos _).le).trans he.le
  · refine hd.trans ?_
    have := mul_le_mul_of_nonneg_right (h1.trans h2) h0
    linarith

/-- Sizes of the middle block `m` and of the precision `J`. The number `Z` bounds the costs. -/
lemma sizes {m J Z : ℕ} (hu : 16 ≤ u) (hk : 1 ≤ k) (hm : m = n / (8*u))
    (hJ : J = ((u-1)*n) / (u*k)) (hZ : 8 * u^3 * Z ≤ m) (h16 : 16 ≤ Z)
    (hL : 100*u*(u*k) + u^2 ≤ Z) :
    Z ≤ m ∧ 8*u*m ≤ n ∧ n ≤ (8*u+1)*m ∧ 2*k ≤ Z ∧ 100*u ≤ J ∧ 4*m + J*k ≤ n ∧
      u*n ≤ u*(J*k) + 2*n ∧ 10*n + Z ≤ (100*u-1)*m := by
  have hu0 : 0 < u := by omega
  have huk : 0 < u*k := Nat.mul_pos hu0 hk
  have hmn : 8*u*m ≤ n := by rw [hm]; exact Nat.mul_div_le _ _
  have hmn' : n < 8*u*m + 8*u := by
    have := Nat.lt_mul_div_succ n (show 0 < 8*u by omega)
    rwa [← hm, mul_add, mul_one] at this
  have hu3 : 1 ≤ u^3 := Nat.one_le_pow _ _ hu0
  have hcoef : 8 * Z ≤ 8 * u^3 * Z := Nat.mul_le_mul_right Z (by omega)
  have hZm : 8 * Z ≤ m := hcoef.trans hZ
  have huu : 16 * u ≤ u^2 := by rw [pow_two]; exact Nat.mul_le_mul_right u hu
  have hkk : 16 * k ≤ u * k := Nat.mul_le_mul_right k hu
  have hukk : 100 * (u*k) ≤ 100*u*(u*k) := Nat.mul_le_mul_right _ (by omega)
  have h8m : 128*m ≤ 8*u*m := Nat.mul_le_mul_right m (by omega)
  have hJup : J*(u*k) ≤ (u-1)*n := by rw [hJ]; exact Nat.div_mul_le_self _ _
  have hJlo : (u-1)*n < J*(u*k) + u*k := by
    have := Nat.lt_mul_div_succ ((u-1)*n) huk
    rwa [← hJ, mul_comm (u*k), add_mul, one_mul] at this
  have hsub : (u-1)*n + n = u*n := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hu0
    rw [Nat.add_sub_cancel]; ring
  have eJ : J*(u*k) = u*(J*k) := by ring
  rw [eJ] at hJup hJlo
  refine ⟨by omega, hmn, ?_, by omega, ?_, ?_, by omega, ?_⟩
  · rw [add_mul, one_mul]; omega
  · rw [hJ, Nat.le_div_iff_mul_le huk]
    exact (show 100*u*(u*k) ≤ n by omega).trans (Nat.le_mul_of_pos_left n (by omega))
  · apply Nat.le_of_mul_le_mul_left _ hu0
    have e : u*(4*m + J*k) = 4*(u*m) + u*(J*k) := by ring
    have e' : 8*u*m = 8*(u*m) := by ring
    rw [e]; omega
  · have e : (100*u-1)*m + m = 100*(u*m) := by
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ 100*u by omega)
      rw [hw, Nat.add_sub_cancel]
      calc w*m + m = (w+1)*m := by ring
        _ = 100*(u*m) := by rw [← hw]; ring
    have e' : 8*u*m = 8*(u*m) := by ring
    have h16m : 16*m ≤ u*m := Nat.mul_le_mul_right m hu
    omega

private lemma third {x Z m : ℝ} (hu : 0 < u) (hblock : 8 * (u:ℝ)^3 * Z ≤ m) (hx : x ≤ Z) :
    x ≤ 1/(u:ℝ)^3 / 8 * m := by
  have huR0 : (0:ℝ) < u := by exact_mod_cast hu
  rw [div_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (u:ℝ)^3 * 8)
  linarith

/-- The finite parameters. -/
theorem regime (hu : 16 ≤ u) (hk : 1 ≤ k) (hn : 2^(210*u) * k ≤ n) :
    ∃ p : Regime n k (1/(u:ℝ)) (1/(u:ℝ)^3), (1 - 2*(1/(u:ℝ)))*n ≤ (p.J:ℝ)*k := by
  have hblock := block hu hn
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := costs hu hk
  obtain ⟨m, hm⟩ : ∃ m, m = n / (8*u) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ((u-1)*n) / (u*k) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = moment u := ⟨_, rfl⟩
  have hu0 : 0 < u := by omega
  have hg := grid_powers (show 1 ≤ 100*u by omega)
  rw [show 32 * (100*u) * 4^(100*u) = T from hT.symm] at hg
  have hT0 : 0 < T := by rw [hT]; unfold moment; positivity
  rw [← hm] at hblock
  rw [← hT] at c1 c2
  generalize unit u k = Z at hblock c1 c2 c3 c4 c5 c6
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := sizes hu hk hm hJ hblock c6 c5
  clear hm hJ hT
  have huR : (16:ℝ) ≤ u := by exact_mod_cast hu
  have huR0 : (0:ℝ) < u := by linarith
  have hblockR : 8 * (u:ℝ)^3 * Z ≤ m := by exact_mod_cast hblock
  have hmn : m ≤ n := (Nat.le_mul_of_pos_left m (by omega : 0 < 8*u)).trans s2
  have hpivot : (k:ℝ) ≤ 1/(u:ℝ)^3 / 2 * n := by
    have h1 := third (x := 2 * k) hu0 hblockR (by exact_mod_cast s4)
    have h2 : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1/(u:ℝ)^3 / 8)
    have h4 : 0 ≤ 1/(u:ℝ)^3 * n := by positivity
    linarith
  have hε : 1 / (2:ℝ)^(4*u) ≤ 1/(u:ℝ)/4 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h : u*4 ≤ 2^(4*u) := by rw [mul_comm]; exact (Nat.lt_two_pow_self).le
    exact_mod_cast h
  have hτ' : 1/(u:ℝ)^3 < 1/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (u:ℝ) ≤ (u:ℝ)^3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hδ' : 1/(u:ℝ) < 1/8 := by rw [div_lt_div_iff₀ huR0 (by norm_num)]; linarith
  have hsmall : (66*(8*u+1)+1)*k + 4*u + 1 ≤ m/2 := by omega
  have hsize : k + 2*m ≤ n := by
    have : 128*m ≤ 8*u*m := Nat.mul_le_mul_right m (by omega)
    omega
  have hmany := third (x := ((100*u*k : ℕ):ℝ) + 1) hu0 hblockR (by exact_mod_cast c3)
  have hlow := third (x := ((2 * (66*(8*u+1) + 1 + 4*u) * k * T : ℕ):ℝ)) hu0 hblockR
    (by exact_mod_cast c2)
  let p : Regime n k (1/(u:ℝ)) (1/(u:ℝ)^3) := {
    q := 8*u+1, d := 4*u, m := m, J := J, L := 100*u, T := T,
    hn := by omega, hk := hk, hkn := by omega,
    hδ := by positivity, hδ' := hδ', hτ := by positivity, hτ' := hτ',
    hL := by omega, hJ := s5, hT := hT0,
    hpow := hg.1, hpow' := hg.2, hε := hε,
    hq := s3, hcut := s6, hsmall := hsmall, hsize := hsize,
    hpivot := hpivot, hmany := hmany, hlow := hlow,
    hgrid := (Nat.add_le_add_left c1 _).trans s8 }
  refine ⟨p, ?_⟩
  change (1 - 2*(1/(u:ℝ)))*n ≤ (J:ℝ)*k
  have h3 : (u:ℝ)*n ≤ u*((J:ℝ)*k) + 2*n := by exact_mod_cast s7
  have h4 : (1 - 2*(1/(u:ℝ)))*n = (u*n - 2*n)/u := by field_simp
  rw [h4, div_le_iff₀ huR0]
  linarith

/-- The polynomial number of layouts and types is absorbed by one factor `2^(n/u)`. -/
lemma polynomial (hu : 16 ≤ u) (hn : 2^(16*u) ≤ n) :
    16 * (n:ℝ)^3 ≤ ((2:ℝ)^(1/(u:ℝ)))^n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact absurd hn (by simp)
  have huR0 : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  let t := Nat.log 2 n
  have hlo : 2^t ≤ n := Nat.pow_log_le_self 2 hn0
  have hhi : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have ht : 16*u ≤ t := Nat.le_log_of_pow_le (by norm_num) hn
  have h3 : 16 * n^3 ≤ 2^(3*t+7) := by
    calc 16 * n^3 ≤ 16 * (2^(t+1))^3 := by gcongr
      _ = _ := by rw [← pow_mul]; ring
  have hsq : t^2 ≤ 2^t := by
    have h4 : ∀ s, 4 ≤ s → s^2 ≤ 2^s := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => norm_num
      | succ s h ih => rw [pow_succ 2 s]; nlinarith
    exact h4 t (by omega)
  have hexp : (3*t+7)*u ≤ n := by
    refine le_trans ?_ (hsq.trans hlo)
    have h1 : (3*t+7)*(16*u) ≤ (3*t+7)*t := Nat.mul_le_mul_left _ ht
    nlinarith
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  calc 16 * (n:ℝ)^3 ≤ (2:ℝ)^(3*t+7) := by exact_mod_cast h3
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [one_div_mul_eq_div, le_div_iff₀ huR0]
      exact_mod_cast hexp

lemma entropy_le (hu : 16 ≤ u) : Sparse.entropy (1/(u:ℝ)^3) ≤ 1/u := by
  have huR : (16:ℝ) ≤ u := by exact_mod_cast hu
  have huR0 : (0:ℝ) < u := by linarith
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  set τ : ℝ := 1/(u:ℝ)^3 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := by
    rw [hτ, div_lt_one (by positivity)]
    exact one_lt_pow₀ (by linarith) (by norm_num)
  have h1 : -τ * Real.log τ = 3 * Real.log u * τ := by
    rw [hτ, one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have h2 : -(1-τ) * Real.log (1-τ) ≤ τ := by
    have h := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hτ1)
    have h' := mul_le_mul_of_nonneg_left h (sub_pos.mpr hτ1).le
    rw [mul_sub, mul_one, mul_inv_cancel₀ (sub_pos.mpr hτ1).ne'] at h'
    linarith
  have h3 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos huR0
  have h4 : 3 * u * τ = 3 / (u:ℝ)^2 := by rw [hτ]; field_simp
  unfold Sparse.entropy
  rw [div_le_iff₀ (by linarith)]
  have h5 : 3 / (u:ℝ)^2 ≤ 1/u * (1/2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1/(u:ℝ))
  have h7 := mul_le_mul_of_nonneg_right h3 hτ0.le
  nlinarith

variable (K : Type*) [Field K] [CharZero K]

/-- Matrices without a short kernel vector modulo two. -/
theorem avoiding (hu : 16 ≤ u) (hk : 1 ≤ k) (hn : 2^(210*u) * k ≤ n) :
    Sparse.avoiding K n k (Sparse.short n (1/(u:ℝ)^3)) ≤
      (2:ℝ)^(-(1 - 4*(1/(u:ℝ)))*n*k) := by
  obtain ⟨p, hJ⟩ := regime hu hk hn
  have hn' : 2^(16*u) ≤ n := (Nat.pow_le_pow_right (by decide) (by omega)).trans
    ((Nat.le_mul_of_pos_right _ hk).trans hn)
  exact (Regime.avoiding_le K p (fun E =>
    p.fixed_of_cases E (p.heavy_le E) (p.light_le E))).trans (p.bound_le (polynomial hu hn') hJ)

/-- The relative loss is at most `5/u` as long as `2^(210u+1) k ≤ n`. -/
theorem tail (hu : 16 ≤ u) (hk : 1 ≤ k) (hn : 2^(210*u+1) * k ≤ n) :
    Sparse.tail K n k ≤ (2:ℝ)^(-(1 - 5/(u:ℝ))*n*k) := by
  have huR : (16:ℝ) ≤ u := by exact_mod_cast hu
  have huR0 : (0:ℝ) < u := by linarith
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hbig : 4*u ≤ 2^(210*u+1) := by
    have h := (Nat.lt_two_pow_self (n := u)).le
    calc 4*u ≤ 2^2 * 2^u := Nat.mul_le_mul_left 4 h
      _ = 2^(2+u) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 4*u*k ≤ n := (Nat.mul_le_mul_right k hbig).trans hn
  have hkn : 2*k ≤ n := (Nat.mul_le_mul_right k (by omega)).trans h4
  have hδ : 1/(u:ℝ) ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) huR
  have hτ' : 1/(u:ℝ)^3 ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (u:ℝ) ≤ (u:ℝ)^3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hb := Sparse.tail_bound K n k (by omega) (by positivity : 0 < 1/(u:ℝ)^3) hτ'
    (entropy_le hu) (by positivity) (by linarith) (by
      intro j hj hjk
      apply avoiding K hu hj
      have h1 : 2^(210*u+1) * j ≤ n := (Nat.mul_le_mul_left _ hjk).trans hn
      have h2 : 2^(210*u+1) * j = 2 * (2^(210*u) * j) := by rw [pow_succ]; ring
      omega)
  have hpow : (k:ℝ) + 1 ≤ (2:ℝ)^(k:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast k.lt_two_pow_self.succ_le
  refine hb.trans ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_)
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h4R : 4*(u:ℝ)*k ≤ n := by exact_mod_cast h4
  have h5 : (k:ℝ) ≤ 1/u * n / 4 := by
    rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    linarith
  have h6 : (k:ℝ) + (k:ℝ)^2 ≤ 1/u * n * k := by nlinarith
  have h7 : 0 ≤ 1/(u:ℝ) * (k:ℝ)^2 := by positivity
  have h8 : 5/(u:ℝ) = 5 * (1/u) := by ring
  rw [h8]
  nlinarith

end CorankExtra.SmallCorank
