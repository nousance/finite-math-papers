module

public import Review.ExpansionSuppProof.Optimal
public import Review.ExpansionSuppProof.Counting

@[expose] public section

/-! # Sampling rules which keep the witnesses above a threshold -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Filter Topology Real Core Correction Window

theorem Rate.upper {f : ℕ → ℝ} {b ε : ℝ} (h : Rate f b) (hp : ∀ᶠ n in atTop, 0 ≤ f n)
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, f n ≤ (b+ε)^n := by
  filter_upwards [h.eventually (gt_mem_nhds (by linarith : b < b+ε)), hp, eventually_gt_atTop 0]
    with n h1 h2 h3
  have h4 := pow_le_pow_left₀ (Real.rpow_nonneg h2 _) h1.le n
  rwa [one_div, Real.rpow_inv_natCast_pow h2 (by omega)] at h4

theorem Rate.lower {f : ℕ → ℝ} {b ε : ℝ} (h : Rate f b) (hp : ∀ᶠ n in atTop, 0 ≤ f n)
    (hε : 0 < ε) (hb : ε < b) : ∀ᶠ n : ℕ in atTop, (b-ε)^n ≤ f n := by
  filter_upwards [h.eventually (lt_mem_nhds (by linarith : b-ε < b)), hp, eventually_gt_atTop 0]
    with n h1 h2 h3
  have h4 := pow_le_pow_left₀ (by linarith) h1.le n
  rwa [one_div, Real.rpow_inv_natCast_pow h2 (by omega)] at h4

namespace S

open scoped Classical

variable {m n d j : ℕ}

/-- The normalized fair mass of a witness. -/
def norm (w : Witness m n) : ℝ :=
  match w with
  | .inl H => beta H
  | .inr H => beta H

/-- The witnesses above the threshold θ. -/
def kept (d m n : ℕ) (θ : ℝ) : Set (Witness m n) := {w ∈ full d m n | θ < norm w}

/-- The values of β in the table of cores with at most d equations. -/
def values (d : ℕ) : Set ℝ :=
  {b | b = 1 ∨ (1 ≤ d ∧ (b = 3/4 ∨ b = 5/8 ∨ b = 35/64)) ∨ (2 ≤ d ∧ b = 9/16) ∨
    ∃ l, 3 ≤ l ∧ l ≤ d+1 ∧ b = 1/2 + 1/2^l}

theorem circuit_mass : (Row.circuit 0).mass = 3/4 ∧ (Row.circuit 1).mass = 5/8 ∧
    (Row.circuit 2).mass = 35/64 := by
  refine ⟨?_, ?_, ?_⟩
  · change ((Nat.choose (2 * (0 + 2)) (0 + 2) : ℕ) : ℝ) / 2 ^ (2 * (0 + 2) - 1) = 3/4
    rw [show Nat.choose (2 * (0 + 2)) (0 + 2) = 6 by decide]
    norm_num
  · change ((Nat.choose (2 * (1 + 2)) (1 + 2) : ℕ) : ℝ) / 2 ^ (2 * (1 + 2) - 1) = 5/8
    rw [show Nat.choose (2 * (1 + 2)) (1 + 2) = 20 by decide]
    norm_num
  · change ((Nat.choose (2 * (2 + 2)) (2 + 2) : ℕ) : ℝ) / 2 ^ (2 * (2 + 2) - 1) = 35/64
    rw [show Nat.choose (2 * (2 + 2)) (2 + 2) = 70 by decide]
    norm_num

theorem mem_values {b : ℝ} : b ∈ values d ↔ ∃ R : Row, R.rank ≤ d ∧ R.mass = b := by
  obtain ⟨c0, c1, c2⟩ := circuit_mass
  constructor
  · rintro (rfl | ⟨h, rfl | rfl | rfl⟩ | ⟨h, rfl⟩ | ⟨l, h1, h2, rfl⟩)
    · exact ⟨.empty, Nat.zero_le _, rfl⟩
    · exact ⟨.circuit 0, h, c0⟩
    · exact ⟨.circuit 1, h, c1⟩
    · exact ⟨.circuit 2, h, c2⟩
    · exact ⟨.apart, h, rfl⟩
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact ⟨.pairs t, by change t + 2 ≤ d; omega, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    cases R with
    | empty => exact Or.inl rfl
    | circuit h =>
      refine Or.inr (Or.inl ⟨hR, ?_⟩)
      fin_cases h
      · exact Or.inl c0
      · exact Or.inr (Or.inl c1)
      · exact Or.inr (Or.inr c2)
    | apart => exact Or.inr (Or.inr (Or.inl ⟨hR, rfl⟩))
    | meeting => exact Or.inr (Or.inr (Or.inl ⟨hR, rfl⟩))
    | pairs t =>
      change t + 2 ≤ d at hR
      exact Or.inr (Or.inr (Or.inr ⟨t + 3, by omega, by omega, rfl⟩))

theorem values_finite (d : ℕ) : (values d).Finite := by
  refine ((rows d).image Row.mass).finite_toSet.subset fun b hb => ?_
  obtain ⟨R, h, rfl⟩ := mem_values.mp hb
  exact mem_coe.mpr (mem_image_of_mem _ (mem_rows.mpr h))

theorem values_le_one {b : ℝ} (hb : b ∈ values d) : b ≤ 1 := by
  rcases hb with rfl | ⟨-, rfl | rfl | rfl⟩ | ⟨-, rfl⟩ | ⟨l, h, -, rfl⟩
  · exact le_rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have : (1:ℝ) / 2 ^ l ≤ 1 / 2 ^ 1 :=
      one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
    norm_num at this ⊢
    linarith

/-- The candidates for the next value below the threshold. -/
def below (d : ℕ) (θ : ℝ) : Set ℝ := {1/2} ∪ {b ∈ values d | b ≤ θ}

theorem exists_next (d : ℕ) (θ : ℝ) : ∃ γ, IsGreatest (below d θ) γ := by
  have hf : (below d θ).Finite := (Set.finite_singleton _).union ((values_finite d).sep _)
  obtain ⟨γ, h1, h2⟩ := Set.exists_max_image _ id hf ⟨1/2, Or.inl rfl⟩
  exact ⟨γ, h1, h2⟩

theorem strict_value {V : Core.Space m} (hV : V ∈ strict m d) : 2^d * fair V ∈ values d := by
  obtain ⟨R, h1, -, -, h4⟩ := listed_row hV
  exact mem_values.mpr ⟨R, h1, h4.symm⟩

/-- The omitted part of the main sum. -/
def omitted (d j n : ℕ) (θ ρ δ : ℝ) : ℝ :=
  c j * ∑ V ∈ (strict (n-j) d).filter (fun V => 2^d * fair V ≤ θ), power n ρ δ V

theorem beta_listed {H : Plane m} (h : H ∈ planes m d) : beta H = 2^d * fair (perp H) := by
  have := (mem_planes.mp h).1
  rw [beta, this, fair_eq]

theorem sum_omitted (hn : 1 ≤ n) {ρ δ : ℝ} (θ : ℝ) :
    ∑ w ∈ list d (n-j) n, (if θ < norm w then 0 else weight ρ δ w) = omitted d j n θ ρ δ := by
  have key (m k : ℕ) : ∑ H ∈ planes m d, (if θ < beta H then 0 else mass ρ δ H ^ k) =
      ∑ V ∈ (strict m d).filter (fun V => 2^d * fair V ≤ θ), power k ρ δ V := by
    rw [sum_filter, ← sum_planes]
    refine sum_congr rfl fun H hH => ?_
    rw [beta_listed hH, power_eq]
    by_cases h : θ < 2^d * fair (perp H)
    · rw [ite_eq_left h, ite_eq_right (not_le.mpr h)]
    · rw [ite_eq_right h, ite_eq_left (not_lt.mp h)]
  rw [sum_list]
  change (∑ H ∈ planes (n-j) d, (if θ < beta H then 0 else mass ρ δ H ^ n)) +
    (if n-j = n then ∑ H ∈ planes n d, (if θ < beta H then 0 else mass ρ δ H ^ (n-j)) else 0) = _
  rw [key, omitted, c]
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left (Nat.sub_zero n), ite_eq_left rfl, two_mul]
    exact congrArg _ (key n n)
  · rw [ite_eq_right (by omega), ite_eq_right hj, add_zero, one_mul]

/-- For any part of the list, the missed matrices exceed the remainder with the omitted
witnesses added by at most the overlap. -/
theorem excess_list (hn : 1 ≤ n) {ρ δ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2)
    (point : Bool) (θ : ℝ) :
    let M := pr ρ δ (target point d (n-j) n ∩ (union (kept d (n-j) n θ))ᶜ)
    let f := remainder point d j n ρ δ + omitted d j n θ ρ δ
    0 ≤ M - f ∧ M - f ≤ overlap d j n ρ δ := by
  intro M f
  let L := (list d (n-j) n).filter fun w => θ < norm w
  have hL : (L : Set (Witness (n-j) n)) = kept d (n-j) n θ := by
    ext w
    rw [mem_coe, mem_filter, ← mem_coe, coe_list]
    rfl
  have key : ∀ x : Draw (n-j) n,
      let N := number (L : Set (Witness (n-j) n)) x
      let a : ℝ := (if x ∈ target point d (n-j) n ∩ (union (kept d (n-j) n θ))ᶜ then 1 else 0) -
        ((if x ∈ target point d (n-j) n then 1 else 0) - N)
      0 ≤ a ∧ a ≤ (if x ∈ target false (d+1) (n-j) n then 1 else 0) +
        ((number (full d (n-j) n) x).choose 2 : ℝ) := by
    intro x
    dsimp only
    have hz := number_zero L x
    rw [hL] at hz ⊢
    have hNN : number (kept d (n-j) n θ) x ≤ number (full d (n-j) n) x := by
      rw [← hL, ← coe_list, number_eq, number_eq]
      exact sum_le_sum_of_subset (filter_subset _ _)
    have hch : ((number (kept d (n-j) n θ) x).choose 2 : ℝ) ≤
        ((number (full d (n-j) n) x).choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 hNN
    by_cases hu : x ∈ union (kept d (n-j) n θ)
    · have hr := rank_of_union (d := d) (x := x) (by
        obtain ⟨w, hw, hx⟩ := hu
        exact ⟨w, hw.1, hx⟩)
      have hN : 1 ≤ number (kept d (n-j) n θ) x := by
        by_contra h
        exact hz.mp (by omega) hu
      generalize number (kept d (n-j) n θ) x = N at hN hch
      have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hq : (N:ℝ) - 1 ≤ (N.choose 2 : ℝ) := by
        rw [Nat.cast_choose_two]
        rcases Nat.lt_or_ge N 2 with h | h
        · obtain rfl : N = 1 := by omega
          norm_num
        · have : (2:ℝ) ≤ N := by exact_mod_cast h
          nlinarith
      have hc : (0:ℝ) ≤ N.choose 2 := Nat.cast_nonneg _
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, hu, not_true, and_false, ite_false]
      by_cases ht : x ∈ target point d (n-j) n
      · rw [ite_eq_left ht]
        constructor
        · linarith
        · split <;> linarith
      · rw [ite_eq_right ht]
        have hx : x ∈ target false (d+1) (n-j) n := by
          cases point with
          | false => exact absurd hr ht
          | true =>
            have : (real x).rank + d ≠ n-j := ht
            change (real x).rank + (d+1) ≤ n-j
            omega
        rw [ite_eq_left hx]
        constructor <;> linarith
    · rw [hz.mpr hu]
      have : x ∈ (union (kept d (n-j) n θ))ᶜ := hu
      have hc : (0:ℝ) ≤ ((number (full d (n-j) n) x).choose 2 : ℝ) := Nat.cast_nonneg _
      simp only [Set.mem_inter_iff, this, and_true, Nat.cast_zero, sub_zero, sub_self, le_refl,
        true_and]
      split <;> linarith
  have hl := law_nonneg (m := n-j) (n := n) h0 h1 hδ
  have hsum : terms d j n ρ δ - omitted d j n θ ρ δ =
      ∑ x : Draw (n-j) n, law ρ δ x * (number (L : Set (Witness (n-j) n)) x : ℝ) := by
    rw [sum_law _ L fun _ => rfl, ← mean_eq hn, ← coe_list, sum_law _ _ fun _ => rfl,
      ← sum_omitted hn, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    split
    · rw [sub_zero]
    · rw [sub_self]
  have he : M - f = ∑ x : Draw (n-j) n, law ρ δ x *
      ((if x ∈ target point d (n-j) n ∩ (union (kept d (n-j) n θ))ᶜ then 1 else 0) -
        ((if x ∈ target point d (n-j) n then 1 else 0) -
          number (L : Set (Witness (n-j) n)) x)) := by
    have h1 : f = pr ρ δ (target point d (n-j) n) - (terms d j n ρ δ - omitted d j n θ ρ δ) := by
      change remainder point d j n ρ δ + _ = _
      rw [remainder]
      ring
    rw [h1, hsum]
    change pr _ _ _ - _ = _
    rw [pr, pr]
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
    exact congrArg₂ _ (sum_congr rfl fun x _ => by congr) rfl
  have ho : overlap d j n ρ δ = ∑ x : Draw (n-j) n, law ρ δ x *
      ((if x ∈ target false (d+1) (n-j) n then 1 else 0) +
        ((number (full d (n-j) n) x).choose 2 : ℝ)) := by
    rw [overlap, pr]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
  rw [he, ho]
  exact ⟨sum_nonneg fun x _ => mul_nonneg (hl x) (key x).1,
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (key x).2 (hl x)⟩

/-- One space of a given type has the exponential rate of its fair mass. -/
theorem one_lower (S : ℕ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a)
    {ρ δ : ℕ → ℝ} (R : Regime ρ δ) : ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} (V : Core.Space m),
      (active V).card ≤ S → fair V = a → (a-ε)^n ≤ power n (ρ n) (δ n) V := by
  have hb := Bias.bound_pos S
  have hη : 0 < ε / a / Bias.bound S := by positivity
  have hs : ∀ᶠ n in atTop, ρ n + δ n ^ 2 ≤ ε / a / Bias.bound S := by
    filter_upwards [R.small (half_pos hη), R.small (lt_min one_pos (half_pos hη))] with n h1 h2
    have h3 : δ n ^ 2 ≤ |δ n| := by
      rw [← sq_abs, pow_two]
      exact mul_le_of_le_one_left (abs_nonneg _) (h2.2.le.trans (min_le_left _ _))
    linarith [h1.1, h1.2]
  filter_upwards [hs] with n hn m V hV hf
  obtain ⟨p0, p1, p2⟩ := R.prob n
  have h1 := Bias.ratio_near_one hV (by rw [hf]; exact ha) p0 p1 (p2.trans (by norm_num))
  have h2 : Bias.bound S * (ρ n + δ n ^ 2) ≤ ε / a := by
    rwa [le_div_iff₀ hb, mul_comm] at hn
  have h3 := (abs_le.mp (h1.trans h2)).1
  rw [hf] at h3
  refine pow_le_pow_left₀ (by linarith) ?_ n
  have h4 : 1 - ε / a ≤ actual (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n)) V / a := by linarith
  rw [le_div_iff₀ ha] at h4
  calc a - ε = (1 - ε / a) * a := by field_simp
    _ ≤ _ := h4

theorem omitted_nonneg {ρ δ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hδ : |δ| ≤ 1/2) (θ : ℝ) :
    0 ≤ omitted d j n θ ρ δ :=
  mul_nonneg (by unfold c; split <;> norm_num)
    (sum_nonneg fun _ _ => power_nonneg h0 h1 hδ _ _)

theorem omitted_upper {θ γ ε : ℝ} (hγ : IsGreatest (below d θ) γ) (hε : 0 < ε) {ρ δ : ℕ → ℝ}
    (R : Regime ρ δ) : ∀ᶠ n : ℕ in atTop,
      omitted d j n θ (ρ n) (δ n) ≤ 2 * (γ / 2^d + ε)^n := by
  have h12 : (1/2:ℝ) ≤ γ := hγ.2 (Or.inl rfl)
  have hB : 0 < γ / 2^d := by positivity
  obtain ⟨T, hT⟩ := R.bias
  obtain ⟨w, hw, h⟩ := family_rate (2*d+6) hB hε T
  filter_upwards [h, R.zero.eventually (ge_mem_nhds hw)] with n hn hwn
  have h1 := hn (ρ n) (δ n) (R.prob n).1 hwn (hT n) (Nat.sub_le n j)
    ((strict (n-j) d).filter fun V => 2^d * fair V ≤ θ) fun V hV => by
      obtain ⟨hV, hle⟩ := mem_filter.mp hV
      refine ⟨closed_of_sign (mem_strict.mp hV).1, strict_active_le hV, ?_⟩
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hγ.2 (Or.inr ⟨strict_value hV, hle⟩)
  have h2 : 0 ≤ (γ / 2^d + ε)^n := by positivity
  unfold omitted c
  split <;> linarith

theorem omitted_lower {θ γ ε : ℝ} (hγ : γ ∈ values d) (hθ : γ ≤ θ) (h12 : 1/2 ≤ γ)
    (hε : 0 < ε) (hε' : ε < γ / 2^d) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) : ∀ᶠ n : ℕ in atTop,
      (γ / 2^d - ε)^n ≤ omitted d j n θ (ρ n) (δ n) := by
  obtain ⟨Q, hQ, hm⟩ := mem_values.mp hγ
  have ha : 0 < γ / 2^d := by positivity
  filter_upwards [one_lower (2*d+6) ha hε hε' R, eventually_ge_atTop (2*d+6+j)] with n hn hn1
  obtain ⟨V, hV, hf, hc⟩ := row_occurs (m := n-j) Q hQ (by have := Q.size_le; omega)
  rw [hm] at hf
  have hf' : fair V = γ / 2^d := by rw [← hf, mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨p0, p1, p2⟩ := R.prob n
  refine (hn V (strict_active_le hV) hf').trans ?_
  have h1 : power n (ρ n) (δ n) V ≤ ∑ V ∈ (strict (n-j) d).filter (fun V => 2^d * fair V ≤ θ),
      power n (ρ n) (δ n) V :=
    single_le_sum (fun U _ => power_nonneg p0 p1 p2 n U)
      (mem_filter.mpr ⟨hV, by rw [hf]; exact hθ⟩)
  have h2 := sum_nonneg fun U (_ : U ∈ (strict (n-j) d).filter fun V => 2^d * fair V ≤ θ) =>
    power_nonneg p0 p1 p2 n U
  unfold omitted c
  split <;> linarith

/-- The remainder with the omitted witnesses added. -/
theorem omitted_rate (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) (point : Bool)
    {θ γ : ℝ} (hγ : IsGreatest (below d θ) γ) :
    (∀ᶠ n in atTop, 0 < remainder point d j n (ρ n) (δ n) + omitted d j n θ (ρ n) (δ n)) ∧
    Rate (fun n => remainder point d j n (ρ n) (δ n) + omitted d j n θ (ρ n) (δ n))
      (γ / 2^d) := by
  obtain ⟨hpos, -, -, hratio, hrate⟩ := sign hd hj R point
  have h12 : (1/2:ℝ) ≤ γ := hγ.2 (Or.inl rfl)
  have hB : 0 < γ / 2^d := by positivity
  have hb : (1/2:ℝ)^(d+1) ≤ γ / 2^d := by
    rw [pow_succ, one_div_pow, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right h12 (by positivity)
  have hrpos := eventually_pos hpos hratio
  let f := fun n => remainder point d j n (ρ n) (δ n) + omitted d j n θ (ρ n) (δ n)
  have hO (n) : 0 ≤ omitted d j n θ (ρ n) (δ n) :=
    omitted_nonneg (R.prob n).1 (R.prob n).2.1 (R.prob n).2.2 θ
  have hfpos : ∀ᶠ n in atTop, 0 < f n := by
    filter_upwards [hrpos] with n hn
    exact add_pos_of_pos_of_nonneg hn (hO n)
  have hf : Rate f (γ / 2^d) := by
    refine rate_of_bounds hB (hfpos.mono fun _ h => h.le) (fun ε hε => ?_) (fun ε hε hε' => ?_)
    · filter_upwards [hrate.upper (hrpos.mono fun _ h => h.le) (half_pos hε),
        omitted_upper (j := j) hγ (half_pos hε) R,
        Square.eventually_poly_mul_pow (by positivity : 0 ≤ γ / 2^d + ε/2)
          (by linarith : γ / 2^d + ε/2 < γ / 2^d + ε) 3 0] with n h1 h2 h3
      have h4 : ((1/2:ℝ)^(d+1) + ε/2)^n ≤ (γ / 2^d + ε/2)^n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
      rw [pow_zero, mul_one] at h3
      change _ + _ ≤ _
      linarith
    · rcases hγ.1 with h | ⟨h, hθ⟩
      · have he : γ / 2^d = (1/2:ℝ)^(d+1) := by
          rw [Set.mem_singleton_iff.mp h, pow_succ, one_div_pow]
          ring
        rw [he] at hε' ⊢
        filter_upwards [hrate.lower (hrpos.mono fun _ h => h.le) hε hε'] with n hn
        exact hn.trans (le_add_of_nonneg_right (hO n))
      · filter_upwards [omitted_lower (j := j) h hθ h12 hε hε' R, hrpos] with n h1 h2
        exact h1.trans (le_add_of_nonneg_left h2.le)
  exact ⟨hfpos, hf⟩

/-- The probability of missing every witness above the threshold. -/
theorem missed_rate (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) (point : Bool)
    {θ γ : ℝ} (hγ : IsGreatest (below d θ) γ) :
    (∀ᶠ n in atTop, 0 < pr (ρ n) (δ n)
      (target point d (n-j) n ∩ (union (kept d (n-j) n θ))ᶜ)) ∧
    Rate (fun n => pr (ρ n) (δ n) (target point d (n-j) n ∩ (union (kept d (n-j) n θ))ᶜ))
      (γ / 2^d) := by
  obtain ⟨hpos, hZ, -, hratio, -⟩ := sign hd hj R point
  have hrpos := eventually_pos hpos hratio
  obtain ⟨hfpos, hf⟩ := omitted_rate hd hj R point hγ
  let f := fun n => remainder point d j n (ρ n) (δ n) + omitted d j n θ (ρ n) (δ n)
  have hO (n) : 0 ≤ omitted d j n θ (ρ n) (δ n) :=
    omitted_nonneg (R.prob n).1 (R.prob n).2.1 (R.prob n).2.2 θ
  have hsmall : Tendsto (fun n => overlap d j n (ρ n) (δ n) / f n) atTop (𝓝 0) := by
    have h1 := ratio_of hpos hZ hratio
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hfpos, eventually_ge_atTop 1] with n hn hn1
      have h2 := excess_list (d := d) (j := j) hn1 (R.prob n).1 (R.prob n).2.1 (R.prob n).2.2
        point θ
      exact div_nonneg (h2.1.trans h2.2) hn.le
    · filter_upwards [hrpos, eventually_ge_atTop 1] with n hn hn1
      have h2 := excess_list (d := d) (j := j) hn1 (R.prob n).1 (R.prob n).2.1 (R.prob n).2.2
        point θ
      exact div_le_div_of_nonneg_left (h2.1.trans h2.2) hn (le_add_of_nonneg_right (hO n))
  have hone : Tendsto (fun n => pr (ρ n) (δ n)
      (target point d (n-j) n ∩ (union (kept d (n-j) n θ))ᶜ) / f n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 + overlap d j n (ρ n) (δ n) / f n) atTop (𝓝 1) := by
      simpa using hsmall.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [hfpos, eventually_ge_atTop 1] with n hn hn1
      have h2 := (excess_list (d := d) (j := j) hn1 (R.prob n).1 (R.prob n).2.1 (R.prob n).2.2
        point θ).1
      rw [le_div_iff₀ hn, one_mul]
      exact sub_nonneg.mp h2
    · filter_upwards [hfpos, eventually_ge_atTop 1] with n hn hn1
      have h2 := (excess_list (d := d) (j := j) hn1 (R.prob n).1 (R.prob n).2.1 (R.prob n).2.2
        point θ).2
      rw [div_le_iff₀ hn, add_mul, one_mul, div_mul_cancel₀ _ hn.ne']
      exact sub_le_iff_le_add'.mp h2
  exact ⟨eventually_pos hfpos hone, hf.of_ratio hfpos hone⟩

/-- The planes above a threshold. -/
def above (m d : ℕ) (θ : ℝ) : Set (Plane m) := {H | finrank ℝ H = d ∧ θ < beta H}

theorem sum_above {θ : ℝ} (hθ : 1/2 ≤ θ) (ρ δ : ℝ) :
    (if j = 0 then 2 else 1) * ∑ᶠ H ∈ above (n-j) d θ, mass ρ δ H ^ n =
      terms d j n ρ δ - omitted d j n θ ρ δ := by
  have hs : above (n-j) d θ = ((planes (n-j) d).filter fun H => θ < beta H :
      Finset (Plane (n-j))) := by
    ext H
    rw [mem_coe, mem_filter, mem_planes]
    exact ⟨fun h => ⟨⟨h.1, hθ.trans_lt h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have h1 : ∑ H ∈ (planes (n-j) d).filter (fun H => θ < beta H), mass ρ δ H ^ n =
      ∑ V ∈ (strict (n-j) d).filter (fun V => ¬ 2^d * fair V ≤ θ), power n ρ δ V := by
    rw [sum_filter, sum_filter, ← sum_planes]
    refine sum_congr rfl fun H hH => ?_
    rw [beta_listed hH, power_eq]
    exact if_congr not_le.symm rfl rfl
  rw [hs, finsum_mem_coe_finset, h1, terms_eq, omitted, strictTerms,
    ← sum_filter_add_sum_filter_not (strict (n-j) d) fun V => 2^d * fair V ≤ θ]
  change c j * _ = _
  ring

/-- The reduction theorem: the sum over the spaces above any threshold. -/
theorem reduction (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) (point : Bool)
    {θ : ℝ} (hθ : 1/2 ≤ θ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      |pr (ρ n) (δ n) (target point d (n-j) n) - (if j = 0 then 2 else 1) *
        ∑ᶠ H ∈ above (n-j) d θ, mass (ρ n) (δ n) H ^ n| ^ (1/(n:ℝ)) ≤ (1/2)^d * θ + ε := by
  obtain ⟨γ, hγ⟩ := exists_next d θ
  obtain ⟨hp, hf⟩ := omitted_rate hd hj R point hγ
  have hle : γ ≤ θ := by
    rcases hγ.1 with h | h
    · rw [Set.mem_singleton_iff.mp h]
      exact hθ
    · exact h.2
  have hb : γ / 2^d < (1/2)^d * θ + ε := by
    rw [one_div_pow, div_eq_inv_mul, one_div]
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ((2:ℝ)^d)⁻¹)
    linarith
  filter_upwards [hf.eventually (gt_mem_nhds hb), hp] with n h1 h2
  rw [sum_above hθ, show pr (ρ n) (δ n) (target point d (n-j) n) -
    (terms d j n (ρ n) (δ n) - omitted d j n θ (ρ n) (δ n)) =
      remainder point d j n (ρ n) (δ n) + omitted d j n θ (ρ n) (δ n) by rw [remainder]; ring,
    abs_of_pos h2]
  exact h1.le

theorem norm_le_one {w : Witness m n} (hw : w ∈ full d m n) : norm w ≤ 1 := by
  cases w with
  | inl H =>
    have h : H ∈ planes m d := mem_planes.mpr hw
    change beta H ≤ 1
    rw [beta_listed h]
    exact values_le_one (strict_value (mem_listed.mp hw))
  | inr H =>
    have h : H ∈ planes n d := mem_planes.mpr (show m = n ∧ H ∈ listed n d from hw).2
    change beta H ≤ 1
    rw [beta_listed h]
    exact values_le_one (strict_value (mem_listed.mp (show m = n ∧ H ∈ listed n d from hw).2))

/-- The target itself has the rate of one signed copy system. -/
theorem target_rate (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) (point : Bool) :
    (∀ᶠ n in atTop, 0 < pr (ρ n) (δ n) (target point d (n-j) n)) ∧
    Rate (fun n => pr (ρ n) (δ n) (target point d (n-j) n)) (1 / 2^d) := by
  have hγ : IsGreatest (below d 1) 1 := by
    refine ⟨Or.inr ⟨Or.inl rfl, le_rfl⟩, ?_⟩
    rintro b (h | h)
    · rw [Set.mem_singleton_iff.mp h]
      norm_num
    · exact h.2
  have h := missed_rate hd hj R point hγ
  have he (n : ℕ) : target point d (n-j) n ∩ (union (kept d (n-j) n 1))ᶜ =
      target point d (n-j) n := by
    refine Set.inter_eq_left.mpr fun x _ => ?_
    rintro ⟨w, hw, -⟩
    exact absurd hw.2 (not_lt.mpr (norm_le_one hw.1))
  simpa only [he] using h

/-- Theorem E, the rate for a threshold list. -/
theorem threshold (hd : 1 ≤ d) (hj : 2 ≤ d+j) {ρ δ : ℕ → ℝ} (R : Regime ρ δ) (point : Bool)
    {θ : ℝ} (hθ : θ < 1) :
    ∃ γ, IsGreatest (below d θ) γ ∧
      Rate (fun n => pr (ρ n) (δ n)
        (target point d (n-j) n ∩ (union (kept d (n-j) n θ))ᶜ)) ((1/2)^d * γ) ∧
      Rate (fun n => sInf {r | ∃ Q : Draw (n-j) n → ℝ, IsLaw Q ∧
        (∀ x ∉ union (kept d (n-j) n θ), Q x = 0) ∧
          r = tv (given (ρ n) (δ n) (target point d (n-j) n)) Q}) γ := by
  obtain ⟨γ, hγ⟩ := exists_next d θ
  obtain ⟨hp, hM⟩ := missed_rate hd hj R point hγ
  obtain ⟨hp', hF⟩ := target_rate hd hj R point
  refine ⟨γ, hγ, ?_, ?_⟩
  · rwa [one_div_pow, one_div, inv_mul_eq_div]
  have h : Rate (fun n => pr (ρ n) (δ n)
      (target point d (n-j) n ∩ (union (kept d (n-j) n θ))ᶜ) /
        pr (ρ n) (δ n) (target point d (n-j) n)) γ := by
    have h1 := hM.div hF (by positivity)
    rw [div_div_div_cancel_right₀ (by positivity), div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hp, hp'] with n h2 h3
    exact (Real.div_rpow h2.le h3.le _).symm
  refine h.congr' ?_
  filter_upwards [optimal hd hj R point, eventually_ge_atTop (2*d+6+j)] with n hn hn1
  have hne : (kept d (n-j) n θ).Nonempty := by
    obtain ⟨V, hV, hf, -⟩ := row_occurs (m := n-j) (d := d) .empty (Nat.zero_le _)
      (by change 0 + 2 * (d - 0) ≤ _; omega)
    have hL : perp V ∈ listed (n-j) d := mem_listed.mpr (by rwa [perp_perp])
    refine ⟨.inl (perp V), hL, ?_⟩
    change θ < beta (perp V)
    rw [beta_listed (mem_planes.mpr hL), perp_perp, hf]
    exact hθ
  have h4 := (hn.2 (kept d (n-j) n θ) (fun w hw => hw.1) hne).2.2.2
  rw [h4.csInf_eq]

/-- The table lists exactly the normalized masses which occur. -/
theorem occurring (d : ℕ) :
    {b | ∃ (m : ℕ) (H : Plane m), H ∈ listed m d ∧ beta H = b} = values d := by
  ext b
  constructor
  · rintro ⟨m, H, hH, rfl⟩
    rw [beta_listed (mem_planes.mpr hH)]
    exact strict_value (mem_listed.mp hH)
  · intro hb
    obtain ⟨Q, hQ, rfl⟩ := mem_values.mp hb
    obtain ⟨V, hV, hf, -⟩ := row_occurs (d := d) Q hQ le_rfl
    have hL : perp V ∈ listed _ d := mem_listed.mpr (by rwa [perp_perp])
    exact ⟨_, perp V, hL, by rw [beta_listed (mem_planes.mpr hL), perp_perp, hf]⟩

end S
end FiniteMath.Boundary.Expansion.Supp
end
