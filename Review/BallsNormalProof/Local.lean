module

public import Review.BallsNormalProof.Stirling

@[expose] public section

/-! # Local probabilities of cell counts -/

noncomputable section
namespace BallsNormal
open Finset
open scoped Classical

variable {S : Type} [Fintype S]

/-- The scaled coordinates of the cell counts given by the free counts t. -/
def cc (p : ℝ) (k : ℕ) (w : S → ℝ) (t : Free S → ℝ) (A : Finset S) : ℝ :=
  coord p (full k w t) A / Real.sqrt k

/-- The radius k^(1/8). -/
def rad (k : ℕ) : ℝ := Real.sqrt (Real.sqrt (Real.sqrt k))

lemma rad_pow (k : ℕ) : rad k ^ 4 = Real.sqrt k ∧ rad k ^ 8 = k := by
  have h1 : rad k ^ 2 = Real.sqrt (Real.sqrt k) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : rad k ^ 4 = Real.sqrt k := by
    rw [show rad k ^ 4 = (rad k ^ 2) ^ 2 by ring, h1]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  refine ⟨h2, ?_⟩
  rw [show rad k ^ 8 = (rad k ^ 4) ^ 2 by ring, h2]; exact Real.sq_sqrt (Nat.cast_nonneg _)

lemma rad_one {k : ℕ} (h : 1 ≤ k) : 1 ≤ rad k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast h
  exact Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (Real.one_le_sqrt.2 this))

lemma rad_lim : Filter.Tendsto rad Filter.atTop Filter.atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop))

lemma rad_large (b : ℝ) : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → b ≤ rad k := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (rad_lim.eventually (Filter.eventually_ge_atTop b))
  exact ⟨N + 1, by omega, fun k hk => hN k (by omega)⟩

lemma cc_empty {p : ℝ} {k : ℕ} (w : S → ℝ) (t : Free S → ℝ) : cc p k w t ∅ = Real.sqrt k := by
  unfold cc; rw [coord_empty, full_sum, Real.div_sqrt]

/-- The coordinates of single lines do not depend on t. -/
def edge (p : ℝ) (k : ℕ) (w : S → ℝ) (i : S) : ℝ :=
  (w i * bit p True + (k - w i) * bit p False) / Real.sqrt k

lemma cc_single {p : ℝ} {k : ℕ} (w : S → ℝ) (t : Free S → ℝ) (i : S) : cc p k w t {i} = edge p k w i := by
  unfold cc edge; rw [coord_single, full_line, full_sum]

lemma edge_bound {η p m : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) {k : ℕ} {w : S → ℝ} {i : S}
    (h : |w i - k * p| ≤ m) : |edge p k w i| ≤ 2 / η * m / Real.sqrt k := by
  have q0 : 0 < 1 - p := by linarith
  have pp : 0 < p := by linarith
  have z : p * bit p True + (1 - p) * bit p False = 0 := by
    unfold bit
    simp only [ite_true, ite_false]
    have s1 : Real.sqrt ((1 - p) / p) = Real.sqrt (1 - p) / Real.sqrt p := Real.sqrt_div q0.le p
    have s2 : Real.sqrt (p / (1 - p)) = Real.sqrt p / Real.sqrt (1 - p) := Real.sqrt_div pp.le _
    have a0 : 0 < Real.sqrt p := Real.sqrt_pos.2 pp
    have b0 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.2 q0
    have a1 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt pp.le
    have b1 : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p := Real.mul_self_sqrt q0.le
    rw [s1, s2]
    field_simp
    have a2 : Real.sqrt p ^ 2 = p := by rw [sq, a1]
    have b2 : Real.sqrt (1 - p) ^ 2 = 1 - p := by rw [sq, b1]
    rw [a2, b2]; ring
  have e : w i * bit p True + (k - w i) * bit p False = (w i - k * p) * (bit p True - bit p False) := by
    linear_combination (k : ℝ) * z
  unfold edge
  rw [e, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  rw [abs_mul, mul_comm]
  refine mul_le_mul ?_ h (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ?_
  have := bit_bound η0 p0 p1 True
  have := bit_bound η0 p0 p1 False
  have : 2 / η = 1 / η + 1 / η := by ring
  linarith

/-- The sum over all products that are not empty. -/
lemma cells_near {η p m : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) {k : ℕ} (k1 : 1 ≤ k)
    {w : S → ℝ} (hw : ∀ i, |w i - k * p| ≤ m) {t : Free S → ℝ} {ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (hρ : 2 / η * m / Real.sqrt k ≤ ρ) (h : ∀ A : Free S, |cc p k w t A| ≤ ρ) (x : Finset S) :
    |full k w t x - k * lam p x| ≤ lam p x * Real.sqrt k * (2 ^ Fintype.card S * (ρ * (1 / η) ^ Fintype.card S)) := by
  have pp : 0 < p := by linarith
  have pp1 : p < 1 := by linarith
  have k0 : (0 : ℝ) < k := by exact_mod_cast k1
  have r0 : 0 < Real.sqrt k := Real.sqrt_pos.2 k0
  have rr : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt k0.le
  have co : ∀ A, coord p (full k w t) A = Real.sqrt k * cc p k w t A := by
    intro A; unfold cc; field_simp
  have e : full k w t x - k * lam p x = lam p x * Real.sqrt k * ∑ A ∈ univ.erase ∅, cc p k w t A * chi p A x := by
    rw [inversion pp pp1 (full k w t) x, ← add_sum_erase _ _ (mem_univ (∅ : Finset S)), co, cc_empty]
    simp only [co]
    have : chi p ∅ x = 1 := by simp [chi]
    rw [this, mul_one, rr, mul_add, mul_comm (lam p x) (k : ℝ), add_sub_cancel_left, mul_assoc]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun A _ => by ring
  rw [e, abs_mul, abs_of_pos (mul_pos (lam_pos pp pp1 x) r0)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (lam_pos pp pp1 x) r0).le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _A ∈ univ.erase (∅ : Finset S), ρ * (1 / η) ^ Fintype.card S := by
        refine sum_le_sum fun A hA => ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (chi_bound η0 p0 p1 A x) (abs_nonneg _) ρ0
        by_cases h2 : 2 ≤ #A
        · exact h ⟨A, h2⟩
        · have : #A = 1 := by
            have : #A ≠ 0 := by rw [Ne, card_eq_zero]; exact ne_of_mem_erase hA
            omega
          obtain ⟨i, rfl⟩ := card_eq_one.1 this
          rw [cc_single]; exact (edge_bound η0 p0 p1 (hw i)).trans hρ
    _ = #(univ.erase (∅ : Finset S)) * (ρ * (1 / η) ^ Fintype.card S) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : #(univ.erase (∅ : Finset S)) ≤ 2 ^ Fintype.card S := by
          rw [← Fintype.card_finset]; exact card_le_univ _
        exact_mod_cast this

/-- The logarithm of the product of the factorials is a constant plus half the sum of squares. -/
theorem local_cells (s : ℕ) {η m ε : ℝ} (η0 : 0 < η) (m0 : 0 ≤ m) (hε : 0 < ε) : ∃ k₀ : ℕ,
    ∀ (S : Type) [Fintype S], Fintype.card S = s → ∀ k : ℕ, k₀ ≤ k →
    ∀ p, η ≤ p → p ≤ 1 - η → ∀ w : S → ℝ, (∀ i, |w i - k * p| ≤ m) → ∃ K0 : ℝ,
      ∀ (N : Finset S → ℕ) (t : Free S → ℝ), (∀ x, (N x : ℝ) = full k w t x) →
        (∀ A : Free S, |cc p k w t A| ≤ rad k) →
          |∑ x, Real.log (N x).factorial - (K0 + (∑ A : Free S, cc p k w t A ^ 2) / 2)| ≤ ε := by
  set M : ℝ := 2 ^ s with hM
  have M1 : 1 ≤ M := one_le_pow₀ one_le_two
  obtain ⟨a₀, hfac⟩ := factorial_model (show 0 < ε / (2 * M) by positivity)
  set c : ℝ := M * (1 / η) ^ s with hc
  have c0 : 0 < c := by positivity
  set b : ℝ := η ^ s with hb
  have b0 : 0 < b := by positivity
  obtain ⟨k₀, k1, hk₀⟩ := rad_large (max (max (2 / η * m) (2 * c)) (max (a₀ / b) (2 * M * (4 * c ^ 3 / b ^ 0 + c) / ε)) + 1)
  refine ⟨k₀, fun S _ hs k hk p p0 p1 w hw => ?_⟩
  subst hs
  have hR := hk₀ k hk
  have kk : 1 ≤ k := k1.trans hk
  set R := rad k with hRd
  have R1 : 1 ≤ R := rad_one kk
  have R0 : 0 < R := by linarith
  obtain ⟨R4, R8⟩ := rad_pow k
  rw [← hRd] at R4 R8
  have l1 : 2 / η * m ≤ R := by linarith [(le_max_left _ _).trans (le_max_left _ _) |>.trans (sub_nonneg.1 (by linarith : (0 : ℝ) ≤ (R - 1) - max (max (2 / η * m) (2 * c)) (max (a₀ / b) (2 * M * (4 * c ^ 3 / b ^ 0 + c) / ε))))]
  have l2 : 2 * c ≤ R := by linarith [(le_max_right (2 / η * m) (2 * c)).trans (le_max_left _ _) |>.trans (sub_nonneg.1 (by linarith : (0 : ℝ) ≤ (R - 1) - max (max (2 / η * m) (2 * c)) (max (a₀ / b) (2 * M * (4 * c ^ 3 / b ^ 0 + c) / ε))))]
  have l3 : a₀ / b ≤ R := by linarith [(le_max_left (a₀ / b) (2 * M * (4 * c ^ 3 / b ^ 0 + c) / ε)).trans (le_max_right _ _) |>.trans (sub_nonneg.1 (by linarith : (0 : ℝ) ≤ (R - 1) - max (max (2 / η * m) (2 * c)) (max (a₀ / b) (2 * M * (4 * c ^ 3 / b ^ 0 + c) / ε))))]
  have l4 : 2 * M * (4 * c ^ 3 / b ^ 0 + c) / ε ≤ R := by linarith [(le_max_right (a₀ / b) (2 * M * (4 * c ^ 3 / b ^ 0 + c) / ε)).trans (le_max_right _ _) |>.trans (sub_nonneg.1 (by linarith : (0 : ℝ) ≤ (R - 1) - max (max (2 / η * m) (2 * c)) (max (a₀ / b) (2 * M * (4 * c ^ 3 / b ^ 0 + c) / ε))))]
  rw [pow_zero, div_one] at l4
  have pp : 0 < p := by linarith
  have pp1 : p < 1 := by linarith
  have k0 : (0 : ℝ) < k := by exact_mod_cast kk
  set a : Finset S → ℝ := fun x => k * lam p x with ha
  have L0 : ∀ x : Finset S, 0 < lam p x := fun x => lam_pos pp pp1 x
  have a0 : ∀ x, 0 < a x := fun x => mul_pos k0 (L0 x)
  refine ⟨k * Real.log k + ∑ i, (w i * Real.log p + (k - w i) * Real.log (1 - p)) - k +
    ∑ x, Real.log (2 * Real.pi * a x) / 2 + (∑ i, edge p k w i ^ 2) / 2, fun N t hN ht => ?_⟩
  -- the deviations
  set u : Finset S → ℝ := fun x => N x - a x with hu
  have hub : ∀ x, |u x| ≤ a x * (c / R ^ 3) := by
    intro x
    have h := cells_near η0 p0 p1 kk hw (t := t) (ρ := R) R0.le (by
      rw [← R4, div_le_iff₀ (by positivity)]
      calc _ ≤ R * 1 := by linarith
        _ ≤ R * R ^ 4 := by gcongr; exact one_le_pow₀ R1) ht x
    simp only [hu, ha]
    rw [hN x]
    refine h.trans (le_of_eq ?_)
    rw [← R4, ← R8, hc, hM]; field_simp
  have R3 : R ≤ R ^ 3 := le_self_pow₀ R1 (by norm_num)
  have model_err : ∀ x, |Real.log (N x).factorial - model (a x) (u x)| ≤ ε / M := by
    intro x
    have h1 : c / R ^ 3 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    have h2 : |u x| ≤ a x / 2 := (hub x).trans (by have := a0 x; nlinarith)
    have h3 : a₀ ≤ a x := by
      have : a₀ ≤ R * b := by rwa [div_le_iff₀ b0] at l3
      refine this.trans ?_
      simp only [ha]
      refine mul_le_mul ?_ (lam_ge η0 p0 p1 x) b0.le k0.le
      rw [← R8]; exact le_self_pow₀ R1 (by norm_num)
    have h4 := hfac (a x) (u x) (N x) h3 (a0 x) h2 (by simp only [hu]; ring)
    refine h4.trans ?_
    have ax := a0 x
    have ax1 : a x ≤ R ^ 8 := by
      simp only [ha]; rw [R8]; exact mul_le_of_le_one_right k0.le (lam_le pp pp1 x)
    have e1 : 4 * |u x| ^ 3 / a x ^ 2 ≤ 4 * c ^ 3 / R := by
      calc 4 * |u x| ^ 3 / a x ^ 2 ≤ 4 * (a x * (c / R ^ 3)) ^ 3 / a x ^ 2 := by gcongr; exact hub x
        _ = 4 * c ^ 3 / R ^ 9 * a x := by field_simp
        _ ≤ 4 * c ^ 3 / R ^ 9 * R ^ 8 := by gcongr
        _ = _ := by field_simp
    have e2 : |u x| / a x ≤ c / R := by
      rw [div_le_iff₀ ax]
      calc _ ≤ a x * (c / R ^ 3) := hub x
        _ ≤ a x * (c / R) := by gcongr
        _ = _ := mul_comm _ _
    have e3 : 4 * c ^ 3 / R + c / R ≤ ε / (2 * M) := by
      rw [← add_div, div_le_div_iff₀ R0 (by positivity)]
      rw [div_le_iff₀ hε] at l4; linarith
    have e4 : ε / M = ε / (2 * M) + ε / (2 * M) := by field_simp; ring
    rw [e4]; linarith
  -- the sum of the models
  have total : ∑ x, model (a x) (u x) = k * Real.log k +
      ∑ i, (w i * Real.log p + (k - w i) * Real.log (1 - p)) - k +
      ∑ x, Real.log (2 * Real.pi * a x) / 2 + (∑ i, edge p k w i ^ 2) / 2 +
        (∑ A : Free S, cc p k w t A ^ 2) / 2 := by
    have s1 : ∑ x, (N x : ℝ) * Real.log (a x) = k * Real.log k +
        ∑ i, (w i * Real.log p + (k - w i) * Real.log (1 - p)) := by
      have e : ∀ x, Real.log (a x) = Real.log k + ∑ i, if i ∈ x then Real.log p else Real.log (1 - p) := by
        intro x
        simp only [ha]
        rw [Real.log_mul k0.ne' (L0 x).ne']
        congr 1
        unfold lam
        rw [Real.log_prod (fun i _ => by split_ifs <;> linarith)]
        exact sum_congr rfl fun i _ => by split_ifs <;> rfl
      simp only [e, mul_add, sum_add_distrib, hN]
      rw [← sum_mul, full_sum]
      congr 1
      simp only [mul_sum]
      rw [sum_comm]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h1 := full_line k w t i
      have h2 := full_sum k w t
      calc _ = (∑ x, if i ∈ x then full k w t x else 0) * Real.log p +
            (∑ x, full k w t x - ∑ x, if i ∈ x then full k w t x else 0) * Real.log (1 - p) := by
            rw [← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
            exact sum_congr rfl fun x _ => by split_ifs <;> ring
        _ = _ := by rw [h1, h2]
    have s2 : ∑ x, a x = k := by simp only [ha]; rw [← mul_sum, lam_sum, mul_one]
    have s3 : ∑ x, u x ^ 2 / (2 * a x) = ((∑ i, edge p k w i ^ 2) + ∑ A : Free S, cc p k w t A ^ 2) / 2 := by
      have r0 : 0 < Real.sqrt k := Real.sqrt_pos.2 k0
      have rr : Real.sqrt k ^ 2 = k := Real.sq_sqrt k0.le
      have h1 : ∑ x, full k w t x ^ 2 / lam p x = k * ∑ A, cc p k w t A ^ 2 := by
        rw [parseval pp pp1, mul_sum]
        refine sum_congr rfl fun A _ => ?_
        unfold cc; rw [div_pow, rr]; field_simp
      rw [split_cells (fun A => cc p k w t A ^ 2)] at h1
      simp only [cc_empty, cc_single, rr] at h1
      have h2 : ∀ x, u x ^ 2 / (2 * a x) = (full k w t x ^ 2 / lam p x) / (2 * k) - full k w t x + k * lam p x / 2 := by
        intro x
        have := (L0 x).ne'
        simp only [hu, ha, hN]
        field_simp; ring
      simp only [h2]
      rw [sum_add_distrib, sum_sub_distrib, ← sum_div, h1, full_sum, ← sum_div, ← mul_sum, lam_sum]
      field_simp; ring
    have e : ∀ x, model (a x) (u x) = (N x : ℝ) * Real.log (a x) - a x + Real.log (2 * Real.pi * a x) / 2 +
        u x ^ 2 / (2 * a x) := by
      intro x; unfold model
      have : a x + u x = N x := by simp only [hu]; ring
      rw [this]
    simp only [e]
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, s1, s2, s3]; ring
  rw [← total, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _x : Finset S, ε / M := sum_le_sum fun x _ => model_err x
    _ = ε := by
      rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]; push_cast
      rw [← hM]; field_simp

end BallsNormal
