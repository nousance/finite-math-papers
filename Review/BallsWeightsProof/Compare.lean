module

public import Review.BallsWeightsProof.Expose

@[expose] public section

/-! The probability of U and V against the product of the integrals and the probability of V. -/

noncomputable section
namespace BallsWeights
open Finset BallsBalance
open scoped Classical
open BallsRect (A Q card_A card_Q sum_A)

variable {r n : ℕ}

theorem In_le_one {L : Finset (Fin r → ℕ)} (n : ℕ) : In L n ≤ 1 := by
  unfold In
  have p : 0 < (2 * Real.pi) ^ r := by positivity
  rw [inv_mul_le_iff₀ p, mul_one]
  have vol : MeasureTheory.volume.real (cube r) = (2 * Real.pi) ^ r := by
    rw [cube, MeasureTheory.measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
    simp only [sub_neg_eq_add]
    rw [prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]; ring
  have h : ‖∫ θ in cube r, ‖phi L θ‖ ^ n‖ ≤ 1 * MeasureTheory.volume.real (cube r) :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const cube_compact.measure_lt_top fun θ _ => by
      rw [norm_pow, norm_norm]; exact pow_le_one₀ (norm_nonneg _) (phi_le_one L θ)
  rw [one_mul, vol] at h
  exact (le_abs_self _).trans h

theorem small_A : ∀ x ∈ A r, ∀ a, x a ≤ 1 := by
  intro x hx a
  rcases (mem_A _).mp hx with rfl | ⟨b, rfl⟩
  · simp
  · by_cases h : a = b
    · subst h; simp
    · simp [h]
theorem small_Q : ∀ x ∈ Q r, ∀ a, x a ≤ 1 := by
  intro x hx a; rcases (mem_Q _).mp hx a with h | h <;> omega

set_option maxHeartbeats 3000000 in
theorem compare_one (hr : 1 ≤ r) {S T : Finset (Fin r → ℕ)} (o : (S = A r ∧ T = Q r) ∨ (S = Q r ∧ T = A r)) :
    ∃ C s : ℝ, 0 ≤ C ∧ 0 < s ∧ s < 1 ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (σ τ : Fin n → ℤ), (∀ i, σ i = 1 ∨ σ i = -1) →
      (∀ i, τ i = 1 ∨ τ i = -1) → ∀ H M : Finset (Fin n × Fin n), M ⊆ H → Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) →
      Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) → (∀ e ∈ H, e.1 ∈ M.image Prod.fst ∨ e.2 ∈ M.image Prod.snd) →
      ((∑ i, σ i : ℤ) : ℝ) ^ 2 ≤ 4 * (#M : ℝ) ^ 2 → ((∑ i, τ i : ℤ) : ℝ) ^ 2 ≤ 4 * (#M : ℝ) ^ 2 →
      |(#(fits S T H σ τ) : ℝ) - In S n * In T n * #(good S T H)| ≤
        C * (In S n * In T n) * ((#S : ℝ) * #T) ^ n * s ^ #M / n ∧
      (#(good S T H) : ℝ) ≤ ((#S : ℝ) * #T) ^ n * (s ^ #M * s ^ #M) := by
  have gS : Good S := by rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [good_A r, good_Q r]
  have gT : Good T := by rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [good_Q r, good_A r]
  have sS : ∀ x ∈ S, ∀ a, x a ≤ 1 := by rcases o with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [small_A, small_Q]
  have sT : ∀ x ∈ T, ∀ a, x a ≤ 1 := by rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [small_Q, small_A]
  have bad : ∃ x ∈ S, ∃ y ∈ T, x ⬝ᵥ y ≠ 0 :=
    ⟨_, gS.unit ⟨0, hr⟩, _, gT.unit ⟨0, hr⟩, by simp⟩
  have s1 : 1 ≤ #S := card_pos.mpr ⟨_, gS.zero⟩
  have t1 : 1 ≤ #T := card_pos.mpr ⟨_, gT.zero⟩
  set K : ℕ := #S * #T with hK
  have K2 : 2 ≤ K := by
    have : 2 ≤ #S := by
      have : ({0, Pi.single (⟨0, hr⟩ : Fin r) 1} : Finset (Fin r → ℕ)) ⊆ S := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact gS.zero
        · rw [mem_singleton.mp hx]; exact gS.unit _
      have h := card_le_card this
      rwa [card_pair (fun h => by have := congrFun h ⟨0, hr⟩; simp at this)] at h
    calc 2 ≤ #S * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ t1
  have K2' : (2 : ℝ) ≤ K := by exact_mod_cast K2
  have hSK : #S ≤ K := Nat.le_mul_of_pos_right _ t1
  have hTK : #T ≤ K := Nat.le_mul_of_pos_left _ s1
  set q : ℝ := 1 - 1 / K with hq
  have q0 : 0 < q := by rw [hq, sub_pos, div_lt_one (by linarith)]; linarith
  have q1 : q < 1 := by linarith [show 0 < 1 / (K : ℝ) by positivity]
  set s := √q with hs
  have s0 : 0 < s := Real.sqrt_pos.mpr q0
  have s1' : s < 1 := by rw [hs, Real.sqrt_lt' one_pos]; simpa using q1
  have qs : ∀ k : ℕ, q ^ k = s ^ k * s ^ k := fun k => by rw [← mul_pow, hs, Real.mul_self_sqrt q0.le]
  obtain ⟨C₁, C10, h₁⟩ := side gS sS
  obtain ⟨C₂, C20, h₂⟩ := side gT sT
  obtain ⟨c₁, c10, l₁⟩ := gS.lower
  obtain ⟨c₂, c20, l₂⟩ := gT.lower
  set k := r + 2
  obtain ⟨D, D0, hD⟩ := poly_bound k q0 q1
  obtain ⟨D', D0', hD'⟩ := poly_bound k s0 s1'
  set E₁ := (C₁ * C₂ + C₂) * 5 * D + (C₁ * C₂ + C₁) * 5 * D with hE₁
  set E := E₁ + 2 ^ k * D / (c₁ * c₂) with hE
  have E10 : 0 ≤ E₁ := by positivity
  have E0 : 0 ≤ E := by positivity
  refine ⟨E * D', s, by positivity, s0, s1', fun n hn σ τ hσ hτ H M sub i1 i2 cover b1 b2 => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set R := M.image Prod.fst with hR
  set Cc := M.image Prod.snd with hCc
  set m := #M with hm
  have cR : #R = m := card_image_of_injOn i1
  have cC : #Cc = m := card_image_of_injOn i2
  have mn : m ≤ n := by rw [← cR]; simpa using card_le_univ R
  have I10 : 0 < In S n := lt_of_lt_of_le (by positivity) (l₁ n hn)
  have I20 : 0 < In T n := lt_of_lt_of_le (by positivity) (l₂ n hn)
  set J := In S n * In T n with hJ
  have J0 : 0 < J := mul_pos I10 I20
  have J1 : J ≤ 1 := mul_le_one₀ (In_le_one n) I20.le (In_le_one n)
  have J2 : c₁ * c₂ ≤ J * (n : ℝ) ^ r := by
    have h := mul_le_mul (l₁ n hn) (l₂ n hn) (by positivity) I10.le
    have e : c₁ * (√(n : ℝ))⁻¹ ^ r * (c₂ * (√(n : ℝ))⁻¹ ^ r) = c₁ * c₂ / (n : ℝ) ^ r := by
      have : (√(n : ℝ))⁻¹ ^ r * (√(n : ℝ))⁻¹ ^ r = ((n : ℝ) ^ r)⁻¹ := by
        rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt n0.le, inv_pow]
      calc _ = c₁ * c₂ * ((√(n : ℝ))⁻¹ ^ r * (√(n : ℝ))⁻¹ ^ r) := by ring
        _ = _ := by rw [this, div_eq_mul_inv]
    rw [e, div_le_iff₀ (by positivity)] at h; exact h
  -- the two exact sums
  have ex1 : (#(fits S T H σ τ) : ℝ) = ∑ e ∈ inner S T H R Cc,
      (#(zeros (rowList S H R Cc e) σ) : ℝ) * #(zeros (colList T H R Cc e) τ) := by
    have h := expose S T H R Cc cover (fun x => ∀ a, ∑ i, σ i * (x i a : ℤ) = 0) (fun y => ∀ a, ∑ i, τ i * (y i a : ℤ) = 0)
    have e : fits S T H σ τ = {p ∈ good S T H | (∀ a, ∑ i, σ i * (p.1 i a : ℤ) = 0) ∧ ∀ a, ∑ i, τ i * (p.2 i a : ℤ) = 0} := by
      ext p; simp only [fits, good, mem_filter]; tauto
    have h' : #(fits S T H σ τ) = ∑ e ∈ inner S T H R Cc,
        #(zeros (rowList S H R Cc e) σ) * #(zeros (colList T H R Cc e) τ) := by
      rw [e]; unfold zeros; convert h
    rw [h']; push_cast; rfl
  have ex2 : (#(good S T H) : ℝ) = ∑ e ∈ inner S T H R Cc,
      (∏ i, (#(rowList S H R Cc e i) : ℝ)) * ∏ j, (#(colList T H R Cc e j) : ℝ) := by
    have h := expose S T H R Cc cover (fun _ => True) (fun _ => True)
    simp only [and_self, filter_true, Fintype.card_piFinset] at h
    rw [h]; push_cast; rfl
  -- lists
  have subR : ∀ e ∈ inner S T H R Cc, ∀ i, rowList S H R Cc e i ⊆ S := by
    intro e he i
    have e1 := (mem_product.mp (mem_filter.mp he).1).1
    rw [exposed, Fintype.mem_piFinset] at e1
    unfold rowList; split_ifs with h
    · have := e1 i; rw [if_pos h] at this; exact singleton_subset_iff.mpr this
    · exact filter_subset _ _
  have subC : ∀ e ∈ inner S T H R Cc, ∀ i, colList T H R Cc e i ⊆ T := by
    intro e he i
    have e1 := (mem_product.mp (mem_filter.mp he).1).2
    rw [exposed, Fintype.mem_piFinset] at e1
    unfold colList; split_ifs with h
    · have := e1 i; rw [if_pos h] at this; exact singleton_subset_iff.mpr this
    · exact filter_subset _ _
  have inn : (#(inner S T H R Cc) : ℝ) ≤ (K : ℝ) ^ m * q ^ m := inner_card bad sub hK (by omega)
  have Kp : (#S : ℝ) ^ (n - m) * (#T : ℝ) ^ (n - m) = (K : ℝ) ^ (n - m) := by rw [← mul_pow, hK]; push_cast; rfl
  have m1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  -- bounds for one exposure
  have prodb : ∀ e ∈ inner S T H R Cc, ∃ l : ℕ,
      (#{i | rowList S H R Cc e i ≠ S} ≤ m + l) ∧ (#{i | colList T H R Cc e i ≠ T} ≤ m + l) ∧
      (∏ i, (#(rowList S H R Cc e i) : ℝ)) * ∏ j, (#(colList T H R Cc e j) : ℝ) ≤ (K : ℝ) ^ (n - m) * q ^ l := by
    intro e he
    have p1 := list_prod (S := S) (R := R) (rowList S H R Cc e) (subR e he)
      (fun i hi => by unfold rowList; rw [if_pos hi, card_singleton]) (K := K) (by omega) s1 hSK
    have p2 := list_prod (S := T) (R := Cc) (colList T H R Cc e) (subC e he)
      (fun i hi => by unfold colList; rw [if_pos hi, card_singleton]) (K := K) (by omega) t1 hTK
    rw [cR] at p1; rw [cC] at p2
    set lx := #{i | i ∉ R ∧ rowList S H R Cc e i ≠ S}
    set ly := #{i | i ∉ Cc ∧ colList T H R Cc e i ≠ T}
    refine ⟨lx + ly, ?_, ?_, ?_⟩
    · have : ({i | rowList S H R Cc e i ≠ S} : Finset (Fin n)) ⊆ R ∪ ({i | i ∉ R ∧ rowList S H R Cc e i ≠ S} : Finset (Fin n)) := by
        intro i hi; by_cases h : i ∈ R
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, (mem_filter.mp hi).2⟩)
      have := (card_le_card this).trans (card_union_le _ _); rw [cR] at this; omega
    · have : ({i | colList T H R Cc e i ≠ T} : Finset (Fin n)) ⊆ Cc ∪ ({i | i ∉ Cc ∧ colList T H R Cc e i ≠ T} : Finset (Fin n)) := by
        intro i hi; by_cases h : i ∈ Cc
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, (mem_filter.mp hi).2⟩)
      have := (card_le_card this).trans (card_union_le _ _); rw [cC] at this; omega
    · refine (mul_le_mul p1 p2 (prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [← Kp, pow_add]; ring
  have each : ∀ e ∈ inner S T H R Cc,
      |(#(zeros (rowList S H R Cc e) σ) : ℝ) * #(zeros (colList T H R Cc e) τ) -
        J * ((∏ i, (#(rowList S H R Cc e i) : ℝ)) * ∏ j, (#(colList T H R Cc e j) : ℝ))| ≤
        E * J * (K : ℝ) ^ (n - m) * ((m : ℝ) + 1) ^ k / n := by
    intro e he
    obtain ⟨l, ax, ay, pp⟩ := prodb e he
    set u : ℝ := (#(zeros (rowList S H R Cc e) σ) : ℝ)
    set v : ℝ := (#(zeros (colList T H R Cc e) τ) : ℝ)
    set p := ∏ i, (#(rowList S H R Cc e i) : ℝ)
    set p' := ∏ j, (#(colList T H R Cc e j) : ℝ)
    have p0 : 0 ≤ p := prod_nonneg fun _ _ => Nat.cast_nonneg _
    have p0' : 0 ≤ p' := prod_nonneg fun _ _ => Nat.cast_nonneg _
    have u0 : 0 ≤ u := Nat.cast_nonneg _
    have v0 : 0 ≤ v := Nat.cast_nonneg _
    have l1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
    have ql : q ^ l * ((l : ℝ) + 1) ^ k ≤ D := hD l
    have mk1 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ k := pow_le_pow_right₀ m1 (by omega)
    have lk1 : ((l : ℝ) + 1) ^ 2 ≤ ((l : ℝ) + 1) ^ k := pow_le_pow_right₀ l1 (by omega)
    by_cases c : 2 * #{i | rowList S H R Cc e i ≠ S} ≤ n ∧ 2 * #{i | colList T H R Cc e i ≠ T} ≤ n
    · obtain ⟨u1, u2⟩ := h₁ n hn σ hσ _ (subR e he) c.1
      obtain ⟨v1, v2⟩ := h₂ n hn τ hτ _ (subC e he) c.2
      set w := ((m : ℝ) + 1) ^ 2 * ((l : ℝ) + 1) ^ 2 with hw
      have ml : ((m : ℝ) + l) ^ 2 ≤ w := by
        rw [hw, ← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 2
        nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) l, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) l)]
      have mw : (m : ℝ) ^ 2 ≤ w := by
        refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2) ml; linarith [Nat.cast_nonneg (α := ℝ) l]
      have tb : ∀ (a : ℕ) (x : ℝ), a ≤ m + l → x ≤ 4 * (m : ℝ) ^ 2 → x + (a : ℝ) ^ 2 ≤ 5 * w := by
        intro a x ha hx
        have : (a : ℝ) ≤ (m : ℝ) + l := by exact_mod_cast ha
        have := pow_le_pow_left₀ (Nat.cast_nonneg a) this 2
        linarith
      have tx := tb _ _ ax b1
      have ty := tb _ _ ay b2
      have w0 : 0 ≤ w := by positivity
      have u2' : |u - In S n * p| ≤ C₁ * (In S n * p) * (5 * w) / n := u2.trans (by gcongr)
      have v2' : |v - In T n * p'| ≤ C₂ * (In T n * p') * (5 * w) / n := v2.trans (by gcongr)
      have split : u * v - J * (p * p') = (u - In S n * p) * v + In S n * p * (v - In T n * p') := by rw [hJ]; ring
      have pw : p * p' * w ≤ (K : ℝ) ^ (n - m) * (D * ((m : ℝ) + 1) ^ k) := by
        calc p * p' * w ≤ (K : ℝ) ^ (n - m) * q ^ l * w := mul_le_mul_of_nonneg_right pp w0
          _ ≤ (K : ℝ) ^ (n - m) * q ^ l * (((m : ℝ) + 1) ^ k * ((l : ℝ) + 1) ^ k) := by rw [hw]; gcongr
          _ = (K : ℝ) ^ (n - m) * (q ^ l * ((l : ℝ) + 1) ^ k * ((m : ℝ) + 1) ^ k) := by ring
          _ ≤ _ := by gcongr
      rw [split]
      calc _ ≤ |u - In S n * p| * v + In S n * p * |v - In T n * p'| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg v0, abs_of_nonneg (by positivity : 0 ≤ In S n * p)]
        _ ≤ C₁ * (In S n * p) * (5 * w) / n * (C₂ * (In T n * p')) + In S n * p * (C₂ * (In T n * p') * (5 * w) / n) := by
            gcongr
        _ = (C₁ * C₂ + C₂) * 5 * J * (p * p' * w) / n := by rw [hJ]; ring
        _ ≤ (C₁ * C₂ + C₂) * 5 * J * ((K : ℝ) ^ (n - m) * (D * ((m : ℝ) + 1) ^ k)) / n := by gcongr
        _ = (C₁ * C₂ + C₂) * 5 * D * (J * (K : ℝ) ^ (n - m) * ((m : ℝ) + 1) ^ k / n) := by ring
        _ ≤ E * (J * (K : ℝ) ^ (n - m) * ((m : ℝ) + 1) ^ k / n) := by
            gcongr
            rw [hE, hE₁]
            have : 0 ≤ (C₁ * C₂ + C₁) * 5 * D + 2 ^ k * D / (c₁ * c₂) := by positivity
            linarith
        _ = _ := by ring
    · have nl : n ≤ 2 * (m + l) := by
        rw [not_and_or, not_le, not_le] at c; rcases c with c | c <;> omega
      have up : u ≤ p := by
        have : (#(zeros (rowList S H R Cc e) σ) : ℝ) ≤ #(Fintype.piFinset (rowList S H R Cc e)) := by
          exact_mod_cast card_filter_le _ _
        rwa [Fintype.card_piFinset, Nat.cast_prod] at this
      have vp : v ≤ p' := by
        have : (#(zeros (colList T H R Cc e) τ) : ℝ) ≤ #(Fintype.piFinset (colList T H R Cc e)) := by
          exact_mod_cast card_filter_le _ _
        rwa [Fintype.card_piFinset, Nat.cast_prod] at this
      have a1 : |u * v - J * (p * p')| ≤ p * p' := by
        have h1 : u * v ≤ p * p' := mul_le_mul up vp v0 p0
        have h2 : J * (p * p') ≤ p * p' := mul_le_of_le_one_left (by positivity) J1
        have h3 : 0 ≤ J * (p * p') := by positivity
        have h4 : 0 ≤ u * v := by positivity
        rw [abs_le]; constructor <;> linarith
      have nk : (n : ℝ) ^ (r + 1) ≤ 2 ^ k * (((m : ℝ) + 1) ^ k * ((l : ℝ) + 1) ^ k) := by
        have h1 : (n : ℝ) ≤ 2 * (((m : ℝ) + 1) * ((l : ℝ) + 1)) := by
          have : (n : ℝ) ≤ 2 * ((m : ℝ) + l) := by exact_mod_cast nl
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) l)]
        have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        calc (n : ℝ) ^ (r + 1) ≤ (n : ℝ) ^ k := pow_le_pow_right₀ n1 (by omega)
          _ ≤ (2 * (((m : ℝ) + 1) * ((l : ℝ) + 1))) ^ k := pow_le_pow_left₀ n0.le h1 k
          _ = _ := by rw [mul_pow, mul_pow]
      have a2 : q ^ l * (c₁ * c₂) * n ≤ 2 ^ k * D * (J * ((m : ℝ) + 1) ^ k) := by
        calc q ^ l * (c₁ * c₂) * n ≤ q ^ l * (J * (n : ℝ) ^ r) * n := by gcongr
          _ = q ^ l * J * (n : ℝ) ^ (r + 1) := by ring
          _ ≤ q ^ l * J * (2 ^ k * (((m : ℝ) + 1) ^ k * ((l : ℝ) + 1) ^ k)) := by gcongr
          _ = 2 ^ k * (q ^ l * ((l : ℝ) + 1) ^ k) * (J * ((m : ℝ) + 1) ^ k) := by ring
          _ ≤ _ := by gcongr
      have a3 : q ^ l ≤ 2 ^ k * D / (c₁ * c₂) * (J * ((m : ℝ) + 1) ^ k) / n := by
        rw [le_div_iff₀ n0, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      calc _ ≤ p * p' := a1
        _ ≤ (K : ℝ) ^ (n - m) * q ^ l := pp
        _ ≤ (K : ℝ) ^ (n - m) * (2 ^ k * D / (c₁ * c₂) * (J * ((m : ℝ) + 1) ^ k) / n) := by gcongr
        _ = 2 ^ k * D / (c₁ * c₂) * (J * (K : ℝ) ^ (n - m) * ((m : ℝ) + 1) ^ k / n) := by ring
        _ ≤ E * (J * (K : ℝ) ^ (n - m) * ((m : ℝ) + 1) ^ k / n) := by gcongr; rw [hE]; linarith
        _ = _ := by ring
  have KS : (#S : ℝ) * #T = K := by rw [hK]; push_cast; rfl
  have Kn : (K : ℝ) ^ m * (K : ℝ) ^ (n - m) = (K : ℝ) ^ n := by rw [← pow_add, Nat.add_sub_cancel' mn]
  rw [KS]
  constructor
  · rw [ex1, ex2, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul]
    calc _ ≤ (K : ℝ) ^ m * q ^ m * (E * J * (K : ℝ) ^ (n - m) * ((m : ℝ) + 1) ^ k / n) := by gcongr
      _ = E * J * ((K : ℝ) ^ m * (K : ℝ) ^ (n - m)) * (s ^ m * (s ^ m * ((m : ℝ) + 1) ^ k)) / n := by rw [qs]; ring
      _ ≤ E * J * ((K : ℝ) ^ m * (K : ℝ) ^ (n - m)) * (s ^ m * D') / n := by gcongr; exact hD' m
      _ = _ := by rw [Kn]; ring
  · rw [ex2]
    have : ∀ e ∈ inner S T H R Cc, (∏ i, (#(rowList S H R Cc e i) : ℝ)) * ∏ j, (#(colList T H R Cc e j) : ℝ) ≤ (K : ℝ) ^ (n - m) := by
      intro e he
      obtain ⟨l, -, -, pp⟩ := prodb e he
      exact pp.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ q0.le q1.le))
    refine (sum_le_card_nsmul _ _ _ this).trans ?_
    rw [nsmul_eq_mul, ← qs, ← Kn]
    calc _ ≤ (K : ℝ) ^ m * q ^ m * (K : ℝ) ^ (n - m) := by gcongr
      _ = _ := by ring

end BallsWeights
