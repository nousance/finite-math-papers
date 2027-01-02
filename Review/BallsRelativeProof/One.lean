module

public import Review.BallsLeadersProof.Center
public import Review.BallsLeadersProof.Tables
public import Review.BallsLeadersProof.Same

@[expose] public section

/-! The estimate of Theorem 3.1 relative to P(H). The first half of the proof repeats the exposure of
`compare_one`. -/

noncomputable section
namespace BallsRelative
open Finset BallsWeights BallsBalance
open scoped Classical
open BallsRect (A Q card_A card_Q sum_A)

variable {r n : ℕ}

/-- Zero letters at the ends of the matching satisfy every edge. -/
theorem good_many {S T : Finset (Fin r → ℕ)} (zS : 0 ∈ S) (zT : 0 ∈ T) {H : Finset (Fin n × Fin n)} {R C : Finset (Fin n)}
    (cover : ∀ e ∈ H, e.1 ∈ R ∨ e.2 ∈ C) : (#S : ℝ) ^ (n - #R) * (#T : ℝ) ^ (n - #C) ≤ #(good S T H) := by
  rw [← held_card S R, ← held_card T C]
  rw [← Nat.cast_mul, ← card_product]
  have : Fintype.piFinset (held R S) ×ˢ Fintype.piFinset (held C T) ⊆ good S T H := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    rw [Fintype.mem_piFinset] at h1 h2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Fintype.mem_piFinset.mpr fun i => ?_⟩, fun e he => ?_⟩
    · have := h1 i; unfold held at this; split_ifs at this
      · rw [mem_singleton.mp this]; exact zS
      · exact this
    · have := h2 i; unfold held at this; split_ifs at this
      · rw [mem_singleton.mp this]; exact zT
      · exact this
    · rcases cover e he with c | c
      · have := h1 e.1; rw [held, if_pos c, mem_singleton] at this; rw [this, zero_dotProduct]
      · have := h2 e.2; rw [held, if_pos c, mem_singleton] at this; rw [this, dotProduct_zero]
  exact_mod_cast card_le_card this

set_option maxHeartbeats 3000000 in
theorem relative_one (hr : 1 ≤ r) {S T : Finset (Fin r → ℕ)} (o : (S = A r ∧ T = Q r) ∨ (S = Q r ∧ T = A r)) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (σ τ : Fin n → ℤ), (∀ i, σ i = 1 ∨ σ i = -1) →
      (∀ i, τ i = 1 ∨ τ i = -1) → ∀ H M : Finset (Fin n × Fin n), M ⊆ H → Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) →
      Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) → (∀ e ∈ H, e.1 ∈ M.image Prod.fst ∨ e.2 ∈ M.image Prod.snd) →
      ((∑ i, σ i : ℤ) : ℝ) ^ 2 ≤ 4 * (#M : ℝ) ^ 2 → ((∑ i, τ i : ℤ) : ℝ) ^ 2 ≤ 4 * (#M : ℝ) ^ 2 →
      1 ≤ #M → (#M : ℝ) ≤ δ * n →
      |(#(fits S T H σ τ) : ℝ) - In S n * In T n * #(good S T H)| ≤
        C * (In S n * In T n) * #(good S T H) * ((#M : ℝ) ^ 2 / n) := by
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
  obtain ⟨D, D0, hD⟩ := poly_bound 2 s0 s1'
  obtain ⟨D', D0', hD'⟩ := poly_bound (r + 1) s0 s1'
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (K : ℝ) * s ^ a ≤ 1 := by
    obtain ⟨a, h⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / K by positivity) s1'
    exact ⟨a, by rw [lt_div_iff₀ (by positivity)] at h; linarith⟩
  set A₀ := (C₁ * C₂ + C₂) * 5 * (1 + a) ^ 2 with hA₀
  set B₀ := (C₁ * C₂ + C₂) * 5 * (4 * D) + 4 ^ (r + 1) * D' / (c₁ * c₂) with hB₀
  have A00 : 0 ≤ A₀ := by positivity
  have B00 : 0 ≤ B₀ := by positivity
  refine ⟨A₀ + B₀, 1 / (4 * a + 4), by positivity, by positivity, fun n hn σ τ hσ hτ H M sub i1 i2 cover b1 b2 mpos mδ => ?_⟩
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
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast mpos
  have K0 : (0 : ℝ) < K := by linarith
  have mδ' : (4 * a + 4) * m ≤ n := by
    have h : (m : ℝ) * (4 * a + 4) ≤ n := by rw [← le_div_iff₀ (by positivity)]; rw [one_div_mul_eq_div] at mδ; exact mδ
    have h' : m * (4 * a + 4) ≤ n := by exact_mod_cast h
    rwa [mul_comm]
  set Z := (K : ℝ) ^ (n - m) with hZ
  have Z0 : 0 < Z := by positivity
  have tiny : ∀ l : ℕ, a * m < l → (K : ℝ) ^ m * s ^ l ≤ 1 := fun l hl => by
    calc (K : ℝ) ^ m * s ^ l ≤ (K : ℝ) ^ m * s ^ (a * m) := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one s0.le s1'.le hl.le
      _ = ((K : ℝ) * s ^ a) ^ m := by rw [mul_pow, pow_mul]
      _ ≤ 1 := pow_le_one₀ (by positivity) ha
  have each : ∀ e ∈ inner S T H R Cc,
      |(#(zeros (rowList S H R Cc e) σ) : ℝ) * #(zeros (colList T H R Cc e) τ) -
        J * ((∏ i, (#(rowList S H R Cc e i) : ℝ)) * ∏ j, (#(colList T H R Cc e j) : ℝ))| ≤
        J * ((m : ℝ) ^ 2 / n) * (A₀ * ((∏ i, (#(rowList S H R Cc e i) : ℝ)) * ∏ j, (#(colList T H R Cc e j) : ℝ)) + B₀ * (Z / (K : ℝ) ^ m)) := by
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
    have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have Km : (0 : ℝ) < (K : ℝ) ^ m := by positivity
    have tl : a * m < l → p * p' ≤ s ^ l * (Z / (K : ℝ) ^ m) := fun hl => by
      refine pp.trans ?_
      have := tiny l hl
      rw [qs, mul_div_assoc', le_div_iff₀ Km]
      calc Z * (s ^ l * s ^ l) * (K : ℝ) ^ m = (s ^ l * Z) * ((K : ℝ) ^ m * s ^ l) := by ring
        _ ≤ (s ^ l * Z) * 1 := by gcongr
        _ = _ := mul_one _
    by_cases c : 2 * #{i | rowList S H R Cc e i ≠ S} ≤ n ∧ 2 * #{i | colList T H R Cc e i ≠ T} ≤ n
    · obtain ⟨u1, u2⟩ := h₁ n hn σ hσ _ (subR e he) c.1
      obtain ⟨v1, v2⟩ := h₂ n hn τ hτ _ (subC e he) c.2
      set w := ((m : ℝ) + l) ^ 2 with hw
      have mw : (m : ℝ) ^ 2 ≤ w := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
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
      have pw : p * p' * w ≤ (m : ℝ) ^ 2 * ((1 + a) ^ 2 * (p * p') + 4 * D * (Z / (K : ℝ) ^ m)) := by
        by_cases hl : a * m < l
        · have g := tl hl
          have x1 : w ≤ 4 * (m : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2 := by
            rw [hw, show 4 * (m : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2 = (2 * m * ((l : ℝ) + 1)) ^ 2 by ring]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            nlinarith
          calc p * p' * w ≤ (s ^ l * (Z / (K : ℝ) ^ m)) * (4 * (m : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2) := by gcongr
            _ = (m : ℝ) ^ 2 * (4 * (s ^ l * ((l : ℝ) + 1) ^ 2) * (Z / (K : ℝ) ^ m)) := by ring
            _ ≤ (m : ℝ) ^ 2 * (4 * D * (Z / (K : ℝ) ^ m)) := by gcongr; exact hD l
            _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
        · have hl : (l : ℝ) ≤ a * m := by exact_mod_cast not_lt.mp hl
          have x1 : w ≤ ((1 + a) * m) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          calc p * p' * w ≤ p * p' * ((1 + a) * m) ^ 2 := by gcongr
            _ = (m : ℝ) ^ 2 * ((1 + a) ^ 2 * (p * p')) := by ring
            _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
      rw [split]
      calc _ ≤ |u - In S n * p| * v + In S n * p * |v - In T n * p'| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg v0, abs_of_nonneg (by positivity : 0 ≤ In S n * p)]
        _ ≤ C₁ * (In S n * p) * (5 * w) / n * (C₂ * (In T n * p')) + In S n * p * (C₂ * (In T n * p') * (5 * w) / n) := by
            gcongr
        _ = (C₁ * C₂ + C₂) * 5 * J * (p * p' * w) / n := by rw [hJ]; ring
        _ ≤ (C₁ * C₂ + C₂) * 5 * J * ((m : ℝ) ^ 2 * ((1 + a) ^ 2 * (p * p') + 4 * D * (Z / (K : ℝ) ^ m))) / n := by gcongr
        _ = J * ((m : ℝ) ^ 2 / n) * (A₀ * (p * p') + (C₁ * C₂ + C₂) * 5 * (4 * D) * (Z / (K : ℝ) ^ m)) := by rw [hA₀]; ring
        _ ≤ _ := by
            gcongr
            rw [hB₀]; exact le_add_of_nonneg_right (by positivity)
    · have nl : n ≤ 2 * (m + l) := by
        rw [not_and_or, not_le, not_le] at c; rcases c with c | c <;> omega
      have nl4 : n ≤ 4 * l := by
        have : 4 * m ≤ n := le_trans (Nat.mul_le_mul_right m (by omega)) mδ'
        omega
      have hl : a * m < l := by
        by_contra hc; push Not at hc
        have : (4 * a + 4) * m = 4 * (a * m) + 4 * m := by ring
        omega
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
      have a3 : s ^ l ≤ 4 ^ (r + 1) * D' / (c₁ * c₂) * J / n := by
        rw [le_div_iff₀ n0, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have n4 : (n : ℝ) ≤ 4 * ((l : ℝ) + 1) := by
          have : (n : ℝ) ≤ 4 * l := by exact_mod_cast nl4
          linarith
        calc s ^ l * n * (c₁ * c₂) ≤ s ^ l * n * (J * (n : ℝ) ^ r) := by gcongr
          _ = s ^ l * J * (n : ℝ) ^ (r + 1) := by ring
          _ ≤ s ^ l * J * (4 * ((l : ℝ) + 1)) ^ (r + 1) := by gcongr
          _ = 4 ^ (r + 1) * (s ^ l * ((l : ℝ) + 1) ^ (r + 1)) * J := by rw [mul_pow]; ring
          _ ≤ _ := by gcongr; exact hD' l
      have m2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ mr
      calc _ ≤ p * p' := a1
        _ ≤ s ^ l * (Z / (K : ℝ) ^ m) := tl hl
        _ ≤ 4 ^ (r + 1) * D' / (c₁ * c₂) * J / n * (Z / (K : ℝ) ^ m) := by gcongr
        _ ≤ (m : ℝ) ^ 2 * (4 ^ (r + 1) * D' / (c₁ * c₂) * J / n * (Z / (K : ℝ) ^ m)) := le_mul_of_one_le_left (by positivity) m2
        _ = J * ((m : ℝ) ^ 2 / n) * (4 ^ (r + 1) * D' / (c₁ * c₂) * (Z / (K : ℝ) ^ m)) := by ring
        _ ≤ J * ((m : ℝ) ^ 2 / n) * (B₀ * (Z / (K : ℝ) ^ m)) := by
            gcongr
            rw [hB₀]; exact le_add_of_nonneg_left (by positivity)
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  have many : Z ≤ #(good S T H) := by
    have h := good_many (S := S) (T := T) gS.zero gT.zero cover
    rw [cR, cC, Kp] at h; exact h
  rw [ex1]
  conv_lhs => rw [ex2]
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← ex2, sum_const, nsmul_eq_mul]
  have cnt : (#(inner S T H R Cc) : ℝ) * (B₀ * (Z / (K : ℝ) ^ m)) ≤ B₀ * #(good S T H) := by
    have : (#(inner S T H R Cc) : ℝ) ≤ (K : ℝ) ^ m := inn.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ q0.le q1.le))
    calc _ ≤ (K : ℝ) ^ m * (B₀ * (Z / (K : ℝ) ^ m)) := by gcongr
      _ = B₀ * Z := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ J * ((m : ℝ) ^ 2 / n) * (A₀ * #(good S T H) + B₀ * #(good S T H)) := by gcongr
    _ = _ := by ring

end BallsRelative
