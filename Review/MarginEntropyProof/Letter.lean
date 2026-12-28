module

public import FiniteMath.Corank.Bilinear

@[expose] public section

/-! # One coordinate with weighted letters

Paper 8, Section 11.1, "One coordinate". The bound is explicit: no compactness. -/

noncomputable section
namespace MarginEntropy
open Finset

variable {α : Type*} [Fintype α]

/-- Hölder with a square root of the weight, which survives at a point mass. -/
lemma holder_sum {w π : α → ℝ} (w0 : ∀ a, 0 ≤ w a) (π0 : ∀ a, 0 ≤ π a)
    (π1 : ∑ a, π a = 1) {e : ℝ} (e0 : 0 < e) (e1 : e < 1 / 2) :
    ∑ a, w a ^ e * π a ^ (1 - e) ≤ (∑ a, √(w a * π a)) ^ (2 * e) := by
  have hpq : (1 - 2 * e)⁻¹.HolderConjugate (2 * e)⁻¹ := by
    apply Real.HolderConjugate.inv_inv (by linarith) (by linarith) (by ring)
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq
    (f := fun a => π a ^ (1 - 2 * e)) (g := fun a => √(w a * π a) ^ (2 * e))
    (fun a _ => Real.rpow_nonneg (π0 a) _) (fun a _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have h1 : ∀ a, (π a ^ (1 - 2 * e)) ^ (1 - 2 * e)⁻¹ = π a := fun a =>
    Real.rpow_rpow_inv (π0 a) (by linarith)
  have h2 : ∀ a, (√(w a * π a) ^ (2 * e)) ^ (2 * e)⁻¹ = √(w a * π a) := fun a =>
    Real.rpow_rpow_inv (Real.sqrt_nonneg _) (by linarith)
  simp only [h1, h2, π1, Real.one_rpow, one_mul, one_div, inv_inv] at H
  refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) H
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (w0 a) (π0 a)),
    show 1 / 2 * (2 * e) = e by ring, Real.mul_rpow (w0 a) (π0 a)]
  rcases (π0 a).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
  · rw [show (1 : ℝ) - e = (1 - 2 * e) + e by ring, Real.rpow_add h]; ring

/-- Two complex numbers of modulus at least c lose a fixed amount when their phases differ. -/
lemma two_terms {A B c : ℝ} (hc : 0 ≤ c) (hA : c ≤ A) (hB : c ≤ B) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(A : ℂ) * u + B * v‖ ≤ A + B - c * ‖u - v‖ ^ 2 / 4 := by
  have h1 : ‖u + v‖ ≤ 2 - ‖u - v‖ ^ 2 / 4 := by
    have p := parallelogram_law_with_norm ℝ u v
    rw [hu, hv] at p
    have q : ‖u + v‖ ≤ 2 := by linarith [norm_add_le u v]
    nlinarith [norm_nonneg (u + v)]
  have h2 : (A : ℂ) * u + B * v = ((A - c : ℝ) : ℂ) * u + ((B - c : ℝ) : ℂ) * v + (c : ℂ) * (u + v) := by
    push_cast; ring
  rw [h2]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hu, hv, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hc]
  nlinarith

variable {q : ℕ} [Fact q.Prime] {ψ : AddChar (ZMod q) ℂ}

lemma char_gap (hψ : Function.Injective ψ) : ∃ g : ℝ, 0 < g ∧ ∀ x : ZMod q, x ≠ 0 → g ≤ ‖ψ x - 1‖ := by
  classical
  have hne : (univ.filter fun x : ZMod q => x ≠ 0).Nonempty :=
    ⟨1, by simp⟩
  obtain ⟨y, hy, hmin⟩ := exists_min_image _ (fun x : ZMod q => ‖ψ x - 1‖) hne
  refine ⟨‖ψ y - 1‖, ?_, fun x hx => hmin x (by simp [hx])⟩
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  exact (mem_filter.1 hy).2 (hψ (h.trans ψ.map_zero_eq_one.symm))

/-- At most one frequency has nearly aligned phases on two fixed letters. -/
lemma phases_apart {g : ℝ} (hg : ∀ x : ZMod q, x ≠ 0 → g ≤ ‖ψ x - 1‖)
    {s t : ℂ} (hs : ‖s‖ = 1) {c d : ZMod q} (hcd : c ≠ d) {ξ ζ : ZMod q} (hne : ξ ≠ ζ) :
    g / 2 ≤ ‖s * ψ (ξ * c) - t * ψ (ξ * d)‖ ∨ g / 2 ≤ ‖s * ψ (ζ * c) - t * ψ (ζ * d)‖ := by
  by_contra! h
  have key : ∀ x : ZMod q, ‖s * ψ (x * c) - t * ψ (x * d)‖ = ‖s * ψ (x * (c - d)) - t‖ := by
    intro x
    have : s * ψ (x * c) - t * ψ (x * d) = (s * ψ (x * (c - d)) - t) * ψ (x * d) := by
      rw [sub_mul, mul_assoc, ← AddChar.map_add_eq_mul, show x * (c - d) + x * d = x * c by ring]
    rw [this, norm_mul, AddChar.norm_apply, mul_one]
  rw [key, key] at h
  have h1 := hg ((ξ - ζ) * (c - d)) (mul_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 hcd))
  have h2 : ‖ψ ((ξ - ζ) * (c - d)) - 1‖ = ‖s * ψ (ξ * (c - d)) - s * ψ (ζ * (c - d))‖ := by
    have : s * ψ (ξ * (c - d)) - s * ψ (ζ * (c - d)) =
        s * (ψ ((ξ - ζ) * (c - d)) - 1) * ψ (ζ * (c - d)) := by
      have e : ψ (ξ * (c - d)) = ψ ((ξ - ζ) * (c - d)) * ψ (ζ * (c - d)) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [e]; ring
    rw [this, norm_mul, norm_mul, hs, AddChar.norm_apply, mul_one, one_mul]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (s * ψ (ξ * (c - d))) t (s * ψ (ζ * (c - d)))
  rw [norm_sub_rev t] at h3
  linarith [h.1, h.2]

/-- The square root sum is below one near a point mass. -/
lemma near_point [DecidableEq α] {w π : α → ℝ} {κ δ : ℝ} (w0 : ∀ a, 0 ≤ w a)
    (w1 : ∀ a, √(w a) ≤ 1 - κ) (κ0 : 0 ≤ κ) (π0 : ∀ a, 0 ≤ π a) (π1 : ∑ a, π a = 1) {x : α}
    (hx : 1 - δ ≤ π x) (hδ : Fintype.card α * √δ ≤ κ) : ∑ a, √(w a * π a) ≤ 1 := by
  rw [← add_sum_erase _ _ (mem_univ x)]
  have h0 : ∀ a, π a ≤ 1 := fun a => π1 ▸ single_le_sum (fun a _ => π0 a) (mem_univ a)
  have h1 : √(w x * π x) ≤ 1 - κ := by
    rw [Real.sqrt_mul (w0 x)]
    calc _ ≤ √(w x) * 1 := by gcongr; exact Real.sqrt_le_one.2 (h0 x)
      _ ≤ _ := by rw [mul_one]; exact w1 x
  have h2 : ∀ a ∈ univ.erase x, √(w a * π a) ≤ √δ := by
    intro a ha
    have h3 : π x + π a ≤ 1 := by
      rw [← π1, ← sum_pair (Finset.ne_of_mem_erase ha).symm]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => π0 a
    apply Real.sqrt_le_sqrt
    have : w a ≤ 1 := by
      have := w1 a
      have h4 : √(w a) ≤ 1 := by linarith
      exact Real.sqrt_le_one.1 h4
    nlinarith [π0 a, w0 a]
  have h3 := sum_le_card_nsmul _ _ _ h2
  rw [nsmul_eq_mul] at h3
  have h4 : ((univ.erase x).card : ℝ) * √δ ≤ Fintype.card α * √δ := by
    gcongr; exact card_le_univ _
  linarith

/-- Away from a point mass two letters have mass bounded below. -/
lemma two_letters [DecidableEq α] {π : α → ℝ} {δ : ℝ} (π1 : ∑ a, π a = 1)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (h : ∀ x, π x < 1 - δ) :
    ∃ x y, x ≠ y ∧ δ / Fintype.card α ≤ π x ∧ δ / Fintype.card α ≤ π y := by
  have ne : Nonempty α := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp at π1
  have c0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  obtain ⟨x, -, hx⟩ := exists_max_image univ π univ_nonempty
  have hx' : δ / Fintype.card α ≤ π x := by
    rw [div_le_iff₀ c0]
    have := sum_le_card_nsmul univ π (π x) hx
    rw [π1, nsmul_eq_mul, card_univ] at this
    linarith
  by_contra! hh
  have h1 : ∀ a ∈ univ.erase x, π a ≤ δ / Fintype.card α := fun a ha =>
    (hh x a (Finset.ne_of_mem_erase ha).symm hx').le
  have h2 := sum_le_card_nsmul _ _ _ h1
  have h3 := add_sum_erase univ π (mem_univ x)
  rw [π1] at h3
  have h4 : ((univ.erase x).card : ℝ) * (δ / Fintype.card α) ≤ Fintype.card α * (δ / Fintype.card α) := by
    gcongr; exact card_le_univ _
  rw [nsmul_eq_mul] at h2
  rw [mul_div_cancel₀ _ c0.ne'] at h4
  linarith [h x]

/-- The one-coordinate estimate for normalized amplitudes. -/
theorem letter_normal [DecidableEq α] (hψ : Function.Injective ψ) {code : α → ZMod q}
    (hc : Function.Injective code) {w₀ κ ρ a₁ : ℝ} (hw₀ : 0 < w₀) (hκ : 0 < κ) (hρ : ρ < 1) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ a₁ < L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ (w : α → ℝ) (a : ℝ), (∀ x, w₀ ≤ w x) →
      (∀ x, √(w x) ≤ 1 - κ) → 0 < a → a ≤ a₁ → (∑ x, w x) ^ a ≤ q * ρ →
      ∀ f : α → ℂ, ∑ x, ‖f x‖ ^ (1 - a / (2 * L))⁻¹ = 1 →
        ∑ ξ : ZMod q, ‖∑ x, ((w x ^ (a / (2 * L)) : ℝ) : ℂ) * f x * ψ (ξ * code x)‖ ^ (2 * L) ≤ q := by
  obtain ⟨g, g0, hg⟩ := char_gap hψ
  have q1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : Nat.Prime q).one_lt
  have q0 : (0 : ℝ) < q := by linarith
  set N : ℝ := (Fintype.card α : ℝ)
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  set δ : ℝ := min 1 ((κ / (N + 1)) ^ 2) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := min_le_left _ _
  have hNδ : N * √δ ≤ κ := by
    have : √δ ≤ κ / (N + 1) := by
      rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
    calc N * √δ ≤ (N + 1) * (κ / (N + 1)) := by gcongr; linarith
      _ = κ := by field_simp
  set c₀ : ℝ := w₀ * (δ / (N + 1)) with hc₀
  have c0 : 0 < c₀ := by positivity
  set κ' : ℝ := min (1 / 2) (c₀ * (g / 2) ^ 2 / 4) with hκ'
  have κ'0 : 0 < κ' := by positivity
  have κ'1 : κ' ≤ 1 / 2 := min_le_left _ _
  have b0 : 0 ≤ 1 - κ' / q := by
    have : κ' / q ≤ 1 := by rw [div_le_one q0]; linarith
    linarith
  have b1 : 1 - κ' / q < 1 := by have : 0 < κ' / q := by positivity
                                 linarith
  obtain ⟨L₁, hL₁⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - ρ) / q by have := sub_pos.2 hρ; positivity) b1
  obtain ⟨L₂, hL₂⟩ := exists_nat_gt a₁
  refine ⟨max (max L₁ L₂) 1, by simp, ?_, fun L hL w a hw hw1 a0 ha1 hs f hf => ?_⟩
  · exact hL₂.trans_le (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _))
  have L0 : 0 < L := by have := le_max_right (max L₁ L₂) 1; omega
  have Lr : (0 : ℝ) < L := by exact_mod_cast L0
  have aL : a < L := by
    have : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
    have : (L₂ : ℝ) ≤ L := by exact_mod_cast this
    linarith
  set e : ℝ := a / (2 * L) with he
  have e0 : 0 < e := by positivity
  have e1 : e < 1 / 2 := by rw [he, div_lt_iff₀ (by positivity)]; linarith
  have h0 : (0 : ℝ) < 1 - e := by linarith
  set π : α → ℝ := fun x => ‖f x‖ ^ (1 - e)⁻¹ with hπ
  have π0 : ∀ x, 0 ≤ π x := fun x => by positivity
  have fπ : ∀ x, ‖f x‖ = π x ^ (1 - e) := fun x =>
    (Real.rpow_inv_rpow (norm_nonneg _) h0.ne').symm
  have w0 : ∀ x, 0 ≤ w x := fun x => hw₀.le.trans (hw x)
  set T : ℝ := ∑ x, w x ^ e * π x ^ (1 - e) with hT
  have T0 : 0 ≤ T := sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (w0 x) _) (Real.rpow_nonneg (π0 x) _)
  have term : ∀ ξ x, ‖((w x ^ e : ℝ) : ℂ) * f x * ψ (ξ * code x)‖ = w x ^ e * π x ^ (1 - e) := by
    intro ξ x
    rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, fπ,
      Real.norm_of_nonneg (Real.rpow_nonneg (w0 x) _)]
  have SL : ∀ ξ, ‖∑ x, ((w x ^ e : ℝ) : ℂ) * f x * ψ (ξ * code x)‖ ≤ T := fun ξ =>
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => term ξ x)
  have TH := holder_sum w0 π0 hf e0 e1
  set Q : ℝ := ∑ x, √(w x * π x) with hQ
  have Q0 : 0 ≤ Q := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have TQ : T ^ (2 * L) ≤ Q ^ (2 * a) := by
    calc T ^ (2 * L) ≤ (Q ^ (2 * e)) ^ (2 * L) := pow_le_pow_left₀ T0 TH _
      _ = Q ^ (2 * a) := by
        rw [← Real.rpow_mul_natCast Q0]; congr 1; rw [he]; push_cast; field_simp
  by_cases near : ∃ x, 1 - δ ≤ π x
  · obtain ⟨x, hx⟩ := near
    have Q1 := near_point w0 hw1 hκ.le π0 hf hx hNδ
    have T1 : T ^ (2 * L) ≤ 1 := TQ.trans (Real.rpow_le_one Q0 Q1 (by positivity))
    calc _ ≤ ∑ ξ : ZMod q, (1 : ℝ) := sum_le_sum fun ξ _ =>
          (pow_le_pow_left₀ (norm_nonneg _) (SL ξ) _).trans T1
      _ = q := by simp [ZMod.card]
  push Not at near
  have Tq : T ^ (2 * L) ≤ q * ρ := by
    refine TQ.trans (le_trans ?_ hs)
    have cs : Q ^ 2 ≤ ∑ x, w x := by
      have := Real.sum_sqrt_mul_sqrt_le univ (f := w) (g := π) w0 π0
      rw [hf, Real.sqrt_one, mul_one] at this
      have h2 : Q ≤ √(∑ x, w x) := by
        refine le_trans (le_of_eq (sum_congr rfl fun x _ => Real.sqrt_mul (w0 x) _)) this
      calc Q ^ 2 ≤ √(∑ x, w x) ^ 2 := by gcongr
        _ = _ := Real.sq_sqrt (sum_nonneg fun x _ => w0 x)
    calc Q ^ (2 * a) = (Q ^ 2) ^ a := by rw [Real.rpow_mul Q0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) cs a0.le
  have Tq' : T ≤ q := by
    by_contra! h
    have h1 : (1 : ℝ) ≤ T := by linarith
    have : T ≤ T ^ (2 * L) := le_self_pow₀ h1 (by omega)
    nlinarith
  obtain ⟨x, y, hxy, hx, hy⟩ := two_letters hf δ0 δ1 near
  have low : ∀ z, δ / Fintype.card α ≤ π z → c₀ ≤ w z ^ e * π z ^ (1 - e) := by
    intro z hz
    have πz : π z ≤ 1 := by linarith [near z]
    have card0 : (0 : ℝ) < Fintype.card α := by
      have : Nonempty α := ⟨z⟩
      exact_mod_cast Fintype.card_pos
    have wz : w z ≤ 1 := by
      have := hw1 z
      exact Real.sqrt_le_one.1 (by linarith)
    have hz' : δ / (N + 1) ≤ π z := le_trans (by gcongr; linarith) hz
    have πpos : 0 < π z := lt_of_lt_of_le (by positivity) hz'
    calc c₀ ≤ w z * π z := by rw [hc₀]; exact mul_le_mul (hw z) hz' (by positivity) (w0 z)
      _ ≤ _ := by
        apply mul_le_mul _ _ (π0 z) (Real.rpow_nonneg (w0 z) _)
        · calc w z = w z ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (hw₀.trans_le (hw z)) wz (by linarith)
        · calc π z = π z ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge πpos πz (by linarith)
  have fne : ∀ z, δ / Fintype.card α ≤ π z → ‖f z‖ ≠ 0 := by
    intro z hz h
    have := low z hz
    rw [← fπ, h, mul_zero] at this
    linarith
  set s : α → ℂ := fun z => f z / ‖f z‖ with hsdef
  have unit : ∀ z, δ / Fintype.card α ≤ π z → ‖s z‖ = 1 := by
    intro z hz
    rw [hsdef]; simp only [norm_div, Complex.norm_real, norm_norm]
    exact div_self (fne z hz)
  have gap : ∀ ξ, g / 2 ≤ ‖s x * ψ (ξ * code x) - s y * ψ (ξ * code y)‖ →
      ‖∑ x, ((w x ^ e : ℝ) : ℂ) * f x * ψ (ξ * code x)‖ ^ (2 * L) ≤ q * (1 - κ' / q) ^ (2 * L) := by
    intro ξ hξ
    set t : α → ℂ := fun x => ((w x ^ e : ℝ) : ℂ) * f x * ψ (ξ * code x) with ht
    have ty : ∀ z, δ / Fintype.card α ≤ π z →
        t z = ((w z ^ e * π z ^ (1 - e) : ℝ) : ℂ) * (s z * ψ (ξ * code z)) := by
      intro z hz
      have : ((‖f z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast fne z hz
      rw [← fπ, ht, hsdef]; push_cast; field_simp
    have pr := two_terms c0.le (low x hx) (low y hy)
      (u := s x * ψ (ξ * code x)) (v := s y * ψ (ξ * code y))
      (by rw [norm_mul, unit x hx, AddChar.norm_apply, one_mul])
      (by rw [norm_mul, unit y hy, AddChar.norm_apply, one_mul])
    have S1 : ‖∑ z, t z‖ ≤ T - κ' := by
      have hs1 : ∑ z, t z = (t x + t y) + ∑ z ∈ (univ.erase x).erase y, t z := by
        rw [← add_sum_erase univ t (mem_univ x),
          ← add_sum_erase (univ.erase x) t (mem_erase.2 ⟨hxy.symm, mem_univ y⟩), add_assoc]
      have hT1 : T = (w x ^ e * π x ^ (1 - e) + w y ^ e * π y ^ (1 - e)) +
          ∑ z ∈ (univ.erase x).erase y, w z ^ e * π z ^ (1 - e) := by
        rw [hT, ← add_sum_erase univ _ (mem_univ x),
          ← add_sum_erase (univ.erase x) _ (mem_erase.2 ⟨hxy.symm, mem_univ y⟩), add_assoc]
      rw [hs1, hT1]
      refine (norm_add_le _ _).trans ?_
      have r : ‖∑ z ∈ (univ.erase x).erase y, t z‖ ≤
          ∑ z ∈ (univ.erase x).erase y, w z ^ e * π z ^ (1 - e) :=
        (norm_sum_le _ _).trans_eq (sum_congr rfl fun z _ => term ξ z)
      rw [ty x hx, ty y hy]
      have k1 : κ' ≤ c₀ * ‖s x * ψ (ξ * code x) - s y * ψ (ξ * code y)‖ ^ 2 / 4 :=
        (min_le_right _ _).trans (by gcongr)
      linarith
    have S2 : T - κ' ≤ T * (1 - κ' / q) := by
      have : T * (κ' / q) ≤ q * (κ' / q) := by gcongr
      rw [mul_div_cancel₀ _ q0.ne'] at this
      linarith
    calc _ ≤ (T * (1 - κ' / q)) ^ (2 * L) := pow_le_pow_left₀ (norm_nonneg _) (S1.trans S2) _
      _ = T ^ (2 * L) * (1 - κ' / q) ^ (2 * L) := mul_pow _ _ _
      _ ≤ _ := by gcongr; nlinarith
  have small : (1 - κ' / q) ^ (2 * L) ≤ (1 - ρ) / q := by
    have : L₁ ≤ 2 * L := by
      have := ((le_max_left L₁ L₂).trans (le_max_left _ 1)).trans hL
      omega
    exact (pow_le_pow_of_le_one b0 b1.le this).trans hL₁.le
  -- at most one frequency is aligned
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ZMod q, ∀ ξ, ξ ≠ ζ →
      g / 2 ≤ ‖s x * ψ (ξ * code x) - s y * ψ (ξ * code y)‖ := by
    by_cases h : ∃ ζ, ‖s x * ψ (ζ * code x) - s y * ψ (ζ * code y)‖ < g / 2
    · obtain ⟨ζ, hζ⟩ := h
      exact ⟨ζ, fun ξ hξ => (phases_apart hg (unit x hx) (hc.ne hxy) hξ).resolve_right hζ.not_ge⟩
    · push Not at h; exact ⟨0, fun ξ _ => h ξ⟩
  rw [← add_sum_erase _ _ (mem_univ ζ)]
  have l1 := (pow_le_pow_left₀ (norm_nonneg _) (SL ζ) (2 * L)).trans Tq
  have l2 := sum_le_card_nsmul (univ.erase ζ) _ (1 - ρ) (fun ξ hξ => (gap ξ (hζ ξ (ne_of_mem_erase hξ))).trans
    (show q * (1 - κ' / q) ^ (2 * L) ≤ 1 - ρ by
      calc _ ≤ q * ((1 - ρ) / q) := by gcongr
        _ = _ := mul_div_cancel₀ _ q0.ne'))
  have l3 : ((univ.erase ζ).card : ℝ) ≤ q := by
    calc _ ≤ ((univ : Finset (ZMod q)).card : ℝ) := by exact_mod_cast card_le_card (erase_subset _ _)
      _ = q := by simp [ZMod.card]
  rw [nsmul_eq_mul] at l2
  have l4 : ((univ.erase ζ).card : ℝ) * (1 - ρ) ≤ q * (1 - ρ) := by gcongr
  linarith

/-- The one-coordinate estimate for arbitrary amplitudes. -/
theorem letter [DecidableEq α] (hψ : Function.Injective ψ) {code : α → ZMod q}
    (hc : Function.Injective code) {w₀ κ ρ a₁ : ℝ} (hw₀ : 0 < w₀) (hκ : 0 < κ) (hρ : ρ < 1) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ a₁ < L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ (w : α → ℝ) (a : ℝ), (∀ x, w₀ ≤ w x) →
      (∀ x, √(w x) ≤ 1 - κ) → 0 < a → a ≤ a₁ → (∑ x, w x) ^ a ≤ q * ρ →
      ∀ f : α → ℂ,
        ∑ ξ : ZMod q, ‖∑ x, ((w x ^ (a / (2 * L)) : ℝ) : ℂ) * f x * ψ (ξ * code x)‖ ^ (2 * L) ≤
          q * (∑ x, ‖f x‖ ^ (1 - a / (2 * L))⁻¹) ^ ((1 - a / (2 * L)) * (2 * L)) := by
  obtain ⟨L₀, h1, h2, H⟩ := letter_normal (a₁ := a₁) hψ hc hw₀ hκ hρ
  refine ⟨L₀, h1, h2, fun L hL w a hw hw1 a0 ha1 hs f => ?_⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast h1.trans_le hL
  have aL : a < L := by have : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
                        linarith
  set h : ℝ := 1 - a / (2 * L) with hh
  have h0 : 0 < h := by
    have : a / (2 * L) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  set P : ℝ := ∑ x, ‖f x‖ ^ h⁻¹ with hP
  have P0 : 0 ≤ P := sum_nonneg fun x _ => by positivity
  rcases P0.eq_or_lt with hz | hpos
  · have fz : ∀ x, f x = 0 := by
      intro x
      have := (sum_eq_zero_iff_of_nonneg (fun x _ => by positivity)).1 hz.symm x (mem_univ x)
      exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) (inv_ne_zero h0.ne')).1 this)
    have : 2 * L ≠ 0 := by have : 0 < L := h1.trans_le hL
                           omega
    simp only [fz, mul_zero, zero_mul, sum_const_zero, norm_zero, ne_eq, this, not_false_iff, zero_pow]
    positivity
  have Ph : 0 < P ^ h := by positivity
  have norm1 : ∑ x, ‖(((P ^ h)⁻¹ : ℝ) : ℂ) * f x‖ ^ h⁻¹ = 1 := by
    have : ∀ x, ‖(((P ^ h)⁻¹ : ℝ) : ℂ) * f x‖ ^ h⁻¹ = P⁻¹ * ‖f x‖ ^ h⁻¹ := by
      intro x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow (by positivity),
        Real.rpow_rpow_inv P0 h0.ne']
    simp_rw [this, ← mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  have := H L hL w a hw hw1 a0 ha1 hs _ norm1
  have e : ∀ ξ, ‖∑ x, ((w x ^ (a / (2 * L)) : ℝ) : ℂ) * ((((P ^ h)⁻¹ : ℝ) : ℂ) * f x) * ψ (ξ * code x)‖ ^ (2 * L)
      = ((P ^ h) ^ (2 * L))⁻¹ * ‖∑ x, ((w x ^ (a / (2 * L)) : ℝ) : ℂ) * f x * ψ (ξ * code x)‖ ^ (2 * L) := by
    intro ξ
    have : ∑ x, ((w x ^ (a / (2 * L)) : ℝ) : ℂ) * ((((P ^ h)⁻¹ : ℝ) : ℂ) * f x) * ψ (ξ * code x) =
        (((P ^ h)⁻¹ : ℝ) : ℂ) * ∑ x, ((w x ^ (a / (2 * L)) : ℝ) : ℂ) * f x * ψ (ξ * code x) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [this, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow]
  simp_rw [e] at this
  rw [← mul_sum, inv_mul_le_iff₀ (by positivity)] at this
  refine this.trans_eq ?_
  rw [mul_comm]; congr 1
  rw [← Real.rpow_mul_natCast P0]; push_cast; rfl

end MarginEntropy
