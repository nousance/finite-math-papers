module

public import Review.ExpansionSecondProof.Level
public import Review.ExpansionSecondProof.Rect
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! # Every right relation at a moderate squarefree order has a small atom -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open scoped Classical Nat
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {m N : ℕ}

/-- Squarefree orders up to X with all primes above D. -/
structure Modest (D X Q : ℕ) : Prop where
  sqf : Squarefree Q
  one_lt : 1 < Q
  le : Q ≤ X
  primes : ∀ p, p.Prime → p ∣ Q → D < p

/-- A vector of residues with nonzero reduction at each prime divisor. -/
def PrimV {Q : ℕ} (w : Fin N → ZMod Q) : Prop :=
  ∀ (p : ℕ) (_ : p.Prime) (hd : p ∣ Q), red hd w ≠ 0

theorem red_red {Q Q' Q'' : ℕ} (hd : Q' ∣ Q) (hd' : Q'' ∣ Q') (w : Fin N → ZMod Q) :
    red hd' (red hd w) = red (hd'.trans hd) w := by
  funext i
  have := ZMod.castHom_comp hd' hd
  exact congrArg (fun f : ZMod Q →+* ZMod Q'' => f (w i)) this

theorem PrimV.red {Q Q' : ℕ} {w : Fin N → ZMod Q} (h : PrimV w) (hd : Q' ∣ Q) :
    PrimV (red hd w) := by
  intro p hp hd'
  rw [red_red]
  exact h p hp _

/-- Many nonzero coordinates at each prime give many coordinates moved by each frequency. -/
theorem wide_of_primes {Q : ℕ} [NeZero Q] {L : ℕ} (w : Fin N → ZMod Q)
    (h : ∀ (p : ℕ) (_ : p.Prime) (hd : p ∣ Q),
      L ≤ (univ.filter fun j => red hd w j ≠ 0).card) : Wide (L : ℝ) w := by
  intro g hg
  have hn : addOrderOf g ≠ 1 := fun e => hg (AddMonoid.addOrderOf_eq_one_iff.mp e)
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn
  have hnQ : addOrderOf g ∣ Q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have := h p hp (hpn.trans hnQ)
  refine le_trans (Nat.cast_le.mpr this) (Nat.cast_le.mpr (card_le_card ?_))
  refine monotone_filter_right _ fun j _ hj h0 => hj ?_
  have h₁ : (w j).val • g = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]; exact h0
  have h₂ : p ∣ (w j).val := hpn.trans (addOrderOf_dvd_of_nsmul_eq_zero h₁)
  unfold red
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr h₂

theorem odd_of_modest {D X Q : ℕ} (hD : 2 ≤ D) (h : Modest D X Q) : Odd Q := by
  rw [← Nat.not_even_iff_odd]
  intro he
  have := h.primes 2 Nat.prime_two he.two_dvd
  omega

variable (l : Fin N → Fin 5 → ℝ)

/-- Some primitive relation at a modest order has an atom above 16/Q. -/
def BigAtom (D X : ℕ) (B : Fin m → Fin N → Fin 5) : Prop :=
  ∃ Q, Modest D X Q ∧ ∃ w : Fin N → ZMod Q, PrimV w ∧ (∀ i, test w (B i) = 0) ∧
    16 / (Q : ℝ) < atomOf l w

/-- One term of the union: the order Q, the level and the free set. -/
def LevelEv (β G : ℝ) (Q t : ℕ) (F : Finset (Fin N)) (B : Fin m → Fin N → Fin 5) : Prop :=
  ∃ _ : NeZero Q, AtLevel l (Nat.div_dvd_of_dvd (Nat.minFac_dvd Q)) β G ((1/2)^(t+1)) F B

theorem bigAtom_cases {a β G R : ℝ} {k L D X : ℕ} (hG : 1 ≤ G) (hR : 0 ≤ R) (hβ : 0 < β)
    (hβ' : β ≤ 1/2) (h₁ : 4 * G ≤ Real.exp (a * R ^ 2 / 2)) (h₂ : 16 * G ≤ k)
    (h₃ : 4 * β ≤ a) (h₄ : 2 * β * (k * R) ^ 2 ≤ Real.log 2) (h₅ : (k * R) ^ 2 < L / 2)
    (hD : 2 ≤ D) (hD' : L ! * 2 ^ L ≤ D) (hl : ∀ j, Law (l j)) (hm : ∀ j, Mild a (l j))
    (B : Fin m → Fin N → Fin 5) (hs : NoShort L B) (hB : BigAtom l D X B) :
    ∃ Q ∈ Icc 2 X, ∃ t ∈ range X, ∃ F : Finset (Fin N), Squarefree Q ∧
      F.card * (β/4) ≤ Real.log X ∧ 8 / (Q : ℝ) ≤ (1/2)^(t+1) ∧
      ((Q / Q.minFac : ℕ) : ℝ) * (1/2)^(t+1) ≤ 16 ∧ LevelEv l β G Q t F B := by
  have hP : ∃ Q, Modest D X Q ∧ ∃ w : Fin N → ZMod Q, PrimV w ∧ (∀ i, test w (B i) = 0) ∧
    16 / (Q : ℝ) < atomOf l w := hB
  obtain ⟨Q, ⟨hQ, w, hw, hrel, hbig⟩, hmin⟩ : ∃ Q, (Modest D X Q ∧ ∃ w : Fin N → ZMod Q,
      PrimV w ∧ (∀ i, test w (B i) = 0) ∧ 16 / (Q : ℝ) < atomOf l w) ∧
      ∀ Q' < Q, ¬ (Modest D X Q' ∧ ∃ w : Fin N → ZMod Q', PrimV w ∧
        (∀ i, test w (B i) = 0) ∧ 16 / (Q' : ℝ) < atomOf l w) :=
    ⟨Nat.find hP, Nat.find_spec hP, fun Q' h => Nat.find_min hP h⟩
  have hQ1 := hQ.one_lt
  have : NeZero Q := ⟨by omega⟩
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  set p := Q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set hd := Nat.div_dvd_of_dvd (Nat.minFac_dvd Q)
  have hlaw := Law.weight (ι := Fin N) hl
  have hred : atomOf l (red hd w) ≤ 16 / ((Q/p : ℕ) : ℝ) := by
    by_contra! h
    have hQp : 0 < Q/p := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    by_cases h1 : Q/p = 1
    · have h₆ : atomOf l (red hd w) ≤ 1 := mass_le_one hlaw _
      have h₇ : ((Q/p : ℕ) : ℝ) = 1 := by rw [h1]; norm_num
      rw [h₇] at h
      linarith
    · refine hmin (Q/p) (Nat.div_lt_self (by omega) hp.one_lt) ⟨⟨?_, by omega, ?_, ?_⟩, red hd w,
        hw.red hd, fun i => by rw [test_red, hrel, map_zero], h⟩
      · exact hQ.sqf.squarefree_of_dvd hd
      · exact (Nat.div_le_self _ _).trans hQ.le
      · exact fun r hr hrd => hQ.primes r hr (hrd.trans hd)
  have hwide : Wide (L : ℝ) w := by
    apply wide_of_primes
    intro r hr hrd
    exact (support_gt hD' hr (hQ.primes r hr hrd) B hs _ (hw r hr hrd)
      (fun i => by rw [test_red, hrel, map_zero])).le
  have hlazy := lazy_big hG hR hβ.le hβ' h₁ h₂ h₃ h₄ h₅ (odd_of_modest hD hQ) l hm w hwide hbig
  have hP₀ : 0 < atomOf l w := lt_trans (by positivity) hbig
  obtain ⟨t, ht, ht'⟩ := exists_nat_pow_near_of_lt_one hP₀ (mass_le_one hlaw _)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have htQ : t < Q := by
    have h₆ : 1 / (Q : ℝ) < (1/2)^t := by
      refine lt_of_lt_of_le ?_ ht'
      refine lt_of_le_of_lt ?_ hbig
      exact div_le_div_of_nonneg_right (by norm_num) hQ₀.le
    rw [one_div_pow] at h₆
    have h₇ := (one_div_lt_one_div (by positivity) (by positivity)).mp h₆
    have h₈ : 2 ^ t < Q := by exact_mod_cast h₇
    exact Nat.lt_two_pow_self.trans h₈
  have e : (1/2 : ℝ)^t = 2 * (1/2)^(t+1) := by rw [pow_succ]; ring
  have h16 : 16 / (Q : ℝ) = 2 * (8 / Q) := by ring
  refine ⟨Q, mem_Icc.mpr ⟨hQ1, hQ.le⟩, t, mem_range.mpr (htQ.trans_le hQ.le), free β w, hQ.sqf,
    ?_, ?_, ?_, ⟨this, w, hrel, ht.le, by rw [← e]; exact ht', hred, rfl, hlazy⟩⟩
  · refine (card_free_le hβ (by linarith) w).trans ?_
    exact Real.log_le_log hQ₀ (by exact_mod_cast hQ.le)
  · rw [e] at ht'
    linarith
  · have hle : atomOf l w ≤ atomOf l (red hd w) := by
      refine mass_mono hlaw.nonneg fun y hy => ?_
      rw [test_red, hy, map_zero]
    have hQp : (0 : ℝ) < ((Q/p : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    have := (ht.le.trans hle).trans hred
    rwa [le_div_iff₀' hQp] at this

/-- The probability of a large atom, with every parameter explicit. -/
theorem mass_bigAtom {l : Fin (m+1) → Fin 5 → ℝ} {a β G R : ℝ} {k L D X r : ℕ}
    (hG : 2 ≤ G) (hR : 0 ≤ R) (hβ : 0 < β)
    (hβ' : β ≤ 1/2) (h₁ : 4 * G ≤ Real.exp (a * R ^ 2 / 2)) (h₂ : 16 * G ≤ k)
    (h₃ : 4 * β ≤ a) (h₄ : 2 * β * (k * R) ^ 2 ≤ Real.log 2) (h₅ : (k * R) ^ 2 < L / 2)
    (hD : 2 ≤ D) (hD' : L ! * 2 ^ L ≤ D) (hl : ∀ j, Law (l j)) (hm : ∀ j, Mild a (l j))
    (hr : r ≤ m) (hrX : Real.log X < (r+1) * (β/4)) :
    mass (weight fun _ : Fin m => weight l) (fun B => NoShort L B ∧ BigAtom l D X B) ≤
      X ^ 3 * 2 ^ (2*m+1) * (32 ^ r * (2/G) ^ (m - r)) := by
  have hlaw := Law.weight (ι := Fin m) (fun _ : Fin m => Law.weight hl)
  have hG₀ : 0 < G := by linarith
  let S := (Icc 2 X ×ˢ range X ×ˢ (univ : Finset (Finset (Fin (m+1))))).filter fun z =>
    Squarefree z.1 ∧ z.2.2.card * (β/4) ≤ Real.log X ∧ 8 / (z.1 : ℝ) ≤ (1/2)^(z.2.1+1) ∧
      ((z.1 / z.1.minFac : ℕ) : ℝ) * (1/2)^(z.2.1+1) ≤ 16
  refine (mass_mono hlaw.nonneg (F := fun B => ∃ z ∈ S, LevelEv l β G z.1 z.2.1 z.2.2 B)
    ?_).trans ?_
  · rintro B ⟨hs, hB⟩
    obtain ⟨Q, hQ, t, ht, F, c₁, c₂, c₃, c₄, h⟩ := bigAtom_cases l (by linarith) hR hβ hβ'
      h₁ h₂ h₃ h₄ h₅ hD hD' hl hm B hs hB
    exact ⟨(Q, t, F), mem_filter.mpr ⟨mem_product.mpr ⟨hQ, mem_product.mpr ⟨ht, mem_univ _⟩⟩,
      c₁, c₂, c₃, c₄⟩, h⟩
  refine (mass_exists_mem_le_card hlaw.nonneg S _
    (c := X * 2 ^ m * (32 ^ r * (2/G) ^ (m - r))) ?_).trans ?_
  · rintro ⟨Q, t, F⟩ hz
    obtain ⟨hz, c₁, c₂, c₃, c₄⟩ := mem_filter.mp hz
    dsimp only at c₁ c₂ c₃ c₄ ⊢
    obtain ⟨hQ2, hQX⟩ := mem_Icc.mp (mem_product.mp hz).1
    have : NeZero Q := ⟨by omega⟩
    have hp : Q.minFac.Prime := Nat.minFac_prime (by omega)
    have hd := Nat.div_dvd_of_dvd (Nat.minFac_dvd Q)
    have hQ' : 0 < Q / Q.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    have : NeZero (Q / Q.minFac) := ⟨hQ'.ne'⟩
    have hmul : Q = Q / Q.minFac * Q.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd Q)).symm
    have hcop : Nat.Coprime (Q / Q.minFac) Q.minFac := by
      rw [hmul] at c₁
      exact Nat.coprime_of_squarefree_mul c₁
    have hFr : F.card ≤ r := by
      have : (F.card : ℝ) * (β/4) < (r+1) * (β/4) := c₂.trans_lt hrX
      have := lt_of_mul_lt_mul_right this (by positivity)
      have : F.card < r + 1 := by exact_mod_cast this
      omega
    set u : ℝ := (1/2)^(t+1)
    have hu : 0 < u := by positivity
    have h := mass_atLevel_le l hl hp hd (Nat.minFac_dvd Q) hmul hcop hβ (by linarith)
      hG₀.le hu.le c₄ F (hFr.trans hr)
    have he : mass (weight fun _ : Fin m => weight l) (LevelEv l β G Q t F) =
        mass (weight fun _ : Fin m => weight l) (AtLevel l hd β G u F) :=
      mass_congr fun B => ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩
    rw [he]
    set M := mass (weight fun _ : Fin m => weight l) (AtLevel l hd β G u F)
    set f := F.card
    have e₁ : m + 1 - f = (m - f) + 1 := by omega
    rw [e₁, pow_succ] at h
    have hGu : 1 / X ≤ G * u := by
      have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
      have h₆ : 1 / (X : ℝ) ≤ 1 / Q :=
        one_div_le_one_div_of_le hQ₀ (by exact_mod_cast hQX)
      have h₇ : 1 / (Q : ℝ) ≤ 8 / Q := div_le_div_of_nonneg_right (by norm_num) hQ₀.le
      nlinarith
    have hX₀ : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hMb : M ≤ X * 2 ^ m * (32 ^ f * (2/G) ^ (m - f)) := by
      have hM₀ : 0 ≤ M := mass_nonneg hlaw.nonneg _
      have hGf : 0 < (G*u) ^ (m - f) := by positivity
      have h₈ : (G*u) ^ (m-f) * (1/X * M) ≤ 2 ^ m * (32 ^ f * (2*u) ^ (m - f)) := by
        refine le_trans ?_ h
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGu hM₀) hGf.le
      have h₉ : (2*u) ^ (m-f) = (G*u) ^ (m-f) * (2/G) ^ (m-f) := by
        rw [← mul_pow]; congr 1; field_simp
      rw [h₉] at h₈
      have h₁₀ : 1/X * M ≤ 2 ^ m * (32 ^ f * (2/G) ^ (m - f)) := by
        apply le_of_mul_le_mul_left _ hGf
        linarith
      rw [one_div, inv_mul_le_iff₀ hX₀] at h₁₀
      linarith
    refine hMb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hq : 2/G ≤ 1 := by rw [div_le_one hG₀]; exact hG
    have e₂ : m - f = (m - r) + (r - f) := by omega
    have e₃ : (32 : ℝ) ^ r = 32 ^ f * 32 ^ (r - f) := by rw [← pow_add]; congr 1; omega
    rw [e₂, pow_add, e₃]
    have h₁₁ : (2/G) ^ (r - f) ≤ (32 : ℝ) ^ (r - f) :=
      (pow_le_one₀ (by positivity) hq).trans (one_le_pow₀ (by norm_num))
    calc 32 ^ f * ((2/G) ^ (m-r) * (2/G) ^ (r-f)) ≤ 32 ^ f * ((2/G) ^ (m-r) * 32 ^ (r-f)) := by
          gcongr
      _ = _ := by ring
  · have hS : (S.card : ℝ) ≤ X * (X * 2 ^ (m+1)) := by
      have h := card_filter_le (Icc 2 X ×ˢ range X ×ˢ (univ : Finset (Finset (Fin (m+1)))))
        fun z => Squarefree z.1 ∧ z.2.2.card * (β/4) ≤ Real.log X ∧
          8 / (z.1 : ℝ) ≤ (1/2)^(z.2.1+1) ∧
          ((z.1 / z.1.minFac : ℕ) : ℝ) * (1/2)^(z.2.1+1) ≤ 16
      rw [card_product, card_product, card_univ, Fintype.card_finset, Fintype.card_fin,
        card_range, Nat.card_Icc] at h
      have : S.card ≤ X * (X * 2 ^ (m+1)) :=
        h.trans (Nat.mul_le_mul_right _ (by omega))
      exact_mod_cast this
    have hc : 0 ≤ (X : ℝ) * 2 ^ m * (32 ^ r * (2/G) ^ (m - r)) := by positivity
    refine (mul_le_mul_of_nonneg_right hS hc).trans_eq ?_
    rw [show 2*m+1 = (m+1) + m by ring, pow_add]
    ring

end FiniteMath.SecondTerm
end
