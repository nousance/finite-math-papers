module

public import Review.DiagonalFourthProof.Spread
public import Review.DiagonalFourthProof.Rare

@[expose] public section

/-! # The fourth moment on a rare event -/

set_option autoImplicit false

noncomputable section
namespace DiagonalFourth
open Finset DiagonalMoment
open DiagonalIdentities (Regular w g F)
open scoped Classical Nat

variable {m n d e : ℕ}

/-- Y_0 as a function of s. -/
def Yz (m n : ℕ) (s : ℝ) : ℝ := ((m : ℝ) ^ 2 * n ^ 2 * s ^ 2 + m ^ 2 * n * s * (m * s - (1 - 2 * s))) / (m - 1)

lemma Yz_le (hm : 2 ≤ m) (hmn : m ≤ n) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1 / 4) : Yz m n s ≤ m * n ^ 2 := by
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have n0 : (0 : ℝ) < n := by linarith
  unfold Yz
  rw [div_le_iff₀ (by linarith)]
  have a1 : s ^ 2 ≤ 1 / 16 := by nlinarith
  have a2 : (m : ℝ) ^ 2 * n * s * (m * s - (1 - 2 * s)) ≤ m ^ 2 * n * (m * s ^ 2) := by
    have : 0 ≤ (m : ℝ) ^ 2 * n * s * (1 - 2 * s) := by apply mul_nonneg <;> [positivity; linarith]
    nlinarith
  have a3 : (m : ℝ) ^ 2 * n * (m * s ^ 2) ≤ m ^ 2 * n * (n * (1 / 16)) := by gcongr
  have a4 : (m : ℝ) ^ 2 * n ^ 2 * s ^ 2 ≤ m ^ 2 * n ^ 2 * (1 / 16) := by gcongr
  have a5 : (m : ℝ) * n ^ 2 * (m * (1 / 8)) ≤ m * n ^ 2 * (m - 1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  nlinarith

lemma triples_two {f : Fin m → Fin m → Fin m → ℝ} (hm : m = 2) : triples f = 0 := by
  subst hm
  unfold triples
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ite_eq_right ?_
  rintro ⟨h1, h2, h3⟩
  rw [ne_eq, Fin.ext_iff] at h1 h2 h3
  omega

set_option maxHeartbeats 4000000 in
theorem fourth (hw : HansonWright) : ∃ C : ℝ, 0 < C ∧ ∀ (m n d e : ℕ), 2 ≤ m → m ≤ n → ∀ B : Finset (Fin m → Fin n → Bool), B ⊆ tables m n d e →
    B.Nonempty → ∑ H ∈ B, |Ysq ((d : ℝ) / n) H - Yz m n ((d : ℝ) / n * (1 - d / n))| ≤
      #B * (C * (m * n * Real.sqrt (1 + Real.log (#(tables m n d e) / #B)) + Real.log (#(tables m n d e) / #B) * (n + Real.log (#(tables m n d e) / #B)))) := by
  obtain ⟨C, C0, one⟩ := one_placement hw
  set D := 3 * C + 9 / 4 * C ^ 2 with hD
  have D0 : 0 < D := by positivity
  refine ⟨441 * (3 * D), by positivity, ?_⟩
  intro m n d e hm hmn B hB hne
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have n0 : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by omega
  have b0 : (0 : ℝ) < #B := by exact_mod_cast card_pos.2 hne
  have ab : (#B : ℝ) ≤ #(tables m n d e) := by exact_mod_cast card_le_card hB
  set L := Real.log (#(tables m n d e) / #B) with hL
  have L0 : 0 ≤ L := Real.log_nonneg ((one_le_div b0).2 ab)
  set δ : ℝ := (d : ℝ) / n with hδ
  set s := δ * (1 - δ) with hs
  set Z : (Fin m → Fin n → Bool) → ℝ := fun H => |Ysq δ H - Yz m n s| with hZ
  change ∑ H ∈ B, Z H ≤ _
  -- the identity for one table
  have iden : ∀ H ∈ tables m n d e, triples (F δ H) = 2 * ((m - 1) * (Ysq δ H - Yz m n s)) := by
    intro H hH
    have h : Regular d e H := by simpa [tables] using hH
    rw [triples_F h hn, DiagonalIdentities.triples h hn hs, ← hδ]
    unfold Ysq Yz
    have : (m : ℝ) - 1 ≠ 0 := by linarith
    congr 1
    rw [mul_sub ((m : ℝ) - 1), mul_div_cancel₀ _ this]
  have rhs0 : 0 ≤ (#B : ℝ) * (441 * (3 * D) * (m * n * Real.sqrt (1 + L) + L * (n + L))) := by positivity
  rcases hm.eq_or_lt with h2 | h3
  · refine le_trans (le_of_eq (sum_eq_zero fun H hH => ?_)) rhs0
    have := iden H (hB hH)
    rw [triples_two h2.symm] at this
    have : ((m : ℝ) - 1) * (Ysq δ H - Yz m n s) = 0 := by linarith
    rcases mul_eq_zero.1 this with c | c
    · linarith
    · simp [hZ, c]
  -- s is at most 1/4
  obtain ⟨H1, hH1⟩ := hne
  have hr1 : Regular d e H1 := by simpa [tables] using hB hH1
  have dn : d ≤ n := by
    rw [← hr1.1 ⟨0, by omega⟩]; exact (card_le_univ _).trans (by simp)
  have δ0 : 0 ≤ δ := by positivity
  have δ1 : δ ≤ 1 := (div_le_one n0).2 (by exact_mod_cast dn)
  have s0 : 0 ≤ s := mul_nonneg δ0 (by linarith)
  have s1 : s ≤ 1 / 4 := by rw [hs]; nlinarith [sq_nonneg (δ - 1 / 2)]
  have Yb := Yz_le hm hmn s0 s1
  let r := m / 3
  let q := m - 2 * r
  have hr : 1 ≤ r := by omega
  let ρ : (Fin r ⊕ Fin r) ⊕ Fin q ≃ Fin m := Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  let ψ : ℝ → ℝ := fun u => D * (m * n * Real.sqrt u + u * (n + u))
  have ψ0 : ∀ u, 1 ≤ u → 0 < ψ u := by intro u hu; have : 0 < u := by linarith
                                       simp only [ψ]; positivity
  -- one placement
  have each : ∀ σ : Equiv.Perm (Fin m), ∑ H ∈ B, |tri (F δ H) (ρ.trans σ)| ≤ (∑ H ∈ B, Z H) / 9 + #B * (49 * ψ (1 + L)) := by
    intro σ
    have h := rare (tables m n d e) B hB ⟨H1, hH1⟩ (fun H => |tri (F δ H) (ρ.trans σ)| - Z H / 9) ψ (K := 6) (κ := D) (by norm_num) D0 ψ0 (by
        intro u t hu ht
        have u0 : 0 < u := by linarith
        have t0 : 0 < t := by linarith
        have a1 : Real.sqrt (t * u) ≤ t ^ 2 * Real.sqrt u := by
          rw [Real.sqrt_mul t0.le]
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have : 1 ≤ t ^ 3 := one_le_pow₀ ht
          nlinarith
        have a2 : t * u * (n + t * u) ≤ t ^ 2 * (u * (n + u)) := by
          have : 0 ≤ t * u * n * (t - 1) := by apply mul_nonneg <;> [positivity; linarith]
          nlinarith
        have a3 : (m : ℝ) * n * Real.sqrt (t * u) ≤ m * n * (t ^ 2 * Real.sqrt u) := mul_le_mul_of_nonneg_left a1 (by positivity)
        simp only [ψ]
        have := mul_le_mul_of_nonneg_left (add_le_add a3 a2) D0.le
        refine this.trans (le_of_eq (by ring))) (by
        intro u hu
        simp only [ψ]
        apply mul_le_mul_of_nonneg_left _ D0.le
        have : 0 ≤ (m : ℝ) * n * Real.sqrt u := by positivity
        have n1 : (1 : ℝ) ≤ n := by linarith
        nlinarith) (by
        intro u hu
        have u0 : 0 < u := by linarith
        have t := one m n d e r q (ρ.trans σ) u hmn hr hu
        refine le_trans (Nat.cast_le.2 (card_le_card ?_)) t
        intro H hH
        obtain ⟨h1, h2⟩ := mem_filter.1 hH
        refine mem_filter.2 ⟨h1, lt_of_le_of_lt ?_ (lt_sub_iff_add_lt.1 h2)⟩
        have Z0 : 0 ≤ Z H := abs_nonneg _
        have YZ : Ysq δ H ≤ Z H + m * n ^ 2 := by have := le_abs_self (Ysq δ H - Yz m n s); simp only [hZ]; linarith
        have su : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu
        have r1 : Real.sqrt (m * Ysq δ H * u) ≤ Real.sqrt (m * u * Z H) + m * n * Real.sqrt u := by
          apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have e1 := Real.sq_sqrt (show 0 ≤ m * u * Z H by positivity)
          have e2 := Real.sq_sqrt u0.le
          have e3 : 0 ≤ Real.sqrt (m * u * Z H) * (m * n * Real.sqrt u) := by positivity
          have e4 : (m : ℝ) * Ysq δ H * u ≤ m * (Z H + m * n ^ 2) * u := by gcongr
          calc _ ≤ _ := e4
            _ = Real.sqrt (m * u * Z H) ^ 2 + (m * n) ^ 2 * Real.sqrt u ^ 2 := by rw [e1, e2]; ring
            _ ≤ _ := by nlinarith
        have r2 : C * Real.sqrt (m * u * Z H) ≤ Z H / 9 + 9 / 4 * C ^ 2 * (u * (n + u)) := by
          rw [show m * u * Z H = (m * u) * Z H by ring, Real.sqrt_mul (by positivity)]
          have e1 := Real.sq_sqrt (show 0 ≤ (m : ℝ) * u by positivity)
          have e2 := Real.sq_sqrt Z0
          have e3 : (m : ℝ) * u ≤ u * (n + u) := by nlinarith
          have e4 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 9 / 4 * C ^ 2 by positivity)
          rw [← e1] at e4
          nlinarith [sq_nonneg (Real.sqrt (Z H) / 3 - 3 / 2 * C * Real.sqrt (m * u))]
        have r3 : (u + m) * (n + u) ≤ 2 * (u * (n + u)) + m * n * Real.sqrt u := by
          have : (m : ℝ) * n * 1 ≤ m * n * Real.sqrt u := by gcongr
          nlinarith
        have r4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add r1 (le_refl (m * n * Real.sqrt u))) r3) C0.le
        have r5 : 0 ≤ C * (u * (n + u)) := by positivity
        have r6 : 0 ≤ C ^ 2 * (m * n * Real.sqrt u) := by positivity
        simp only [ψ, hD]
        linarith)
    rw [sum_sub_distrib, ← sum_div] at h
    have e9 : (1 + 8 * (6 : ℝ)) = 49 := by norm_num
    rw [e9] at h
    linarith
  -- the average over the placements
  have mf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have avgs : ∀ H ∈ tables m n d e, (m ! : ℝ) * Z H ≤ 9 / 2 * ∑ σ : Equiv.Perm (Fin m), |tri (F δ H) (ρ.trans σ)| := by
    intro H hH
    have p := placements (F δ H) ρ
    rw [iden H hH, Fintype.card_fin, Fintype.card_fin] at p
    have m3 : (3 : ℝ) ≤ m := by exact_mod_cast h3
    have rl : (m : ℝ) - 2 ≤ 3 * r := by
      have : m ≤ 3 * r + 2 := by omega
      have : (m : ℝ) ≤ 3 * r + 2 := by exact_mod_cast this
      linarith
    have ql : (m : ℝ) ≤ 3 * q := by exact_mod_cast (show m ≤ 3 * q by omega)
    have r0 : (0 : ℝ) < r := by exact_mod_cast hr
    have q0 : (0 : ℝ) < q := by linarith
    have m1 : (0 : ℝ) < m - 1 := by linarith
    have p2 : (m : ℝ) * (m - 2) * ∑ σ : Equiv.Perm (Fin m), tri (F δ H) (ρ.trans σ) = 2 * (r * q) * m ! * (Ysq δ H - Yz m n s) := by
      apply mul_left_cancel₀ m1.ne'
      linarith
    have p3 := congrArg abs p2
    rw [abs_mul ((m : ℝ) * (m - 2)), abs_mul (2 * ((r : ℝ) * q) * (m ! : ℝ)), abs_of_nonneg (show (0 : ℝ) ≤ m * (m - 2) by nlinarith), abs_of_pos (show (0 : ℝ) < 2 * (r * q) * (m ! : ℝ) from by positivity)] at p3
    have p4 : |∑ σ : Equiv.Perm (Fin m), tri (F δ H) (ρ.trans σ)| ≤ ∑ σ : Equiv.Perm (Fin m), |tri (F δ H) (ρ.trans σ)| := abs_sum_le_sum_abs _ _
    set T := ∑ σ : Equiv.Perm (Fin m), |tri (F δ H) (ρ.trans σ)|
    have T0 : 0 ≤ T := (abs_nonneg _).trans p4
    have rq : (m : ℝ) * (m - 2) ≤ 9 * (r * q) := by nlinarith
    have p5 : 2 * (r * q) * m ! * Z H ≤ 9 * (r * q) * T := by
      change 2 * (r * q) * m ! * |Ysq δ H - Yz m n s| ≤ _
      rw [← p3]
      calc _ ≤ (m : ℝ) * (m - 2) * T := mul_le_mul_of_nonneg_left p4 (by nlinarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right rq T0
    have rq0 : (0 : ℝ) < 2 * (r * q) := by positivity
    apply le_of_mul_le_mul_left _ rq0
    linarith
  have tot : (m ! : ℝ) * ∑ H ∈ B, Z H ≤ 9 / 2 * (m ! * ((∑ H ∈ B, Z H) / 9 + #B * (49 * ψ (1 + L)))) := by
    rw [mul_sum]
    refine (sum_le_sum fun H hH => avgs H (hB hH)).trans ?_
    rw [← mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (sum_le_sum fun σ _ => each σ).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have tot2 : ∑ H ∈ B, Z H ≤ 441 * (#B * ψ (1 + L)) := by
    have : (m ! : ℝ) * ∑ H ∈ B, Z H ≤ m ! * (9 / 2 * ((∑ H ∈ B, Z H) / 9 + #B * (49 * ψ (1 + L)))) := by linarith
    have := le_of_mul_le_mul_left this mf
    linarith
  refine tot2.trans ?_
  have fin : ψ (1 + L) ≤ 3 * D * (m * n * Real.sqrt (1 + L) + L * (n + L)) := by
    simp only [ψ]
    have sl : 1 ≤ Real.sqrt (1 + L) := Real.one_le_sqrt.2 (by linarith)
    have k1 : (m : ℝ) * n * 1 ≤ m * n * Real.sqrt (1 + L) := by gcongr
    have k2 : (n : ℝ) + 1 ≤ m * n := by nlinarith
    have k3 : 0 ≤ L * L := mul_nonneg L0 L0
    have k4 : L * 1 ≤ L * n := mul_le_mul_of_nonneg_left (by linarith) L0
    have : m * n * Real.sqrt (1 + L) + (1 + L) * (n + (1 + L)) ≤ 3 * (m * n * Real.sqrt (1 + L) + L * (n + L)) := by nlinarith
    have := mul_le_mul_of_nonneg_left this D0.le
    linarith
  have := mul_le_mul_of_nonneg_left fin b0.le
  nlinarith

end DiagonalFourth
