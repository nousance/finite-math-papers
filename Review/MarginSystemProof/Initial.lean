module

public import Review.MarginSystemProof.Move
public import Review.MarginSystemProof.Scales

@[expose] public section

/-! # Lemma 5.2 -/

noncomputable section
namespace MarginSystem
open Finset MarginCost MarginSystem.Answer
open MarginGood hiding rho
open scoped Classical

lemma order_first (r L : ℕ) : gr (fun _ : Fin r => L) = 2 ^ (r * L) := by
  unfold gr
  rw [Fintype.card_pi]
  simp [ZMod.card, ← pow_mul, mul_comm]

/-- The numerical part of the lemma. -/
lemma first_scales {η ξ κ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) (hκ : 0 < κ) (Q : ℝ) :
    ∃ θ > (0 : ℝ), ∀ m k : ℕ, 1 ≤ k → (k : ℝ) ≤ θ * m →
      1 ≤ precision k m ∧ 1 ≤ rho k m ∧ Real.log m ≤ rho k m ∧ (k : ℝ) ≤ rho k m ∧ 0 < (weight k m : ℝ) ∧
      Q * rho k m ≤ ξ * weight k m / 12 / (4 * 4 ^ precision k m) ∧
      rho k m * (precision k m + 12) ≤ η * (ξ * weight k m / 12 / (4 * 4 ^ precision k m)) / 2 ∧
      rho k m * (precision k m + 12) ≤ κ * m := by
  obtain ⟨V, V2, h1, h2, h3⟩ : ∃ V : ℝ, 2 ≤ V ∧ 3264 * |Q| / ξ ≤ V ∧ 58752 / (η * ξ) ≤ V ∧ 306 / κ ≤ V :=
    ⟨max (max 2 (3264 * |Q| / ξ)) (max (58752 / (η * ξ)) (306 / κ)), by simp, by simp, by simp, by simp⟩
  refine ⟨(V ^ 32)⁻¹, by positivity, fun m k hk hm => ?_⟩
  obtain ⟨u, Vu, hu⟩ := root (by linarith) hk hm
  have u2 : 2 ≤ u := V2.trans Vu
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨a1, a2, a3⟩ := precision_pow u2 hk hu
  obtain ⟨b1, -⟩ := weight_pow u2 hk hu
  obtain ⟨c1, c2, c3, c4, -⟩ := rho_pow u2 hk hu
  rw [div_le_iff₀ (by positivity)] at h1 h2 h3
  have low : ξ * (k * u ^ 4) / 96 ≤ ξ * weight k m / 12 / (4 * 4 ^ precision k m) := by
    rw [div_div, le_div_iff₀ (by positivity)]
    calc _ ≤ ξ * (k * u ^ 4) / 96 * (12 * (4 * u ^ 4)) := by gcongr
      _ = ξ * (k * u ^ 8 / 2) := by ring
      _ ≤ _ := by gcongr
  have up : rho k m * (precision k m + 12) ≤ 306 * (k * u ^ 2) := by
    calc _ ≤ 34 * k * u * (3 * u + 6 * u) := by gcongr; linarith
      _ = _ := by ring
  have mono : ∀ j, j ≠ 0 → V ≤ u ^ j := fun j hj =>
    Vu.trans (le_self_pow₀ (by linarith) hj)
  have pos : 0 < (k : ℝ) * u ^ 2 := by positivity
  refine ⟨a1, c1, c2, c3, lt_of_lt_of_le (by positivity) b1, ?_, ?_, ?_⟩
  · refine le_trans ?_ low
    calc _ ≤ |Q| * (34 * k * u) := by
          apply mul_le_mul (le_abs_self Q) c4 (by linarith) (abs_nonneg _)
      _ = (3264 * |Q|) * (k * u) / 96 := by ring
      _ ≤ (u ^ 3 * ξ) * (k * u) / 96 := by
          have : 3264 * |Q| ≤ u ^ 3 * ξ := h1.trans (by gcongr; exact mono 3 (by norm_num))
          gcongr
      _ = _ := by ring
  · refine up.trans (le_trans ?_ (show η * (ξ * (k * u ^ 4) / 96) / 2 ≤ _ by gcongr))
    have : 58752 ≤ u ^ 2 * (η * ξ) := h2.trans (by gcongr; exact mono 2 (by norm_num))
    have := mul_le_mul_of_nonneg_right this pos.le
    nlinarith
  · refine up.trans ?_
    have : 306 ≤ u ^ 30 * κ := h3.trans (by gcongr; exact mono 30 (by norm_num))
    have := mul_le_mul_of_nonneg_right this pos.le
    rw [hu]
    calc _ ≤ _ := this
      _ = _ := by ring

theorem Answer.initial {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∀ ξ > (0 : ℝ), ∀ Q : ℝ, ∃ θ > (0 : ℝ),
    ∀ m k r : ℕ, 1 ≤ k → (k : ℝ) ≤ θ * m → r ≤ k → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ (U : Finset (Fin m)) (i₀ : Fin m) (ι : Fin r ↪ Fin m), i₀ ∉ U → (∀ l, ι l ∉ U ∧ ι l ≠ i₀) →
        ∀ I₁ I₂ I₃ : Finset (Rows U), Layout ξ U i₀ ι I₁ I₂ I₃ →
          ∀ V : Fin m → Fin r → ℚ, (∀ i l, Odd (V i l).den) → Suitable ξ k I₂ V →
            Answer.Separated (t := fun _ : Fin r => precision k m) I₂ (Q * Answer.rho k m)
              (fun i l => reduce (precision k m) (V i l)) ∧
            Answer.Good (t := fun _ : Fin r => precision k m) p (Answer.Window p (4 * ξ * m) I₁)
              (fun i l => reduce (precision k m) (V i l)) := by
  intro ξ hξ Q
  obtain ⟨l, l0, l1, lξ⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l ≤ 2 * ξ :=
    ⟨min 1 (2 * ξ), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨θ, θ0, hθ⟩ := first_scales (κ := 2 * ξ * l) hη hξ (by positivity) Q
  refine ⟨θ, θ0, fun m k r hk hm hr p p1 p2 U i₀ ι hi₀ hι I₁ I₂ I₃ _ V hV suit => ?_⟩
  obtain ⟨L1, ρ1, ρm, ρk, W0, s1, s2, s3⟩ := hθ m k hk hm
  set L := precision k m with hL
  set ρ := Answer.rho k m with hρ
  set S₀ := ξ * weight k m / 12 / (4 * 4 ^ L) with hS₀
  have S0 : 0 < S₀ := by positivity
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  -- numbering
  obtain ⟨M, hM⟩ : ∃ M, M = Fintype.card (Rows U) := ⟨_, rfl⟩
  let σ : Fin M ≃ Rows U := (Fintype.equivFinOfCardEq hM.symm).symm
  have M0 : 0 < M := by rw [hM]; exact Fintype.card_pos_iff.2 ⟨⟨i₀, hi₀⟩⟩
  have Mm : M ≤ m := by rw [hM]; simpa using Fintype.card_subtype_le fun i : Fin m => i ∉ U
  let V' : Fin M → Fin r → OddQ := fun i l => ⟨V (σ i) l, hV _ _⟩
  have sep : Separated (back σ I₂) S₀ (arr (fun _ => L) V') := by
    have := initial_separated (W := ⌈ξ * weight k m / 12⌉₊) L1 (back σ I₂) V' (by
      intro z hz u
      refine Nat.ceil_le.2 ((suit z hz u).trans (Nat.cast_le.2 ?_))
      rw [← card_map σ.symm.toEmbedding]
      apply card_le_card
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hi
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_map_of_mem _ h1, ?_⟩
      simpa [V', par_eq] using h2)
    intro z hz u
    refine le_trans ?_ (this z hz u)
    rw [hS₀]
    gcongr
    exact Nat.le_ceil _
  have arr_eq : (fun i : Fin M => (fun l => reduce L (V (σ i) l) : Grp fun _ : Fin r => L)) = arr (fun _ => L) V' := rfl
  constructor
  · rw [sep_move σ]
    intro z hz u
    exact s1.trans (sep z hz u)
  · rw [good_move σ, window_move σ]
    have G := good_of_separated (b' := Real.exp (-(η * S₀ / 2))) p0 p1' (Real.exp_pos _) sep (by
      rw [Real.log_exp]
      have := variance_lower hη p1 p2
      have : η * (1 / 2) * S₀ ≤ p * (1 - p) * S₀ := by gcongr
      have : 0 < η * S₀ := by positivity
      nlinarith) (window p (4 * ξ * m) (back σ I₁))
    intro y ω
    obtain ⟨z, hz⟩ := G y ω
    refine ⟨z, hz.trans (add_le_add_right ?_ _)⟩
    have c1 : (#(back σ I₁) : ℝ) ≤ m := by
      have : #(back σ I₁) ≤ M := by simpa using card_le_univ (back σ I₁)
      exact_mod_cast this.trans Mm
    have ms := miss_window (d := 4 * ξ * m) p0.le p1'.le l0.le l1 (back σ I₁)
    have ms' : miss p (window p (4 * ξ * m) (back σ I₁)) ≤ 2 * Real.exp (-(ρ * (L + 12))) := by
      refine ms.trans ?_
      gcongr
      have a : l ^ 2 * (#(back σ I₁) : ℝ) ≤ l * (2 * ξ) * m := by
        rw [sq]; gcongr
      nlinarith
    have b' : Real.exp (-(η * S₀ / 2)) ≤ Real.exp (-(ρ * (L + 12))) := by gcongr
    have g1 : (Fintype.card (Grp fun _ : Fin r => L) : ℝ) ≤ Real.exp (ρ * L) := by
      change gr _ ≤ _
      rw [order_first]
      have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (2 : ℝ) ^ (r * L) ≤ Real.exp 1 ^ (r * L) := by gcongr
        _ = Real.exp (r * L) := by rw [← Real.exp_natCast_mul]; push_cast; congr 1; ring
        _ ≤ _ := by
          have : (r : ℝ) ≤ ρ := le_trans (by exact_mod_cast hr) ρk
          gcongr
    have Mr : (0 : ℝ) < M := by exact_mod_cast M0
    have fin : ((M : ℝ) ^ 10)⁻¹ ≥ Real.exp (-(10 * ρ)) := by
      have : (M : ℝ) ^ 10 ≤ Real.exp (10 * ρ) := by
        have h : (M : ℝ) ≤ Real.exp ρ := by
          rw [← Real.log_le_iff_le_exp Mr]
          exact (Real.log_le_log Mr (by exact_mod_cast Mm)).trans ρm
        calc _ ≤ Real.exp ρ ^ 10 := by gcongr
          _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) this
    have three : (3 : ℝ) ≤ Real.exp (2 * ρ) := by
      have := Real.add_one_le_exp (2 * ρ); linarith
    calc _ ≤ Real.exp (ρ * L) * Real.exp (-(ρ * (L + 12))) +
          Real.exp (ρ * L) * (2 * Real.exp (-(ρ * (L + 12)))) := by
          gcongr
          exact sum_nonneg fun c _ => by split_ifs <;> [exact le_rfl; exact bits_nonneg p0.le p1'.le c]
      _ = 3 * Real.exp (-(12 * ρ)) := by
          have : Real.exp (ρ * L) * Real.exp (-(ρ * (L + 12))) = Real.exp (-(12 * ρ)) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination 3 * this
      _ ≤ Real.exp (2 * ρ) * Real.exp (-(12 * ρ)) := by gcongr
      _ = Real.exp (-(10 * ρ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := fin

end MarginSystem
