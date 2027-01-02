module

public import Review.BallsBothProof.LowerBoth
public import Review.BallsGumbelProof.Top

@[expose] public section

/-! The lower bound for both orientations: the numbers. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology MeasureTheory
open scoped Classical

/-- The mean over the good environments of the estimate from the averages. -/
lemma guess_mean {n d h : ℕ} {G : Type} [Fintype G] (ρ : Fin n → Option G) {p s a δ M : ℝ} {f : ℕ → ℝ} (hδ1 : δ ≤ 1 / 32) (hδ : 0 < δ) (A : Finset (Table n)) (hA : A ⊆ tables n d)
    (G0 : ∀ X, 0 ≤ guess h p f ρ s a X)
    (hg : ∀ X ∈ A, |∑ I : Idx n h, prEnv ρ d X (fun Y => a < BallsGroup.W h p f Y I) - guess h p f ρ s a X| ≤ δ * guess h p f ρ s a X)
    (ne : (tables n d).Nonempty) (hM : ∑ I : Idx n h, BallsNormal.prob n d (fun X => a < BallsGroup.W h p f X I) ≤ M) :
    ∑ X ∈ A, guess h p f ρ s a X ≤ (1 + 2 * δ) * (M * #(tables n d)) := by
  have tp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  have one : ∀ X ∈ A, guess h p f ρ s a X ≤ (1 + 2 * δ) * ∑ I : Idx n h, prEnv ρ d X (fun Y => a < BallsGroup.W h p f Y I) := by
    intro X hX
    have := (abs_le.1 (hg X hX)).1
    have b : (1 - δ) * guess h p f ρ s a X ≤ ∑ I : Idx n h, prEnv ρ d X (fun Y => a < BallsGroup.W h p f Y I) := by linarith
    have c := mul_le_mul_of_nonneg_left b (show 0 ≤ 1 + 2 * δ by linarith)
    have e : 1 ≤ (1 + 2 * δ) * (1 - δ) := by nlinarith
    have := mul_le_mul_of_nonneg_right e (G0 X)
    linarith
  have av : ∀ I : Idx n h, ∑ X ∈ tables n d, prEnv ρ d X (fun Y => a < BallsGroup.W h p f Y I) = BallsNormal.prob n d (fun X => a < BallsGroup.W h p f X I) * #(tables n d) := by
    intro I
    have h1 := average (d := d) ρ (fun Y => if a < BallsGroup.W h p f Y I then (1 : ℝ) else 0)
    simp only [sum_ind] at h1
    have e1 : BallsNormal.prob n d (fun X => a < BallsGroup.W h p f X I) = cnt (tables n d) (fun X => a < BallsGroup.W h p f X I) / #(tables n d) := rfl
    rw [e1, div_mul_cancel₀ _ tp.ne', ← h1]; rfl
  calc _ ≤ ∑ X ∈ A, (1 + 2 * δ) * ∑ I : Idx n h, prEnv ρ d X (fun Y => a < BallsGroup.W h p f Y I) := sum_le_sum one
    _ ≤ ∑ X ∈ tables n d, (1 + 2 * δ) * ∑ I : Idx n h, prEnv ρ d X (fun Y => a < BallsGroup.W h p f Y I) :=
        sum_le_sum_of_subset_of_nonneg hA fun X _ _ => mul_nonneg (by linarith) (sum_nonneg fun _ _ => prEnv_nonneg _)
    _ = (1 + 2 * δ) * ((∑ I : Idx n h, BallsNormal.prob n d (fun X => a < BallsGroup.W h p f X I)) * #(tables n d)) := by
        rw [← mul_sum, sum_comm, sum_congr rfl fun I _ => av I, sum_mul]
    _ ≤ _ := by gcongr

set_option maxHeartbeats 4000000 in
/-- The lower bound for both orientations. -/
theorem lower_both (T : LocalTail) {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → ∀ x, |x| ≤ x₁ →
      Real.exp (-((2 + ε) * rate h n x)) ≤ BallsNormal.prob n d (fun X => (∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) ∧
        ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f (flip X) I ≤ √n * level h n x) := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000 ∧ 200 * δ ≤ ε := ⟨min (1 / 1000) (ε / 200), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 1000 : ℝ) (ε / 200)]⟩
  obtain ⟨ε₀, hε0, hε1⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / (600 * h) := ⟨1 / (600 * h), by positivity, le_rfl⟩
  obtain ⟨D, GE⟩ := good_env T hη hf x₁ d0 (by linarith) hε0 hε1
  obtain ⟨n₁, FR⟩ := BallsGroup.frequency hη h (ε := 1 / 8) (by norm_num)
  obtain ⟨n₂, PS⟩ := BallsGroup.profile_small hη hf hε0 d0
  have lw : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-weight n) * (n : ℝ) ^ h ≤ 1 / 8 := by
    have L := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [L.eventually_ge_atTop (h + 3 : ℝ), eventually_ge_atTop 1] with n hn n1
    simp only [Function.comp] at hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    have e : (n : ℝ) ^ h = Real.exp (h * Real.log n) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [e, mul_assoc, ← Real.exp_add]
    have : -weight n + h * Real.log n ≤ -9 := by unfold weight; nlinarith
    have b : Real.exp (-weight n + h * Real.log n) ≤ Real.exp (-9) := Real.exp_le_exp.2 this
    have c : Real.exp (-9) ≤ 1 / 16 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (9 / 2 : ℝ)
      have e2 : Real.exp 9 = Real.exp (9 / 2) * Real.exp (9 / 2) := by rw [← Real.exp_add]; norm_num
      rw [e2]; nlinarith
    linarith
  filter_upwards [GE, eventually_ge_atTop n₁, eventually_ge_atTop n₂, lw, tilt_Q hη hf x₁ (2 * h) D d0 hε0, tilt_J hη hf x₁ (2 * h) D d0 hε0 hε1, mean_count hη hf x₁ d0 (by linarith),
    small_tail hh x₁ d0 10, width_pos, eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ), small_tail hh x₁ d0 (Real.log (1 / δ))] with
    n GE hn1 hn2 lw TQ TJ MC st hw n1 l1 st2 d e1 e2 x hx
  simp only [Function.comp] at l1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have dn : d ≤ n := by
    have : (d : ℝ) ≤ n := e2.trans (by nlinarith)
    exact_mod_cast this
  have ne : (tables n d).Nonempty := BallsGumbel.tables_nonempty dn
  have tp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  obtain ⟨m, ρ, hρ, hJρ⟩ := groups_exist hw.1 (∅ : Finset (Fin n)) (by simpa using (Nat.le_add_right _ _).trans hw.2)
  have hno : ∀ i, ρ i ≠ none := fun i e => by simpa using (hJρ i).1 e
  have grouped : BallsGroup.Grouped (BallsGroup.width n) ρ := hρ
  have hρ' : ∀ g, 1 ≤ size ρ g ∧ size ρ g ≤ BallsTilt.size n + 1 := fun g => by
    have e : BallsTilt.size n = BallsGroup.width n := rfl
    have := hw.1
    rw [e]; rcases hρ g with h | h <;> omega
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = rate h n x := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; exact rate_nonneg h n x
  obtain ⟨L', hL'⟩ : ∃ L', L' = ε₀ * √(n * Real.log n) := ⟨_, rfl⟩
  have L0 : 0 < L' := by rw [hL']; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = √n * level h n x - ramp n := ⟨_, rfl⟩
  have R0 : 0 < ramp n := by unfold ramp; positivity
  have w0 : 0 ≤ weight n := sq_nonneg _
  have aR : a + ramp n = √n * level h n x := by rw [ha]; ring
  have s2 : 2 * ε₀ * √(n * Real.log n) = 2 * L' := by rw [hL']; ring
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 40 * δ := ⟨_, rfl⟩
  let p : ℝ := d / n
  let g := damp h p f ρ Λ L'
  let j := fun X : Table n => Real.exp (-(c * guess h p f ρ (2 * L') a X))
  let q := fun X : Table n => Real.exp (-penalty h Λ (weight n) (ramp n) a (BallsGroup.W h p f X))
  let Vi := fun X : Table n => ∃ I : Idx n h, a + ramp n ≤ BallsGroup.W h p f X I
  let freq := fun X : Table n => BallsGroup.Frequent h p ρ X
  have G0 : ∀ X, 0 ≤ guess h p f ρ (2 * L') a X := fun X => sum_nonneg fun I _ => by unfold BallsGumbel.Q; positivity
  have g0 : ∀ X, 0 < g X := fun X => Real.exp_pos _
  have g1 : ∀ X, g X ≤ 1 := fun X => by
    simp only [g, damp]; rw [Real.exp_le_one_iff]
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 10 by norm_num) Λ0) (clip_nonneg (largest h p f ρ X / L' - 1)); linarith
  have q0 : ∀ X, 0 < q X := fun X => Real.exp_pos _
  have q1 : ∀ X, q X ≤ 1 := fun X => by
    simp only [q]; rw [Real.exp_le_one_iff]; linarith [penalty_nonneg (h := h) (R := ramp n) (a := a) Λ0 w0 (BallsGroup.W h p f X)]
  have j0 : ∀ X, 0 < j X := fun X => Real.exp_pos _
  have j1 : ∀ X, j X ≤ 1 := fun X => by
    simp only [j]; rw [Real.exp_le_one_iff]; linarith [mul_nonneg (show 0 ≤ c by rw [hc]; linarith) (G0 X)]
  have GE' : ∀ X₀ ∈ tables n d, freq X₀ → largest h p f ρ X₀ ≤ 2 * L' → Rare ρ d X₀ (groupsOf (h := h) ρ) (fun I X => a < BallsGroup.W h p f X I) (2 * h) δ (1 / (n : ℝ) ^ D) ∧
      |∑ I : Idx n h, prEnv ρ d X₀ (fun X => a < BallsGroup.W h p f X I) - guess h p f ρ (2 * L') a X₀| ≤ δ * guess h p f ρ (2 * L') a X₀ := by
    intro X₀ h₀ fr la
    have := GE d e1 e2 (Fin m) ρ grouped hno X₀ h₀ fr (by rw [s2]; exact la) x hx
    rw [s2, ← ha] at this; exact this
  have cI : (Fintype.card (Idx n h) : ℝ) ≤ (n : ℝ) ^ h := by
    rw [Fintype.card_finset_len, Fintype.card_fin]; exact_mod_cast Nat.choose_le_pow n h
  have lw' : 2 * Real.exp (-weight n) * Fintype.card (Idx n h) ≤ 1 / 8 := le_trans (by gcongr) lw
  have AQ : ∀ X₀ ∈ tables n d, Admissible ρ d X₀ (tiltBy ρ d X₀ fun X => g (flip X) * q (flip X)) (2 * h) δ (1 / (n : ℝ) ^ D) := fun X₀ h₀ => by
    have := TQ d e1 e2 (Fin m) ρ hρ' X₀ h₀ x a hx
    rw [← hΛ, ← hL'] at this; exact this
  have AJ : ∀ X₀ ∈ tables n d, Admissible ρ d X₀ (tiltBy ρ d X₀ fun X => g (flip X) * j (flip X)) (2 * h) δ (1 / (n : ℝ) ^ D) := fun X₀ h₀ => by
    have := TJ d e1 e2 (Fin m) ρ hρ' hno X₀ h₀ x c hx (by rw [hc]; linarith) (by rw [hc]; linarith)
    rw [← hΛ, ← hL', s2, ← ha] at this; exact this
  have cc : (1 + 32 * δ) * (1 + δ) ≤ c := by rw [hc]; nlinarith
  have B := side_step (F := fun X => g (flip X) * q (flip X)) (p := p) (f := f) (s := 2 * L') (a := a) (θ := 1 / 8) hno w0 R0 Λ0 L0 (show 0 ≤ c by rw [hc]; linarith)
    (fun X => mul_pos (g0 _) (q0 _)) (fun X => mul_le_one₀ (g1 _) (q0 _).le (q1 _)) freq Vi (fun X => Iff.rfl) d0 cc (by norm_num) lw' AQ GE'
  have C := side_step (F := fun X => g (flip X) * j (flip X)) (p := p) (f := f) (s := 2 * L') (a := a) (θ := 1 / 8) hno w0 R0 Λ0 L0 (show 0 ≤ c by rw [hc]; linarith)
    (fun X => mul_pos (g0 _) (j0 _)) (fun X => mul_le_one₀ (g1 _) (j0 _).le (j1 _)) freq Vi (fun X => Iff.rfl) d0 cc (by norm_num) lw' AJ GE'
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(10 * Λ)) * #(tables n d) + cnt (tables n d) fun X => ¬ freq X := ⟨_, rfl⟩
  have fin := two_sides (n := n) (d := d) (g := g) (j := j) (q := q) (Vi := Vi) (θ := 1 / 8) (E := E) (by norm_num) (fun X => (g0 X).le) g1 (fun X => (q0 X).le) q1
    (by rw [hE]; exact B.1) (by rw [hE]; exact C.1) (by rw [hE]; exact B.2)
  -- the errors
  have t1 := (st x hx).1
  have t2 := (st x hx).2
  have t3 := (st2 x hx).1
  rw [← hΛ] at t1 t2 t3
  have fr0 := FR n d hn1 e1 e2 (Fin m) ρ grouped
  have ef : BallsNormal.prob n d (fun X => ¬ BallsGroup.Frequent h (d / n) ρ X) = cnt (tables n d) (fun X => ¬ freq X) / #(tables n d) := rfl
  have fr1 : cnt (tables n d) (fun X => ¬ freq X) ≤ Real.exp (-(10 * Λ)) * #(tables n d) := by
    rw [ef, div_le_iff₀ tp] at fr0
    refine fr0.trans ?_
    gcongr
  have E1 : E ≤ 2 * (Real.exp (-(10 * Λ)) * #(tables n d)) := by rw [hE]; linarith
  have small10 : Real.exp (-(10 * Λ)) ≤ δ := by
    have : Λ * 1 ≤ 10 * Λ := by linarith
    have a1 : -(10 * Λ) ≤ Real.log δ := by
      rw [one_div, Real.log_inv] at t3
      have : δ * Λ ≤ Λ := by nlinarith
      linarith
    calc _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 a1
      _ = δ := Real.exp_log d0
  -- the good tables
  let Ok := fun X : Table n => freq X ∧ largest h p f ρ X ≤ L'
  let A := (tables n d).filter fun X => Ok X ∧ Ok (flip X)
  have bad1 : cnt (tables n d) (fun X => ¬ Ok X) ≤ 2 * δ * #(tables n d) := by
    have ps := PS n d hn2 e1 e2 (Fin m) ρ grouped
    have e3 : BallsNormal.prob n d (fun X => ∃ I ∈ BallsGroup.places ρ h, ε₀ * Real.sqrt (n * Real.log n) < |BallsGroup.M h (d / n) f ρ X I|) =
      cnt (tables n d) (fun X => ∃ I ∈ BallsGroup.places ρ h, ε₀ * Real.sqrt (n * Real.log n) < |BallsGroup.M h (d / n) f ρ X I|) / #(tables n d) := rfl
    rw [e3, div_le_iff₀ tp] at ps
    have un : cnt (tables n d) (fun X => ¬ Ok X) ≤ cnt (tables n d) (fun X => ¬ freq X) +
        cnt (tables n d) (fun X => ∃ I ∈ BallsGroup.places ρ h, ε₀ * Real.sqrt (n * Real.log n) < |BallsGroup.M h (d / n) f ρ X I|) := by
      rw [← sum_ind, ← sum_ind, ← sum_ind, ← sum_add_distrib]
      refine sum_le_sum fun X _ => ?_
      by_cases b1 : freq X
      · by_cases b2 : largest h p f ρ X ≤ L'
        · rw [ite_eq_right (not_not.2 (⟨b1, b2⟩ : Ok X))]; positivity
        · have : ∃ I ∈ BallsGroup.places ρ h, ε₀ * Real.sqrt (n * Real.log n) < |BallsGroup.M h (d / n) f ρ X I| := by
            by_contra q; push Not at q
            refine b2 ?_
            unfold largest
            refine Real.iSup_le (fun I => ?_) L0.le
            rw [hL']; exact q I.1 (mem_filter.2 ⟨mem_univ _, I.2, fun i _ => hno i⟩)
          rw [ite_eq_left this]
          split_ifs <;> norm_num
      · rw [ite_eq_left b1]
        split_ifs <;> norm_num
    have := mul_le_mul_of_nonneg_right small10 tp.le
    linarith
  have bad2 : cnt (tables n d) (fun X => ¬ Ok (flip X)) = cnt (tables n d) (fun X => ¬ Ok X) := by
    rw [← sum_ind, ← sum_ind]; exact sum_flip (fun X => if ¬ Ok X then (1 : ℝ) else 0)
  have cA : (1 - 4 * δ) * #(tables n d) ≤ #A := by
    have e4 : (#A : ℝ) = cnt (tables n d) (fun X => Ok X ∧ Ok (flip X)) := by simp only [A]; unfold cnt; congr!
    have : (#(tables n d) : ℝ) ≤ cnt (tables n d) (fun X => Ok X ∧ Ok (flip X)) + cnt (tables n d) (fun X => ¬ Ok X) + cnt (tables n d) (fun X => ¬ Ok (flip X)) := by
      rw [← sum_ind, ← sum_ind, ← sum_ind, ← sum_add_distrib, ← sum_add_distrib]
      calc (#(tables n d) : ℝ) = ∑ X ∈ tables n d, (1 : ℝ) := by simp
        _ ≤ _ := by
          refine sum_le_sum fun X _ => ?_
          by_cases b1 : Ok X <;> by_cases b2 : Ok (flip X) <;> simp [b1, b2]
    rw [e4]; rw [bad2] at this; linarith
  have Ap : (0 : ℝ) < #A := lt_of_lt_of_le (mul_pos (by linarith) tp) cA
  have Ane : A.Nonempty := card_pos.1 (by exact_mod_cast Ap)
  -- the mean of the exponent
  have mc := MC d e1 e2 ne x hx
  rw [← ha, ← hΛ] at mc
  have m1 := guess_mean (h := h) (d := d) ρ (p := p) (s := 2 * L') (a := a) (f := f) (by linarith : δ ≤ 1 / 32) d0 ((tables n d).filter Ok) (filter_subset _ _) G0 (fun X hX => by
    obtain ⟨x1, x2, x3⟩ := mem_f.1 hX
    exact (GE' X x1 x2 (by linarith)).2) ne mc
  have ga : ∑ X ∈ A, guess h p f ρ (2 * L') a X ≤ ∑ X ∈ (tables n d).filter Ok, guess h p f ρ (2 * L') a X := by
    refine sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => G0 X
    obtain ⟨x1, x2, -⟩ := mem_f.1 hX
    exact mem_f.2 ⟨x1, x2⟩
  have gb : ∑ X ∈ A, guess h p f ρ (2 * L') a (flip X) ≤ ∑ X ∈ (tables n d).filter Ok, guess h p f ρ (2 * L') a X := by
    have : ∑ X ∈ A, guess h p f ρ (2 * L') a (flip X) = ∑ X ∈ A, guess h p f ρ (2 * L') a X := by
      have t : ∀ X ∈ A, flip X ∈ A := fun X hX => by
        obtain ⟨x1, x2, x3⟩ := mem_f.1 hX
        have r := (mem_filter.1 x1).2
        exact mem_f.2 ⟨mem_filter.2 ⟨mem_univ _, r.2, r.1⟩, x3, x2⟩
      exact sum_bij' (fun X _ => flip X) (fun X _ => flip X) t t (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
    rw [this]; exact ga
  have J := jensen Ane fun X => c * guess h p f ρ (2 * L') a (flip X) + c * guess h p f ρ (2 * L') a X
  have Y1 : (∑ X ∈ A, (c * guess h p f ρ (2 * L') a (flip X) + c * guess h p f ρ (2 * L') a X)) / #A ≤ (2 + 150 * δ) * Λ := by
    rw [div_le_iff₀ Ap, sum_add_distrib, ← mul_sum, ← mul_sum]
    have c0 : 0 ≤ c := by rw [hc]; linarith
    have b1 := mul_le_mul_of_nonneg_left (ga.trans m1) c0
    have b2 := mul_le_mul_of_nonneg_left (gb.trans m1) c0
    have b3 : 2 * (c * ((1 + 2 * δ) * (1 + 6 * δ))) ≤ (2 + 150 * δ) * (1 - 4 * δ) := by rw [hc]; nlinarith [mul_nonneg d0.le d0.le, mul_nonneg (mul_nonneg d0.le d0.le) d0.le]
    have b4 := mul_le_mul_of_nonneg_right b3 (mul_nonneg Λ0 tp.le)
    have b5 := mul_le_mul_of_nonneg_left cA (show 0 ≤ (2 + 150 * δ) * Λ by positivity)
    nlinarith
  have S1 : 1 / 2 * #(tables n d) * Real.exp (-((2 + 150 * δ) * Λ)) ≤ ∑ X ∈ tables n d, (g (flip X) * j (flip X)) * (g X * j X) := by
    calc _ ≤ #A * Real.exp (-((∑ X ∈ A, (c * guess h p f ρ (2 * L') a (flip X) + c * guess h p f ρ (2 * L') a X)) / #A)) := by
          gcongr; nlinarith
      _ ≤ _ := J
      _ = ∑ X ∈ A, (g (flip X) * j (flip X)) * (g X * j X) := by
          refine sum_congr rfl fun X hX => ?_
          obtain ⟨-, x2, x3⟩ := mem_f.1 hX
          have gg : ∀ Y, Ok Y → g Y = 1 := fun Y hY => by
            have : largest h p f ρ Y / L' - 1 ≤ 0 := by
              have := (div_le_one L0).2 hY.2; linarith
            simp only [g, damp]
            have e : clip (largest h p f ρ Y / L' - 1) = 0 := by unfold clip; rw [max_eq_left this]; simp
            rw [e]; simp
          rw [gg _ x2, gg _ x3, one_mul, one_mul]
          simp only [j]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ => mul_nonneg (mul_nonneg (g0 _).le (j0 _).le) (mul_nonneg (g0 _).le (j0 _).le)
  have last : cnt (tables n d) (fun X => ¬ Vi X ∧ ¬ Vi (flip X)) ≤ cnt (tables n d) (fun X => (∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) ∧
        ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f (flip X) I ≤ √n * level h n x) := by
    unfold cnt
    refine Nat.cast_le.2 (card_le_card fun X hX => ?_)
    obtain ⟨x1, x2, x3⟩ := mem_f.1 hX
    refine mem_f.2 ⟨x1, fun I hI => ?_, fun I hI => ?_⟩
    · by_contra q; push Not at q; exact x2 ⟨⟨I, hI⟩, by rw [aR]; exact q.le⟩
    · by_contra q; push Not at q; exact x3 ⟨⟨I, hI⟩, by rw [aR]; exact q.le⟩
  have e5 : BallsNormal.prob n d (fun X => (∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) ∧
        ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f (flip X) I ≤ √n * level h n x) = cnt (tables n d) (fun X => (∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) ∧
        ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f (flip X) I ≤ √n * level h n x) / #(tables n d) := rfl
  rw [e5, le_div_iff₀ tp, ← hΛ]
  refine le_trans ?_ last
  refine le_trans ?_ fin
  -- numbers
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (-((2 + 150 * δ) * Λ)) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; exact Real.exp_pos _
  have v1 : Real.exp (-(10 * Λ)) ≤ u / 100 := by
    have k : Real.exp (-(10 * Λ)) = Real.exp (-((10 - (2 + 150 * δ)) * Λ)) * u := by rw [hu, ← Real.exp_add]; congr 1; ring
    have : Real.exp (-((10 - (2 + 150 * δ)) * Λ)) ≤ 1 / 100 := by
      have : Real.exp (-((10 - (2 + 150 * δ)) * Λ)) ≤ Real.exp (-(Λ)) := by rw [Real.exp_le_exp]; nlinarith
      refine this.trans ?_
      have big : 1000 ≤ Λ := by nlinarith
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp Λ; linarith
    rw [k]; nlinarith
  have v2 : Real.exp (-((2 + ε) * Λ)) ≤ u / 8 := by
    have k : Real.exp (-((2 + ε) * Λ)) = Real.exp (-((ε - 150 * δ) * Λ)) * u := by rw [hu, ← Real.exp_add]; congr 1; ring
    have : Real.exp (-((ε - 150 * δ) * Λ)) ≤ 1 / 8 := by
      have b1 : 10 ≤ (ε - 150 * δ) * Λ := by nlinarith
      have : Real.exp (-((ε - 150 * δ) * Λ)) ≤ Real.exp (-10) := by rw [Real.exp_le_exp]; linarith
      refine this.trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (10 : ℝ); linarith
    rw [k]; nlinarith
  rw [← hu] at S1
  have w1 := mul_le_mul_of_nonneg_right v1 tp.le
  have w2 := mul_le_mul_of_nonneg_right v2 tp.le
  have w3 := mul_pos u0 tp
  nlinarith

end BallsRows
