module

public import Review.BallsBothProof.Local

@[expose] public section

/-! The lower bound for one orientation, Section 8.3 of the paper. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology MeasureTheory
open scoped Classical

/-- The weight v if some event of the family T occurs, else 1. -/
def mark {n : ℕ} {ι : Type} (A : ι → Table n → Prop) (v : ℝ) (T : Finset ι) (X : Table n) : ℝ := if ∃ i ∈ T, A i X then v else 1

/-- The probability that none of the events occurs in the environment. -/
theorem none_lower {n d k : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {X₀ : Table n} {ι : Type} [Fintype ι] {S : ι → Finset G} {A : ι → Table n → Prop} {δ β : ℝ}
    (h₀ : X₀ ∈ tables n d) (hA : Admissible ρ d X₀ (fun _ => 1 / #(env ρ d X₀)) k δ β) (r : Rare ρ d X₀ S A k δ β) :
    Real.exp (-((1 + 32 * δ) * ∑ i, prEnv ρ d X₀ (A i))) ≤ prEnv ρ d X₀ (fun X => ∀ i, ¬ A i X) := by
  have p : (0 : ℝ) < #(env ρ d X₀) := by exact_mod_cast card_pos.2 ⟨X₀, env_self h₀⟩
  have w : ∀ v : ℝ, 0 < v → v ≤ 1 → Weight ρ S A (fun _ _ => False) (mark A v) v := fun v v0 v1 =>
    { pos := fun T X => by unfold mark; split_ifs <;> linarith
      one := fun X => by unfold mark; simp
      anti := fun T T' X h => by
        unfold mark
        by_cases c : ∃ i ∈ T, A i X
        · have c' : ∃ i ∈ T', A i X := by obtain ⟨i, a, b⟩ := c; exact ⟨i, h a, b⟩
          rw [ite_eq_left c, ite_eq_left c']
        · rw [ite_eq_right c]; split_ifs <;> linarith
      inert := fun i T X h => by
        unfold mark
        have : (∃ j ∈ insert i T, A j X) ↔ ∃ j ∈ T, A j X := by
          constructor
          · rintro ⟨j, a, b⟩
            rcases mem_insert.1 a with rfl | a
            · exact absurd b h
            · exact ⟨j, a, b⟩
          · rintro ⟨j, a, b⟩; exact ⟨j, mem_insert_of_mem a, b⟩
        simp only [this]
      out := fun i T X Y h o => by
        unfold mark
        have : (∃ j ∈ T, A j X) ↔ ∃ j ∈ T, A j Y := by
          refine exists_congr fun j => and_congr_right fun hj => r.only j X Y fun i' g hg e => o i' fun g' hg' e' => ?_
          rw [e] at e'; cases e'
          exact disjoint_left.1 (h j hj) hg' hg
        simp only [this]
      hit := fun _ _ _ _ h => h.elim
      sub := fun _ _ h => h.elim }
  refine le_of_forall_pos_le_add fun v v0 => ?_
  obtain ⟨v', hv', v1, v2⟩ : ∃ v' : ℝ, 0 < v' ∧ v' ≤ 1 ∧ v' ≤ v := ⟨min v 1, by positivity, min_le_right _ _, min_le_left _ _⟩
  refine (weight_lower hA r (w v' hv' v1) univ).trans ?_
  have e : ew ρ d X₀ (fun _ => 1 / #(env ρ d X₀)) (mark A v' univ) ≤ ∑ X ∈ env ρ d X₀, (1 / (#(env ρ d X₀) : ℝ)) * ((if ∀ i, ¬ A i X then (1 : ℝ) else 0) + v') := by
    refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold mark
    by_cases c : ∃ i ∈ (univ : Finset ι), A i X
    · rw [ite_eq_left c]; split_ifs <;> linarith
    · have c' : ∀ i, ¬ A i X := fun i h => c ⟨i, mem_univ _, h⟩
      rw [ite_eq_right c, ite_eq_left c']; linarith
  refine e.trans ?_
  rw [← mul_sum, sum_add_distrib, sum_ind, sum_const, nsmul_eq_mul, mul_add]
  have e2 : 1 / (#(env ρ d X₀) : ℝ) * (#(env ρ d X₀) * v') = v' := by field_simp
  have e3 : 1 / (#(env ρ d X₀) : ℝ) * cnt (env ρ d X₀) (fun X => ∀ i, ¬ A i X) = prEnv ρ d X₀ (fun X => ∀ i, ¬ A i X) := by
    unfold prEnv cnt; rw [one_div_mul_eq_div]
  rw [e2, e3]; linarith

set_option maxHeartbeats 4000000 in
/-- The lower bound for one orientation. -/
theorem lower_one {η : ℝ} (hη : 0 < η) {h : ℕ} {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n → ∀ x, |x| ≤ x₁ →
      Real.exp (-((1 + ε) * rate h n x)) ≤ BallsNormal.prob n d (fun X => ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000 ∧ 200 * δ ≤ ε := ⟨min (1 / 1000) (ε / 200), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 1000 : ℝ) (ε / 200)]⟩
  obtain ⟨ε₀, hε0, hε1⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / (600 * h) := ⟨1 / (600 * h), by positivity, le_rfl⟩
  obtain ⟨D, GE⟩ := good_env local_tail hη hf x₁ d0 (by linarith) hε0 hε1
  obtain ⟨n₁, FR⟩ := BallsGroup.frequency hη h (ε := 1 / 8) (by norm_num)
  obtain ⟨n₂, PS⟩ := BallsGroup.profile_small hη hf hε0 d0
  filter_upwards [GE, eventually_ge_atTop n₁, eventually_ge_atTop n₂, uniform_admissible (2 * h) D d0, mean_count hη hf x₁ d0 (by linarith),
    small_tail hh x₁ d0 10, width_pos, eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ), small_tail hh x₁ d0 (Real.log (1 / δ))] with
    n GE hn1 hn2 UA MC st hw n1 l1 st2 d e1 e2 x hx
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
  let freq := fun X : Table n => BallsGroup.Frequent h p ρ X
  have G0 : ∀ X, 0 ≤ guess h p f ρ (2 * L') a X := fun X => sum_nonneg fun I _ => by unfold BallsGumbel.Q; positivity
  have GE' : ∀ X₀ ∈ tables n d, freq X₀ → largest h p f ρ X₀ ≤ 2 * L' → Rare ρ d X₀ (groupsOf (h := h) ρ) (fun I X => a < BallsGroup.W h p f X I) (2 * h) δ (1 / (n : ℝ) ^ D) ∧
      |∑ I : Idx n h, prEnv ρ d X₀ (fun X => a < BallsGroup.W h p f X I) - guess h p f ρ (2 * L') a X₀| ≤ δ * guess h p f ρ (2 * L') a X₀ := by
    intro X₀ h₀ fr la
    have := GE d e1 e2 (Fin m) ρ grouped hno X₀ h₀ fr (by rw [s2]; exact la) x hx
    rw [s2, ← ha] at this; exact this
  have cc : (1 + 32 * δ) * (1 + δ) ≤ c := by rw [hc]; nlinarith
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
  let A := (tables n d).filter Ok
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
  have cA : (1 - 2 * δ) * #(tables n d) ≤ #A := by
    have e4 : (#A : ℝ) = cnt (tables n d) Ok := by simp only [A]; unfold cnt; congr!
    have : (#(tables n d) : ℝ) ≤ cnt (tables n d) Ok + cnt (tables n d) (fun X => ¬ Ok X) := by
      rw [← sum_ind, ← sum_ind, ← sum_add_distrib]
      calc (#(tables n d) : ℝ) = ∑ X ∈ tables n d, (1 : ℝ) := by simp
        _ ≤ _ := by
          refine sum_le_sum fun X _ => ?_
          by_cases b1 : Ok X <;> simp [b1]
    rw [e4]; linarith
  have Ap : (0 : ℝ) < #A := lt_of_lt_of_le (mul_pos (by linarith) tp) cA
  have Ane : A.Nonempty := card_pos.1 (by exact_mod_cast Ap)
  -- the mean of the exponent
  have mc := MC d e1 e2 ne x hx
  rw [← ha, ← hΛ] at mc
  have m1 := guess_mean (h := h) (d := d) ρ (p := p) (s := 2 * L') (a := a) (f := f) (by linarith : δ ≤ 1 / 32) d0 ((tables n d).filter Ok) (filter_subset _ _) G0 (fun X hX => by
    obtain ⟨x1, x2, x3⟩ := mem_f.1 hX
    exact (GE' X x1 x2 (by linarith)).2) ne mc
  have J := jensen Ane fun X => c * guess h p f ρ (2 * L') a X
  have c0 : 0 ≤ c := by rw [hc]; linarith
  have Y1 : (∑ X ∈ A, c * guess h p f ρ (2 * L') a X) / #A ≤ (1 + 150 * δ) * Λ := by
    rw [div_le_iff₀ Ap, ← mul_sum]
    have b1 := mul_le_mul_of_nonneg_left m1 c0
    have b3 : c * ((1 + 2 * δ) * (1 + 6 * δ)) ≤ (1 + 150 * δ) * (1 - 2 * δ) := by rw [hc]; nlinarith [mul_nonneg d0.le d0.le, mul_nonneg (mul_nonneg d0.le d0.le) d0.le]
    have b4 := mul_le_mul_of_nonneg_right b3 (mul_nonneg Λ0 tp.le)
    have b5 := mul_le_mul_of_nonneg_left cA (show 0 ≤ (1 + 150 * δ) * Λ by positivity)
    nlinarith
  let N := fun X : Table n => ∀ I : Idx n h, ¬ a < BallsGroup.W h p f X I
  have env1 : ∀ X ∈ A, Real.exp (-(c * guess h p f ρ (2 * L') a X)) ≤ prEnv ρ d X N := by
    intro X hX
    obtain ⟨x1, x2, x3⟩ := mem_f.1 hX
    obtain ⟨ra, g2⟩ := GE' X x1 x2 (by linarith)
    refine le_trans ?_ (none_lower x1 (UA (Fin m) ρ d hρ' X x1) ra)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have g3 := (abs_le.1 g2).2
    have g4 : ∑ I : Idx n h, prEnv ρ d X (fun Y => a < BallsGroup.W h p f Y I) ≤ (1 + δ) * guess h p f ρ (2 * L') a X := by linarith
    calc _ ≤ (1 + 32 * δ) * ((1 + δ) * guess h p f ρ (2 * L') a X) := mul_le_mul_of_nonneg_left g4 (by linarith)
      _ = ((1 + 32 * δ) * (1 + δ)) * guess h p f ρ (2 * L') a X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cc (G0 X)
  have S1 : 1 / 2 * #(tables n d) * Real.exp (-((1 + 150 * δ) * Λ)) ≤ cnt (tables n d) N := by
    calc _ ≤ #A * Real.exp (-((∑ X ∈ A, c * guess h p f ρ (2 * L') a X) / #A)) := by
          gcongr; nlinarith
      _ ≤ _ := J
      _ ≤ ∑ X ∈ A, prEnv ρ d X N := sum_le_sum env1
      _ ≤ ∑ X ∈ tables n d, prEnv ρ d X N := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ => prEnv_nonneg _
      _ = _ := by
          have h1 := average (d := d) ρ (fun Y => if N Y then (1 : ℝ) else 0)
          simp only [sum_ind] at h1
          rw [← h1]; rfl
  have last : cnt (tables n d) N ≤ cnt (tables n d) (fun X => ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) := by
    unfold cnt
    refine Nat.cast_le.2 (card_le_card fun X hX => ?_)
    obtain ⟨x1, x2⟩ := mem_f.1 hX
    exact mem_f.2 ⟨x1, fun I hI => (not_lt.1 (x2 ⟨I, hI⟩)).trans (by linarith)⟩
  have e5 : BallsNormal.prob n d (fun X => ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) =
    cnt (tables n d) (fun X => ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) f X I ≤ √n * level h n x) / #(tables n d) := rfl
  rw [e5, le_div_iff₀ tp, ← hΛ]
  refine le_trans ?_ (S1.trans last)
  have v2 : Real.exp (-((1 + ε) * Λ)) ≤ 1 / 2 * Real.exp (-((1 + 150 * δ) * Λ)) := by
    have k : Real.exp (-((1 + ε) * Λ)) = Real.exp (-((ε - 150 * δ) * Λ)) * Real.exp (-((1 + 150 * δ) * Λ)) := by rw [← Real.exp_add]; congr 1; ring
    have : Real.exp (-((ε - 150 * δ) * Λ)) ≤ 1 / 2 := by
      have b1 : 10 ≤ (ε - 150 * δ) * Λ := by nlinarith
      have : Real.exp (-((ε - 150 * δ) * Λ)) ≤ Real.exp (-10) := by rw [Real.exp_le_exp]; linarith
      refine this.trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (10 : ℝ); linarith
    rw [k]; exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_right v2 tp.le
  linarith

end BallsRows
