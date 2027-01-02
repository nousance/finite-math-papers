module

public import Review.BallsBothProof.MeanCount

@[expose] public section

/-! In a good environment the active indices are rare, and the estimate from the averages is close to their mean number. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology MeasureTheory
open BallsAbs (Nb)
open scoped Classical

/-- A lower bound for the normal tail at thresholds of order sqrt(log n). -/
lemma Q_lower (C : ℝ) (hC : 1 ≤ C) : ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t, 1 ≤ t → t ≤ C * √(Real.log n) → 1 / (n : ℝ) ^ A ≤ BallsGumbel.Q t := by
  obtain ⟨A, hA⟩ := exists_nat_ge (C ^ 2 / 2 + 1)
  refine ⟨A, ?_⟩
  filter_upwards [BallsTilt.ev_log (√(2 * Real.pi) * (2 * C)) 1 (s := 1) one_pos, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ), eventually_ge_atTop 1] with n h1 l1 n1 t t1 t2
  simp only [Function.comp] at l1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have t0 : 0 < t := by linarith
  have q0 : 0 ≤ BallsGumbel.Q t := by unfold BallsGumbel.Q; positivity
  have sl : √(Real.log n) ≤ Real.log n := Real.sqrt_le_self_iff.2 (Or.inr l1)
  have ll := Real.sq_sqrt (show 0 ≤ Real.log n by linarith)
  have tl : t ≤ C * Real.log n := t2.trans (by gcongr)
  have tt : t ^ 2 / 2 ≤ C ^ 2 / 2 * Real.log n := by
    have : t ^ 2 ≤ (C * √(Real.log n)) ^ 2 := pow_le_pow_left₀ t0.le t2 2
    rw [mul_pow, ll] at this; linarith
  have m := (BallsGumbel.mills t0).2
  have m2 : BallsGumbel.phi t / t ≤ 2 * BallsGumbel.Q t := by
    refine m.trans ?_
    gcongr
    have : 1 / t ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  rw [div_le_iff₀ t0] at m2
  have ph : (√(2 * Real.pi))⁻¹ * ((n : ℝ) ^ (C ^ 2 / 2 : ℝ))⁻¹ ≤ BallsGumbel.phi t := by
    unfold BallsGumbel.phi
    rw [Real.rpow_def_of_pos n0, ← Real.exp_neg]
    gcongr; linarith
  have pi0 : 0 < √(2 * Real.pi) := by positivity
  rw [pow_one, Real.rpow_one] at h1
  have np : (n : ℝ) ^ (C ^ 2 / 2 : ℝ) * n ≤ (n : ℝ) ^ A := by
    rw [← Real.rpow_natCast (n : ℝ) A]
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add n0]
    exact Real.rpow_le_rpow_of_exponent_le n1' hA
  rw [div_le_iff₀ (by positivity)]
  have w : 0 < (n : ℝ) ^ (C ^ 2 / 2 : ℝ) := by positivity
  have k : 1 ≤ √(2 * Real.pi) * (n : ℝ) ^ (C ^ 2 / 2 : ℝ) * (2 * BallsGumbel.Q t * t) := by
    calc (1 : ℝ) = √(2 * Real.pi) * (n : ℝ) ^ (C ^ 2 / 2 : ℝ) * ((√(2 * Real.pi))⁻¹ * ((n : ℝ) ^ (C ^ 2 / 2 : ℝ))⁻¹) := by field_simp
      _ ≤ √(2 * Real.pi) * (n : ℝ) ^ (C ^ 2 / 2 : ℝ) * (2 * BallsGumbel.Q t * t) := mul_le_mul_of_nonneg_left (ph.trans m2) (by positivity)
  calc (1 : ℝ) ≤ √(2 * Real.pi) * (n : ℝ) ^ (C ^ 2 / 2 : ℝ) * (2 * BallsGumbel.Q t * t) := k
    _ ≤ √(2 * Real.pi) * (n : ℝ) ^ (C ^ 2 / 2 : ℝ) * (2 * BallsGumbel.Q t * (C * Real.log n)) := by gcongr
    _ = BallsGumbel.Q t * ((n : ℝ) ^ (C ^ 2 / 2 : ℝ) * (√(2 * Real.pi) * (2 * C) * Real.log n)) := by ring
    _ ≤ BallsGumbel.Q t * ((n : ℝ) ^ (C ^ 2 / 2 : ℝ) * n) := by gcongr
    _ ≤ _ := by gcongr

variable {n h : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G}

lemma groupsOf_card (I : Idx n h) : #(groupsOf ρ I) ≤ h := by
  have : (groupsOf ρ I).map Function.Embedding.some ⊆ I.1.image ρ := by
    intro o ho
    obtain ⟨g, hg, rfl⟩ := mem_map.1 ho
    obtain ⟨i, hi, e⟩ := (mem_filter.1 hg).2
    exact mem_image.2 ⟨i, hi, e⟩
  calc _ = #((groupsOf ρ I).map Function.Embedding.some) := (card_map _).symm
    _ ≤ #(I.1.image ρ) := card_le_card this
    _ ≤ #I.1 := card_image_le
    _ = h := I.2

lemma nb_card (hh : 1 ≤ h) {κ : ℕ} (hρ : ∀ g, size ρ g ≤ κ) (hn : ∀ i, ρ i ≠ none) (I : Idx n h) : #(Nb (groupsOf ρ) I) ≤ h * (κ * n ^ (h - 1)) := by
  have sub : Nb (groupsOf ρ) I ⊆ I.1.biUnion fun j => ({J : Idx n h | ∃ i ∈ J.1, ρ i = ρ j} : Finset (Idx n h)) := by
    intro J hJ
    unfold Nb at hJ
    simp only [mem_filter, mem_univ, true_and] at hJ
    have hJ' := hJ
    rcases hJ' with e | nd
    · obtain ⟨i, hi⟩ : I.1.Nonempty := card_pos.1 (by rw [I.2]; omega)
      exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, i, by rw [e]; exact hi, rfl⟩⟩
    · rw [not_disjoint_iff] at nd
      obtain ⟨g, h1, h2⟩ := nd
      obtain ⟨i, hi, e⟩ := (mem_filter.1 h1).2
      obtain ⟨i', hi', e'⟩ := (mem_filter.1 h2).2
      exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, i', hi', e'.trans e.symm⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _i ∈ I.1, κ * n ^ (h - 1) := sum_le_sum fun j _ => by
        refine meet_card hh j ?_
        obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (hn j)
        rw [hg]; exact hρ g
    _ = _ := by rw [sum_const, I.2, smul_eq_mul]

lemma W_rows {p : ℝ} {f : ℕ → ℝ} (I : Idx n h) (X Y : Table n) (hXY : ∀ i ∈ I.1, X i = Y i) : BallsGroup.W h p f X I = BallsGroup.W h p f Y I := by
  unfold BallsGroup.W
  refine sum_congr rfl fun j _ => ?_
  congr 1; congr 1; exact filter_congr fun i hi => by rw [hXY i hi]

/-- Probabilities in a good environment: the conditions for the weight, and the estimate of their sum. -/
theorem good_env (T : LocalTail) {η : ℝ} (hη : 0 < η) {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) (x₁ : ℝ) {δ ε₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 32)
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1 / (600 * h)) : ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    ∀ (G : Type) [Fintype G] (ρ : Fin n → Option G), BallsGroup.Grouped (BallsGroup.width n) ρ → (∀ i, ρ i ≠ none) → ∀ X₀ ∈ tables n d,
      BallsGroup.Frequent h (d / n) ρ X₀ → largest h (d / n) f ρ X₀ ≤ 2 * ε₀ * √(n * Real.log n) → ∀ x, |x| ≤ x₁ →
        Rare ρ d X₀ (groupsOf (h := h) ρ) (fun I X => √n * level h n x - ramp n < BallsGroup.W h (d / n) f X I) (2 * h) δ (1 / (n : ℝ) ^ D) ∧
        |∑ I : Idx n h, prEnv ρ d X₀ (fun X => √n * level h n x - ramp n < BallsGroup.W h (d / n) f X I) - guess h (d / n) f ρ (2 * ε₀ * √(n * Real.log n)) (√n * level h n x - ramp n) X₀| ≤
          δ * guess h (d / n) f ρ (2 * ε₀ * √(n * Real.log n)) (√n * level h n x - ramp n) X₀ := by
  have hh : 1 ≤ h := by have := BallsNormal.nonaffine_two hf; omega
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨n₀, T⟩ := T hη hf (6 * h) hδ
  obtain ⟨A, QL⟩ := Q_lower (6 * h) (by linarith)
  refine ⟨A + 1, ?_⟩
  have L := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / δ)
  filter_upwards [QL, eventually_ge_atTop n₀, phi_small hh x₁ hε0 hε1, level_facts hh x₁ 1, L.eventually_ge_atTop 1, eventually_ge_atTop 1, big, BallsTilt.size_le,
    BallsTilt.ev_log (4 * h / δ) 1 (s := 1 / 2 - 1 / 100) (by norm_num)] with n QL hn ph lf l1 n1 nb sl lg d d1 d2 G _ ρ hρ hno X₀ h₀ fr lar x hx
  simp only [Function.comp] at l1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  obtain ⟨m, ⟨m1, m4⟩, m2, m3⟩ := ph x hx
  obtain ⟨y, hy⟩ : ∃ y, y = √(Real.log n) := ⟨_, rfl⟩
  have y1 : 1 ≤ y := by rw [hy]; exact Real.one_le_sqrt.2 l1
  have sn : √(n * Real.log n) = √n * y := by rw [Real.sqrt_mul n0.le, hy]
  have r0 : 0 ≤ ramp n := by unfold ramp; positivity
  have e1 : ε₀ ≤ 1 := hε1.trans (by rw [div_le_one (by positivity)]; linarith)
  have up : level h n x ≤ 4 * h * y := by
    refine (lf.2.2 x hx).2.trans ?_
    rw [Real.sqrt_mul (by linarith), ← hy]
    have : √(2 * h - 1 : ℝ) ≤ 2 * h := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = √n * level h n x - ramp n := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * ε₀ * √(n * Real.log n) := ⟨_, rfl⟩
  rw [← ha, ← hs] at m2 ⊢
  rw [← hs] at lar
  have hsy : s = (2 * ε₀ * y) * √n := by rw [hs, sn]; ring
  have Mb : ∀ I : Idx n h, |avgOf h (d / n) f ρ X₀ I| ≤ s := fun I => (largest_ge _ f X₀ I).trans lar
  let t : Idx n h → ℝ := fun I => (a - avgOf h (d / n) f ρ X₀ I) / √n
  have t1 : ∀ I, m ≤ t I := fun I => by
    simp only [t]; rw [le_div_iff₀ s0]; linarith [(abs_le.1 (Mb I)).2]
  have t2 : ∀ I, t I ≤ 6 * h * y := fun I => by
    simp only [t]; rw [div_le_iff₀ s0]
    have := (abs_le.1 (Mb I)).1
    rw [hsy] at this
    rw [ha]
    have z1 : √n * level h n x ≤ √n * (4 * h * y) := by gcongr
    have z2 : 2 * ε₀ * y * √n ≤ 2 * h * y * √n := by gcongr; linarith
    nlinarith
  have q0 : ∀ u, 0 ≤ BallsGumbel.Q u := fun u => by unfold BallsGumbel.Q; positivity
  let P : Idx n h → ℝ := fun I => prEnv ρ d X₀ (fun X => a < BallsGroup.W h (d / n) f X I)
  have loc : ∀ I, |P I - BallsGumbel.Q (t I)| ≤ δ * BallsGumbel.Q (t I) := fun I => by
    have := T n d hn d1 d2 G ρ hρ X₀ h₀ fr I.1 (mem_filter.2 ⟨mem_univ _, I.2, fun i _ => hno i⟩) (t I) (m4.trans (t1 I)) (by
      rw [← hy]; exact t2 I)
    have e : BallsGroup.M h (d / n) f ρ X₀ I + √n * t I = a := by
      simp only [t]; rw [mul_div_cancel₀ _ s0.ne']; unfold avgOf; ring
    rwa [e] at this
  have Qle : ∀ I, BallsGumbel.Q (t I) ≤ (n : ℝ) ^ (-(h : ℝ) + 1 / 2 + 1 / 100) := fun I => by
    have t0 : 1 ≤ t I := m1.trans (t1 I)
    refine (BallsGumbel.mills (by linarith)).1.trans ((div_le_self (BallsGumbel.phi_pos _).le t0).trans (le_trans ?_ m3))
    unfold BallsGumbel.phi
    have := t1 I
    gcongr
  have Qge : ∀ I, 1 / (n : ℝ) ^ A ≤ BallsGumbel.Q (t I) := fun I => QL (t I) (m1.trans (t1 I)) (by rw [← hy]; exact t2 I)
  have P1 : ∀ I, P I ≤ 2 * (n : ℝ) ^ (-(h : ℝ) + 1 / 2 + 1 / 100) := fun I => by
    have a := (abs_le.1 (loc I)).2
    have b := q0 (t I)
    nlinarith [Qle I]
  have P2 : ∀ I, 1 / (n : ℝ) ^ A ≤ 2 * P I := fun I => by
    have a := (abs_le.1 (loc I)).1
    have b := q0 (t I)
    nlinarith [Qge I]
  refine ⟨⟨fun I => (groupsOf_card I).trans (by omega), fun I X Y hXY => ?_, hδ, hδ1, by positivity, fun I => ?_, fun I => ?_⟩, ?_⟩
  · rw [W_rows I X Y fun i hi => ?_]
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (hno i)
    exact hXY i g (mem_filter.2 ⟨mem_univ _, i, hi, hg⟩) hg
  · show 1 / (n : ℝ) ^ (A + 1) ≤ δ * P I
    rw [div_le_iff₀ hδ] at nb
    have : 1 / (n : ℝ) ^ (A + 1) ≤ δ / 2 * (1 / (n : ℝ) ^ A) := by
      rw [pow_succ]; rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ n * δ / 2 := by linarith
        _ = _ := by field_simp
    nlinarith [P2 I]
  · have c := nb_card hh (κ := BallsTilt.size n + 1) (ρ := ρ) (fun g => by
      have e : BallsTilt.size n = BallsGroup.width n := rfl
      have e' : size ρ g = BallsGroup.size ρ g := rfl
      rw [e, e']; rcases hρ g with q | q <;> omega) hno I
    calc _ ≤ ∑ _J ∈ Nb (groupsOf ρ) I, 2 * (n : ℝ) ^ (-(h : ℝ) + 1 / 2 + 1 / 100) := sum_le_sum fun J _ => P1 J
      _ = #(Nb (groupsOf ρ) I) * (2 * (n : ℝ) ^ (-(h : ℝ) + 1 / 2 + 1 / 100)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (h * ((2 * Real.log n) * (n : ℝ) ^ (h - 1))) * (2 * (n : ℝ) ^ (-(h : ℝ) + 1 / 2 + 1 / 100)) := by
        gcongr
        calc (#(Nb (groupsOf ρ) I) : ℝ) ≤ ((h * ((BallsTilt.size n + 1) * n ^ (h - 1)) : ℕ) : ℝ) := by exact_mod_cast c
          _ ≤ _ := by push_cast; gcongr
      _ = (4 * h * Real.log n) * ((n : ℝ) ^ (h - 1) * (n : ℝ) ^ (-(h : ℝ) + 1 / 2 + 1 / 100)) := by ring
      _ = (4 * h * Real.log n) * ((n : ℝ) ^ (1 / 2 - 1 / 100 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add n0, ← Real.rpow_neg n0.le, Nat.cast_sub hh]; congr 2; push_cast; ring
      _ ≤ δ := by
        rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hδ] at lg
        rw [mul_inv_le_iff₀ (by positivity)]; linarith
  · unfold guess
    have e : ∀ I : Idx n h, BallsGumbel.Q ((a - cut s (avgOf h (d / n) f ρ X₀ I)) / √n) = BallsGumbel.Q (t I) := fun I => by rw [cut_eq (Mb I)]
    simp only [e]
    rw [← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => loc I)

end BallsRows
