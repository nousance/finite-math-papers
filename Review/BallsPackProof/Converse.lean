module

public import Review.BallsPackProof.Above
public import Review.BallsPackProof.Costs

@[expose] public section

/-! The converse: every family whose members survive the erasures is as small as predicted. -/

noncomputable section
namespace BallsPack
open Finset Filter Topology
open BallsRows (Table Regular tables cnt level rate)
open scoped Classical

variable {n d h : ℕ}

/-- The largest normalized score of a table on the allowed sides. -/
lemma top_exists (hn : h ≤ n) (m : ℕ) (p : ℝ) (X : Table n) : ∃ t : ℝ, (∃ s : Bool, (s = true ∨ m = 2) ∧ ∃ I : Finset (Fin n), #I = h ∧ t ≤ BallsGroup.W h p (flog h) (view s X) I) ∧
    ∀ s : Bool, (s = true ∨ m = 2) → ∀ I : Finset (Fin n), #I = h → BallsGroup.W h p (flog h) (view s X) I ≤ t := by
  obtain ⟨I₀, -, hI₀⟩ := exists_subset_card_eq (show h ≤ #(univ : Finset (Fin n)) by rw [card_univ, Fintype.card_fin]; exact hn)
  let S : Finset (Bool × Finset (Fin n)) := univ.filter fun q => (q.1 = true ∨ m = 2) ∧ #q.2 = h
  obtain ⟨q, hq, mx⟩ := exists_max_image S (fun q => BallsGroup.W h p (flog h) (view q.1 X) q.2) ⟨(true, I₀), mem_filter.2 ⟨mem_univ _, Or.inl rfl, hI₀⟩⟩
  have hq := (mem_filter.1 hq).2
  exact ⟨_, ⟨q.1, hq.1, q.2, hq.2, le_rfl⟩, fun s hs I hI => mx (s, I) (mem_filter.2 ⟨mem_univ _, hs, hI⟩)⟩

lemma half_sq {θ : ℝ} (h : θ ≤ 1 / 4) : 1 / 2 ≤ (1 - θ) * (1 - θ) := by nlinarith

set_option maxHeartbeats 1000000 in
theorem above (OB : BallsRows.OneBound) {η : ℝ} (hη : 0 < η) (h2 : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    ∀ m : ℕ, 1 ≤ m → m ≤ 2 → ∀ K ⊆ tables n d, Allowed m h K → (#K : ℝ) ≤ Real.exp (-(price m h n (d / n) - ε * b0 h n)) * #(tables n d) := by
  have hh : 1 ≤ h := by omega
  have c1p := c1_pos h
  obtain ⟨t₀, t₁, t00, t01, T⟩ := tau_bounds hη h2
  have t10 : 0 < t₁ := by linarith
  obtain ⟨x₁, x0, X₁⟩ := best_bounded (t₀ := t₀) (t₁ := t₁) t00 h
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + x₁ := ⟨_, rfl⟩
  obtain ⟨M, M1, MV, FAR⟩ := far h t10.le V
  have M1' : (1 : ℝ) ≤ M := by exact_mod_cast M1
  obtain ⟨D, hD⟩ := exists_nat_ge (max 4 (5 * c1 h * Real.exp M / (ε / 2)))
  have D4 : (4 : ℝ) ≤ D := (le_max_left _ _).trans hD
  have D5 := (le_max_right _ _).trans hD
  have D0 : (0 : ℝ) < D := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / D := ⟨_, rfl⟩
  have th0 : 0 < θ := by rw [hθ]; positivity
  have th1 : θ ≤ 1 / 4 := by rw [hθ]; gcongr
  have thD : (D : ℝ) * θ = 1 := by rw [hθ]; field_simp
  have th2 : 5 * θ * c1 h * Real.exp M ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)] at D5
    rw [hθ]
    calc _ = (5 * c1 h * Real.exp M) / D := by ring
      _ ≤ _ := by rw [div_le_iff₀ D0]; linarith
  obtain ⟨c, c0, FS⟩ := BallsFill.filling_size h hh
  obtain ⟨CA, CA0, AV⟩ := BallsFill.average h
  have B0 : 0 ≤ (1 / η) ^ h := by positivity
  filter_upwards [ev_small OB hη h2 (M + 1) (2 * h * (1 / η) ^ h) (by positivity) th0, rate_asymp hh (M + 1) th0, end_cost hh t₁ V (t₁ * (CA / t₀)),
    logs hh (C := |Real.log (2 / c)| + 2 * h + 1) (by positivity) (half_pos hε), log_top.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp log_top).eventually_ge_atTop (M : ℝ),
    BallsTilt.ev_log (2 * M * D + 5) 1 (s := 1) one_pos, eventually_ge_atTop (max h 1)] with n EV RA EC LG l1 ll CT hn d d1 d2 m m1 m2 K hK al
  simp only [Function.comp] at ll
  have hn' : h ≤ n := (le_max_left _ _).trans hn
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  obtain ⟨p1, p2⟩ := p_range (by omega) d1 d2
  obtain ⟨a1, a2⟩ := T _ p1 p2
  have hx := X₁ m _ m1 m2 a1 a2
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have dn : d ≤ n := by
    have : (d : ℝ) ≤ n := d2.trans (by linarith [mul_pos hη n0])
    exact_mod_cast this
  have ne : (tables n d).Nonempty := BallsGumbel.tables_nonempty dn
  have cp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  have hB : ∀ t ≤ h, |BallsNormal.res h (d / n) (flog h) t| ≤ (1 / η) ^ h := fun t ht => BallsNormal.res_bound hη p1 p2 (BallsTypical.nonaffine_log h2) ht
  have ev := EV d d1 d2 ne
  obtain ⟨t, ht⟩ : ∃ t, t = tau h (d / n) := ⟨_, rfl⟩
  have tp : 0 < tau h (d / n) := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = b0 h n := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = √n * u0 h n := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 1 + Real.log (m * c1 h / tau h (d / n)) := ⟨_, rfl⟩
  have vV : v ≤ V := by rw [hv, hV]; linarith [(abs_le.1 hx).2]
  have V0 : 0 ≤ V := by rw [hV]; linarith
  have LV : ∀ y, √n * level h n y = A + b * y := fun y => by rw [lvl, hA, hb]
  have bp : 0 < b := by rw [hb]; exact LG.1
  rw [← ht] at a1 a2 tp
  have ht' : BallsNormal.tau h (d / n) (flog h) = t := ht.symm
  have tv : t * v ≤ t₁ * V := (mul_le_mul_of_nonneg_left vV tp.le).trans (mul_le_mul_of_nonneg_right a2 V0)
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (-(t * A + t * b * v - ε / 2 * b)) := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; exact Real.exp_pos _
  obtain ⟨w, hw⟩ : ∃ w, w = c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (n * BallsFill.mean h (d / n)) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  -- one piece
  have key : ∀ (K' : Finset (Table n)) (lo hi P : ℝ), K' ⊆ K → (∀ X ∈ K', ∃ s : Bool, (s = true ∨ m = 2) ∧ ∃ I : Finset (Fin n), #I = h ∧ lo ≤ BallsGroup.W h (d / n) (flog h) (view s X) I) →
      (∀ X ∈ K', ∀ s : Bool, (s = true ∨ m = 2) → ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) (flog h) (view s X) I ≤ hi) → 0 ≤ P →
      (∀ I : Finset (Fin n), #I = h → cnt (tables n d) (Ev m h (d / n) I hi (2 * h * (1 / η) ^ h)) ≤ P * #(tables n d)) → P * Real.exp (-(t * lo)) ≤ F →
      #K' * w ≤ 2 * (n : ℝ) ^ h * (F * #(tables n d)) := by
    intro K' lo hi P s1 s2 s3 P0 s4 s5
    have r := chunk hh (by omega) (by rw [← ht]; exact tp) (fun X hX I hI => (FS n d X hX I hI).1.1) c0.le hB hK al s1 s2 s3 P0 s4
    rw [← ht, Real.exp_add, ← mul_assoc (c * _), ← hw] at r
    have e : Real.exp (t * lo) * Real.exp (-(t * lo)) = 1 := by rw [← Real.exp_add]; simp
    calc #K' * w = (#K' * (w * Real.exp (t * lo))) * Real.exp (-(t * lo)) := by linear_combination (-(#K' : ℝ) * w) * e
      _ ≤ (2 * (n : ℝ) ^ h * (P * #(tables n d))) * Real.exp (-(t * lo)) := by gcongr
      _ = 2 * (n : ℝ) ^ h * ((P * Real.exp (-(t * lo))) * #(tables n d)) := by ring
      _ ≤ _ := by gcongr
  choose top top1 top2 using fun X : Table n => top_exists hn' m (d / n) X
  let Pc : ℝ → ℝ → Finset (Table n) := fun lo hi => K.filter fun X => lo ≤ top X ∧ top X ≤ hi
  have key' : ∀ lo hi P : ℝ, 0 ≤ P → (∀ I : Finset (Fin n), #I = h → cnt (tables n d) (Ev m h (d / n) I hi (2 * h * (1 / η) ^ h)) ≤ P * #(tables n d)) → P * Real.exp (-(t * lo)) ≤ F →
      #(Pc lo hi) * w ≤ 2 * (n : ℝ) ^ h * (F * #(tables n d)) := by
    intro lo hi P P0 s4 s5
    refine key _ lo hi P (filter_subset _ _) (fun X hX => ?_) (fun X hX s hs I hI => ?_) P0 s4 s5
    · obtain ⟨s, hs, I, hI, a⟩ := top1 X
      exact ⟨s, hs, I, hI, (mem_filter.1 hX).2.1.trans a⟩
    · exact (top2 X s hs I hI).trans (mem_filter.1 hX).2.2
  -- bounds of the largest score
  have topB : ∀ X : Table n, top X ≤ n * (1 / η) ^ h := by
    intro X
    obtain ⟨s, hs, I, hI, a⟩ := top1 X
    refine a.trans ?_
    unfold BallsGroup.W
    calc _ ≤ ∑ _j : Fin n, (1 / η) ^ h := sum_le_sum fun j _ => (abs_le.1 (hB _ ((card_filter_le _ _).trans hI.le))).2
      _ = _ := by simp
  have topA : ∀ X ∈ K, -(CA / t₀) ≤ top X := by
    intro X hX
    have rX : Regular X d := (mem_filter.1 (hK hX)).2
    have av := (abs_le.1 (AV n d X n1 hn' rX)).1
    have chp : (0 : ℝ) < n.choose h := by exact_mod_cast Nat.choose_pos hn'
    obtain ⟨I, hI, le⟩ : ∃ I ∈ powersetCard h (univ : Finset (Fin n)), n * BallsFill.mean h (d / n) - CA ≤ BallsFill.score I X := by
      by_contra q
      push Not at q
      have : ∑ I ∈ powersetCard h (univ : Finset (Fin n)), BallsFill.score I X < ∑ _I ∈ powersetCard h (univ : Finset (Fin n)), (n * BallsFill.mean h (d / n) - CA) :=
        sum_lt_sum_of_nonempty (powersetCard_nonempty.2 (by rw [card_univ, Fintype.card_fin]; exact hn')) q
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have a : (∑ I ∈ powersetCard h (univ : Finset (Fin n)), BallsFill.score I X) / n.choose h < n * BallsFill.mean h (d / n) - CA := by rw [div_lt_iff₀' chp]; exact this
      linarith
    have cI := (mem_powersetCard.1 hI).2
    rw [fill_score rX (by omega) (by rw [ht']; exact tp.ne') cI, ht'] at le
    have b1 := top2 X true (Or.inl rfl) I cI
    refine le_trans ?_ b1
    show _ ≤ BallsGroup.W h (d / n) (flog h) X I
    have : -(CA / t) ≤ BallsGroup.W h (d / n) (flog h) X I := by rw [← neg_div, div_le_iff₀' tp]; linarith
    refine le_trans ?_ this
    have : CA / t ≤ CA / t₀ := by gcongr
    linarith
  -- the far end of the range
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℝ) = (⌈2 * Real.log (Real.log n)⌉ : ℝ) := by
    refine ⟨⌈2 * Real.log (Real.log n)⌉.toNat, ?_⟩
    exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (by linarith))
  have J1 : 2 * Real.log (Real.log n) ≤ J := by rw [hJ]; exact Int.le_ceil _
  have J2 : (J : ℝ) < 2 * Real.log (Real.log n) + 1 := by rw [hJ]; exact Int.ceil_lt_add_one _
  have MJ : M ≤ J := by exact_mod_cast (show (M : ℝ) ≤ J by linarith)
  have LO : ∀ y : ℝ, -(J : ℝ) ≤ y → y ≤ M + 1 → (1 - θ) * (c1 h * b * Real.exp (-y)) ≤ rate h n y := fun y y1 y2 => by
    have := (abs_le.1 (RA y (by linarith) y2)).1
    rw [← hb] at this; linarith
  have half : 1 / 2 ≤ (1 - θ) * (1 - θ) := half_sq th1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * (n : ℝ) ^ h * (F * #(tables n d)) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  rw [← hZ] at key'
  have pA : #(Pc (√n * level h n M) (n * (1 / η) ^ h)) * w ≤ Z := by
    refine key' _ _ 1 zero_le_one (fun I _ => ?_) ?_
    · rw [one_mul]; unfold cnt; exact Nat.cast_le.2 (card_filter_le _ _)
    · rw [one_mul, hF, Real.exp_le_exp, LV]
      have : t * b * v ≤ t * b * M := mul_le_mul_of_nonneg_left (vV.trans MV) (by positivity)
      have : 0 ≤ ε / 2 * b := by positivity
      linarith
  have pB : ∀ j < 2 * M * D, #(Pc (√n * level h n (-M + j * θ)) (√n * level h n (-M + (j + 1 : ℕ) * θ))) * w ≤ Z := by
    intro j hj
    have hj' : (j : ℝ) * θ ≤ 2 * M := by
      have : (j : ℝ) ≤ 2 * M * D := by exact_mod_cast hj.le
      calc _ ≤ 2 * M * D * θ := by gcongr
        _ = 2 * M := by rw [mul_assoc, thD, mul_one]
    have j0 : 0 ≤ (j : ℝ) * θ := by positivity
    obtain ⟨y, hy⟩ : ∃ y, y = -(M : ℝ) + j * θ := ⟨_, rfl⟩
    have e : -(M : ℝ) + (j + 1 : ℕ) * θ = y + θ := by rw [hy]; push_cast; ring
    rw [e, ← hy]
    have y1 : |y + θ| ≤ (M : ℝ) + 1 := by rw [abs_le]; constructor <;> linarith
    refine key' _ _ _ (Real.exp_pos _).le (fun I hI => (ev I hI).2 m m1 m2 (y + θ) y1) ?_
    rw [← Real.exp_add, hF, Real.exp_le_exp, LV]
    have mc := middle_cost (c := c1 h) (t := t) (θ := θ) (ε := ε / 2) (M := M) (y := y) (m := m) c1p tp th0 th1 m1 m2 (by linarith) th2
    rw [ht, ← hv, ← ht] at mc
    have mb := mul_le_mul_of_nonneg_left mc bp.le
    have MJ' : (M : ℝ) ≤ J := by exact_mod_cast MJ
    have ra := mul_le_mul_of_nonneg_left (LO (y + θ) (by linarith) (abs_le.1 y1).2) (show 0 ≤ (m : ℝ) - θ by linarith)
    have e2 : b * ((m - θ) * ((1 - θ) * (c1 h * Real.exp (-(y + θ)))) + t * y) = (m - θ) * ((1 - θ) * (c1 h * b * Real.exp (-(y + θ)))) + t * (b * y) := by ring
    rw [e2] at mb
    linarith
  have pC : ∀ j < J - M, #(Pc (√n * level h n (-J + j)) (√n * level h n (-J + (j + 1 : ℕ)))) * w ≤ Z := by
    intro j hj
    have hj' : (j : ℝ) + 1 + M ≤ J := by exact_mod_cast (show j + 1 + M ≤ J by omega)
    have j0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    obtain ⟨y, hy⟩ : ∃ y, y = -(J : ℝ) + j := ⟨_, rfl⟩
    have e : -(J : ℝ) + (j + 1 : ℕ) = y + 1 := by rw [hy]; push_cast; ring
    rw [e, ← hy]
    refine key' _ _ _ (Real.exp_pos _).le (fun I hI => (ev I hI).1 m (y + 1) (by rw [← hJ]; linarith) (by linarith)) ?_
    rw [← Real.exp_add, hF, Real.exp_le_exp, LV]
    have fa := FAR (-(y + 1)) (by linarith)
    have fb := mul_le_mul_of_nonneg_left fa bp.le
    have ra := mul_le_mul_of_nonneg_left (LO (y + 1) (by linarith) (by linarith)) (show 0 ≤ 1 - θ by linarith)
    have q0 : 0 ≤ c1 h * b * Real.exp (-(y + 1)) := by positivity
    have q1 := mul_le_mul_of_nonneg_right half q0
    have ty : t * -y ≤ t₁ * -y := mul_le_mul_of_nonneg_right a2 (by linarith)
    have tyb := mul_le_mul_of_nonneg_left (add_le_add ty tv) bp.le
    have : 0 ≤ ε / 2 * b := by positivity
    linarith
  have pD : #(Pc (-(CA / t₀)) (√n * level h n (-J))) * w ≤ Z := by
    refine key' _ _ _ (Real.exp_pos _).le (fun I hI => (ev I hI).1 m (-J) (by rw [← hJ]) (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])) ?_
    rw [← Real.exp_add, hF, Real.exp_le_exp]
    have ec := EC.2
    rw [← hb, ← hA] at ec
    have ra := mul_le_mul_of_nonneg_left (LO (-J) le_rfl (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])) (show 0 ≤ 1 - θ by linarith)
    rw [neg_neg] at ra
    have q0 : 0 ≤ c1 h * b * Real.exp J := by positivity
    have q1 := mul_le_mul_of_nonneg_right half q0
    have q2 : Real.log n ^ 2 ≤ Real.exp J := by
      have : Real.log n ^ 2 = Real.exp (2 * Real.log (Real.log n)) := by rw [two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
      rw [this, Real.exp_le_exp]; exact J1
    have q3 : 1 / 2 * c1 h * b * Real.log n ^ 2 ≤ 1 / 2 * c1 h * b * Real.exp J := by gcongr
    have q4 : t * A ≤ t₁ * A := by
      refine mul_le_mul_of_nonneg_right a2 ?_
      rw [hA]; unfold u0; positivity
    have q5 : t * (CA / t₀) ≤ t₁ * (CA / t₀) := by gcongr
    have q6 := mul_le_mul_of_nonneg_right tv bp.le
    have : 0 ≤ ε / 2 * b := by positivity
    linarith
  -- the cover
  have cov : K ⊆ (Pc (√n * level h n M) (n * (1 / η) ^ h) ∪ Pc (-(CA / t₀)) (√n * level h n (-J))) ∪
      ((range (2 * M * D)).biUnion (fun j => Pc (√n * level h n (-M + j * θ)) (√n * level h n (-M + (j + 1 : ℕ) * θ))) ∪
        (range (J - M)).biUnion fun j => Pc (√n * level h n (-J + j)) (√n * level h n (-J + (j + 1 : ℕ)))) := by
    intro X hX
    by_cases q1 : √n * level h n M ≤ top X
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hX, q1, topB X⟩))
    by_cases q2 : top X ≤ √n * level h n (-J)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hX, topA X hX, q2⟩))
    push Not at q1 q2
    refine mem_union_right _ ?_
    have DM : 0 < 2 * M * D := Nat.mul_pos (by omega) (by exact_mod_cast D0)
    by_cases q3 : √n * level h n (-M) ≤ top X
    · obtain ⟨j, j1, j2⟩ := cross (fun j : ℕ => √n * level h n (-M + j * θ)) (t := top X) (by simpa using q3) (2 * M * D) DM (by
        have : -(M : ℝ) + (2 * M * D : ℕ) * θ = M := by push_cast; rw [mul_assoc, thD]; ring
        show _ ≤ √n * level h n (-M + (2 * M * D : ℕ) * θ)
        rw [this]; exact q1.le)
      exact mem_union_left _ (mem_biUnion.2 ⟨j, mem_range.2 j1, mem_filter.2 ⟨hX, j2⟩⟩)
    · push Not at q3
      have e : -(J : ℝ) + (J - M : ℕ) = -M := by rw [Nat.cast_sub MJ]; ring
      have jp : 0 < J - M := by
        by_contra q
        have : J = M := by omega
        rw [this] at q2; linarith
      obtain ⟨j, j1, j2⟩ := cross (fun j : ℕ => √n * level h n (-J + j)) (t := top X) (by simpa using q2.le) (J - M) jp (by
        show _ ≤ √n * level h n (-J + (J - M : ℕ))
        rw [e]; exact q3.le)
      exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 j1, mem_filter.2 ⟨hX, j2⟩⟩)
  have tot : #K * w ≤ (2 + 2 * M * D + J) * Z := by
    have c1 := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))))
    have c2 : (#K : ℝ) ≤ (#(Pc (√n * level h n M) (n * (1 / η) ^ h)) + #(Pc (-(CA / t₀)) (√n * level h n (-J)))) +
        (∑ j ∈ range (2 * M * D), (#(Pc (√n * level h n (-M + j * θ)) (√n * level h n (-M + (j + 1 : ℕ) * θ))) : ℝ) +
          ∑ j ∈ range (J - M), (#(Pc (√n * level h n (-J + j)) (√n * level h n (-J + (j + 1 : ℕ)))) : ℝ)) := by exact_mod_cast c1
    have c3 := mul_le_mul_of_nonneg_right c2 w0.le
    rw [add_mul, add_mul, add_mul, sum_mul, sum_mul] at c3
    have s1 := sum_le_sum fun j hj => pB j (mem_range.1 hj)
    have s2 := sum_le_sum fun j hj => pC j (mem_range.1 hj)
    have cc : ((2 * M * D : ℕ) : ℝ) = 2 * M * D := by push_cast; ring
    rw [sum_const, card_range, nsmul_eq_mul, cc] at s1
    rw [sum_const, card_range, nsmul_eq_mul] at s2
    have s3 : ((J - M : ℕ) : ℝ) * Z ≤ J * Z := by gcongr; omega
    linarith
  have few : 2 + 2 * M * D + (J : ℝ) ≤ n := by
    rw [pow_one, Real.rpow_one] at CT
    have : Real.log (Real.log n) ≤ Real.log n := by linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log n by linarith)]
    have : 2 * M * D * 1 ≤ 2 * M * D * Real.log n := mul_le_mul_of_nonneg_left l1 (by positivity)
    linarith
  -- logarithms
  have tot2 : #K * w ≤ n * Z := tot.trans (mul_le_mul_of_nonneg_right few Z0)
  have fin : n * Z ≤ (Real.exp (-(price m h n (d / n) - ε * b0 h n)) * #(tables n d)) * w := by
    have e1 : (n : ℝ) ^ h = Real.exp (h * Real.log n) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have e2 : (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) = Real.exp (-(((h : ℝ) - 1) / 2) * Real.log n) := by rw [Real.rpow_def_of_pos n0]; congr 1; ring
    have e3 : (2 : ℝ) = Real.exp (Real.log (2 / c)) * c := by rw [Real.exp_log (by positivity)]; field_simp
    have e4 : (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log n0).symm
    have lhs : n * Z = (Real.exp (Real.log n + Real.log (2 / c) + h * Real.log n + -(t * A + t * b * v - ε / 2 * b))) * (c * #(tables n d)) := by
      rw [hZ, hF, Real.exp_add, Real.exp_add, Real.exp_add, ← e1, Real.exp_log n0]
      calc _ = 2 * (n * (n : ℝ) ^ h * Real.exp (-(t * A + t * b * v - ε / 2 * b)) * #(tables n d)) := by ring
        _ = (Real.exp (Real.log (2 / c)) * c) * (n * (n : ℝ) ^ h * Real.exp (-(t * A + t * b * v - ε / 2 * b)) * #(tables n d)) := by rw [← e3]
        _ = _ := by ring
    have rhs : (Real.exp (-(price m h n (d / n) - ε * b0 h n)) * #(tables n d)) * w =
        Real.exp (-(price m h n (d / n) - ε * b0 h n) + -(((h : ℝ) - 1) / 2) * Real.log n + n * BallsFill.mean h (d / n)) * (c * #(tables n d)) := by
      rw [hw, e2, Real.exp_add, Real.exp_add]; ring
    rw [lhs, rhs]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    have pr : price m h n (d / n) = n * BallsFill.mean h (d / n) + t * A + t * b * v := by unfold price; rw [ht, hA, hb, hv]
    rw [pr, ← hb]
    have lg := LG.2
    rw [← hb] at lg
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have g1 := le_abs_self (Real.log (2 / c))
    have g2 := abs_nonneg (Real.log (2 / c))
    have g3 : |Real.log (2 / c)| ≤ |Real.log (2 / c)| * (1 + Real.log n) := le_mul_of_one_le_right g2 (by linarith)
    have g4 : (h + 1 + (h - 1) / 2) * Real.log n ≤ (2 * h + 1) * (1 + Real.log n) := by
      have q1 : 0 ≤ (h : ℝ) * Real.log n := by positivity
      linarith
    linarith
  exact le_of_mul_le_mul_right (tot2.trans fin) w0

end BallsPack
