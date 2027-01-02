module

public import Review.BallsPackProof.Scales
public import Review.BallsPackProof.Pattern
public import Review.BallsBothProof.LowerOne

@[expose] public section

/-! The construction: a large family kept by the greedy choice among tables with small scores. -/

noncomputable section
namespace BallsPack
open Finset Filter Topology
open BallsRows (Table Regular tables cnt level rate)
open scoped Classical

/-- Any two members can be told apart after erasing h rows. -/
def RowsOk {n : ℕ} (h : ℕ) (K : Finset (Table n)) : Prop :=
  ∀ I : Finset (Fin n), #I = h → ∀ X ∈ K, ∀ Y ∈ K, (∀ i, i ∉ I → ∀ j, X i j = Y i j) → X = Y
def ColsOk {n : ℕ} (h : ℕ) (K : Finset (Table n)) : Prop :=
  ∀ I : Finset (Fin n), #I = h → ∀ X ∈ K, ∀ Y ∈ K, (∀ j, j ∉ I → ∀ i, X i j = Y i j) → X = Y
def Allowed (m : ℕ) {n : ℕ} (h : ℕ) (K : Finset (Table n)) : Prop := RowsOk h K ∧ (m = 2 → ColsOk h K)
def Separated {n : ℕ} (r : ℕ) (K : Finset (Table n)) : Prop := ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → r < (BallsFill.difference Y X).rank

variable {n d h : ℕ}

lemma cnt_le {T S : Finset (Table n)} {E : Table n → Prop} (H : ∀ X ∈ T, E X → X ∈ S) : cnt T E ≤ #S := by
  unfold cnt
  exact Nat.cast_le.2 (card_le_card fun X hX => H X (BallsRows.mem_f.1 hX).1 (BallsRows.mem_f.1 hX).2)

/-- The greedy family has the fraction g / B. -/
lemma fraction (ne : (tables n d).Nonempty) {Good : Table n → Prop} {R : Table n → Table n → Prop} (re : ∀ X, R X X) (sy : ∀ X Y, R X Y → R Y X)
    {B g : ℝ} (B0 : 0 ≤ B) (hB : ∀ X ∈ tables n d, Good X → cnt (tables n d) (R X) ≤ B) (hg : g * #(tables n d) ≤ cnt (tables n d) Good) {P : Finset (Table n) → Prop}
    (hP : ∀ K : Finset (Table n), (∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → ¬ R X Y) → P K) : g ≤ largest n d P * B := by
  have tp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  have hG : (tables n d).filter Good ⊆ tables n d := filter_subset _ _
  obtain ⟨K, hK, a, b⟩ := greedy ((tables n d).filter Good) R re sy (B := B) fun X hX => le_trans (Nat.cast_le.2 (card_le_card (filter_subset_filter _ hG))) (hB X (mem_filter.1 hX).1 (mem_filter.1 hX).2)
  have c := largest_ge (hK.trans hG) (hP K a)
  rw [div_le_iff₀ tp] at c
  have : g * #(tables n d) ≤ (largest n d P * B) * #(tables n d) := by
    calc _ ≤ #K * B := hg.trans b
      _ ≤ (largest n d P * #(tables n d)) * B := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right this tp

/-- The fibers over the rows. -/
lemma row_count {X : Table n} (hX : X ∈ tables n d) (hh : 1 ≤ h) (n0 : 0 < n) (h0 : tau h (d / n) ≠ 0) (tp : 0 < tau h (d / n)) {w : ℝ}
    (hw : ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) (flog h) X I ≤ w) :
    ∑ I ∈ powersetCard h (univ : Finset (Fin n)), (#(BallsFill.rowFiber d I X) : ℝ) ≤ (n : ℝ) ^ h * Real.exp (n * BallsFill.mean h (d / n) + tau h (d / n) * w) := by
  obtain ⟨c, -, H⟩ := BallsFill.filling_size h hh
  have hX := (mem_filter.1 hX).2
  calc _ ≤ ∑ _I ∈ powersetCard h (univ : Finset (Fin n)), Real.exp (n * BallsFill.mean h (d / n) + tau h (d / n) * w) := by
        refine sum_le_sum fun I hI => ?_
        have cI := (mem_powersetCard.1 hI).2
        refine ((H n d X hX I cI).1.2).trans (Real.exp_le_exp.2 ?_)
        rw [fill_score hX n0 h0 cI]
        have := mul_le_mul_of_nonneg_left (hw I cI) tp.le
        linarith
    _ = (n.choose h : ℝ) * Real.exp (n * BallsFill.mean h (d / n) + tau h (d / n) * w) := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast Nat.choose_le_pow n h

lemma good_card (cp : (0 : ℝ) < #(tables n d)) {G : Table n → Prop} {u : ℝ} (H : u ≤ BallsNormal.prob n d G) : u * #(tables n d) ≤ cnt (tables n d) G := by
  have e : BallsNormal.prob n d G = cnt (tables n d) G / #(tables n d) := rfl
  rw [e, le_div_iff₀ cp] at H
  exact H

lemma card_good (cp : (0 : ℝ) < #(tables n d)) {G : Table n → Prop} {u : ℝ} (H : BallsNormal.prob n d G ≤ u) : cnt (tables n d) G ≤ u * #(tables n d) := by
  have e : BallsNormal.prob n d G = cnt (tables n d) G / #(tables n d) := rfl
  rw [e, div_le_iff₀ cp] at H
  exact H

/-- Exponentially small numbers are negligible. -/
lemma rate_small {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ x, |x| ≤ x₁ →
    Real.exp (-(c * n)) ≤ 1 / 4 * Real.exp (-(C * rate h n x)) := by
  have t : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [BallsRows.rate_le hh x₁, t.eventually_ge_atTop ((C * Real.exp x₁ + 4) / c), t.eventually_ge_atTop 1] with n hr hs s1 x hx
  have r := hr x (abs_le.1 hx).1
  have ss := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  rw [div_le_iff₀' hc] at hs
  have a : C * rate h n x + 4 ≤ c * n := by
    have := mul_le_mul_of_nonneg_left r hC.le
    have b := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (n : ℝ))
    have : c * √(n : ℝ) * √n = c * n := by rw [mul_assoc, ss]
    nlinarith
  have q : Real.exp (-4) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (4 : ℝ); linarith
  calc _ ≤ Real.exp (-4 + -(C * rate h n x)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-4) * Real.exp (-(C * rate h n x)) := Real.exp_add _ _
    _ ≤ _ := by gcongr

/-- One orientation: -log beta_1 is at most the price. -/
theorem below_one {η : ℝ} (hη : 0 < η) {h : ℕ} (h2 : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    0 < largest n d (Allowed 1 h) ∧ -Real.log (largest n d (Allowed 1 h)) ≤ price 1 h n (d / n) + ε * b0 h n := by
  obtain ⟨t₀, t₁, t00, t01, T⟩ := tau_bounds hη h2
  obtain ⟨x₁, x0, X⟩ := best_bounded (t₀ := t₀) (t₁ := t₁) t00 h
  obtain ⟨θ, th0, CU⟩ := cost_up hη h2 hε
  filter_upwards [CU, BallsRows.lower_one hη (BallsTypical.nonaffine_log h2) x₁ th0, eventually_ge_atTop 1, eventually_ge_atTop h] with n CU LO n1 hn d d1 d2
  obtain ⟨p1, p2⟩ := p_range (by omega) d1 d2
  obtain ⟨a1, a2⟩ := T _ p1 p2
  have hx := X 1 _ le_rfl one_le_two a1 a2
  obtain ⟨x, ex⟩ : ∃ x, x = Real.log ((1 : ℕ) * c1 h / tau h (d / n)) := ⟨_, rfl⟩
  rw [← ex] at hx
  have tp : 0 < tau h (d / n) := by linarith
  have dn : d ≤ n := by
    have : (d : ℝ) ≤ n := d2.trans (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact_mod_cast this
  have ne : (tables n d).Nonempty := BallsGumbel.tables_nonempty dn
  have cp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  have lo := LO d d1 d2 x hx
  refine CU 1 d _ x le_rfl one_le_two d1 d2 ex ?_
  let Good : Table n → Prop := fun X => ∀ I : Finset (Fin n), #I = h → BallsGroup.W h (d / n) (flog h) X I ≤ √n * level h n x
  obtain ⟨I₀, -, hI₀⟩ := exists_subset_card_eq (show h ≤ #(univ : Finset (Fin n)) by rw [card_univ, Fintype.card_fin]; exact hn)
  refine fraction ne (Good := Good) (R := fun X Y => ∃ I : Finset (Fin n), #I = h ∧ ∀ i, i ∉ I → ∀ j, X i j = Y i j)
    (fun X => ⟨I₀, hI₀, fun _ _ _ => rfl⟩) (fun X Y => ?_) (by positivity) (fun X x1 x2 => ?_) ?_ fun K a => ⟨fun I hI X hX Y hY e => ?_, fun q => by omega⟩
  · rintro ⟨I, a, b⟩
    exact ⟨I, a, fun i hi j => (b i hi j).symm⟩
  · have rc := row_count x1 (by omega) (by omega) tp.ne' tp x2
    have sub : cnt (tables n d) (fun Y => ∃ I : Finset (Fin n), #I = h ∧ ∀ i, i ∉ I → ∀ j, X i j = Y i j) ≤ ∑ I ∈ powersetCard h (univ : Finset (Fin n)), (#(BallsFill.rowFiber d I X) : ℝ) := by
      refine (cnt_le (S := (powersetCard h (univ : Finset (Fin n))).biUnion fun I => BallsFill.rowFiber d I X) fun Y y1 y2 => ?_).trans (by exact_mod_cast card_biUnion_le)
      obtain ⟨I, a, b⟩ := y2
      exact mem_biUnion.2 ⟨I, mem_powersetCard.2 ⟨subset_univ _, a⟩, mem_filter.2 ⟨y1, fun i hi j => (b i hi j).symm⟩⟩
    have pp : 0 ≤ (n : ℝ) ^ h * Real.exp (n * BallsFill.mean h (d / n) + tau h (d / n) * (√n * level h n x)) := by positivity
    linarith
  · have lo := good_card cp lo
    refine le_trans ?_ lo
    have := Real.exp_pos (-((1 + θ) * rate h n x))
    push_cast; gcongr; linarith
  · by_contra q
    exact a X hX Y hY q ⟨I, hI, e⟩

set_option maxHeartbeats 1000000 in
/-- Separation in rank: -log alpha_r is at most the price with m = 2. -/
theorem below_two {η : ℝ} (hη : 0 < η) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, η * n ≤ d → d ≤ (1 - η) * n →
    0 < largest n d (Separated r) ∧ -Real.log (largest n d (Separated r)) ≤ price 2 (r + 1) n (d / n) + ε * b0 (r + 1) n := by
  have h2 : 2 ≤ r + 1 := by omega
  obtain ⟨t₀, t₁, t00, t01, T⟩ := tau_bounds hη h2
  obtain ⟨x₁, x0, X⟩ := best_bounded (t₀ := t₀) (t₁ := t₁) t00 (r + 1)
  obtain ⟨θ, th0, CU⟩ := cost_up hη h2 hε
  obtain ⟨k, γ, c, C, N, γ0, c0, SH⟩ := BallsShape.shape r hr η hη
  obtain ⟨c', c0', PT⟩ := pattern_tail hη k γ0
  filter_upwards [CU, BallsRows.lower_both' hη (BallsTypical.nonaffine_log h2) x₁ th0, eventually_ge_atTop 1, eventually_ge_atTop N, PT,
    BallsRows.small_tail (h := r + 1) (by omega) x₁ one_pos (2 + θ), rate_small (h := r + 1) (by omega) x₁ (C := 2 + θ) (by linarith) c0', (BallsRows.level_facts (h := r + 1) (by omega) x₁ 1)] with
    n CU LO n1 nN PT st st2 lf d d1 d2
  obtain ⟨p1, p2⟩ := p_range (by omega) d1 d2
  obtain ⟨a1, a2⟩ := T _ p1 p2
  have hx := X 2 _ one_le_two le_rfl a1 a2
  obtain ⟨x, ex⟩ : ∃ x, x = Real.log ((2 : ℕ) * c1 (r + 1) / tau (r + 1) (d / n)) := ⟨_, rfl⟩
  rw [← ex] at hx
  have tp : 0 < tau (r + 1) (d / n) := by linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have dn : d ≤ n := by
    have : (d : ℝ) ≤ n := d2.trans (by nlinarith)
    exact_mod_cast this
  have ne : (tables n d).Nonempty := BallsGumbel.tables_nonempty dn
  have cp : (0 : ℝ) < #(tables n d) := by exact_mod_cast card_pos.2 ne
  have lo := LO d d1 d2 x hx
  refine CU 2 d _ x one_le_two le_rfl d1 d2 ex ?_
  let Low : Table n → Prop := fun X => (∀ I : Finset (Fin n), #I = r + 1 → BallsGroup.W (r + 1) (d / n) (flog (r + 1)) X I ≤ √n * level (r + 1) n x) ∧
    ∀ I : Finset (Fin n), #I = r + 1 → BallsGroup.W (r + 1) (d / n) (flog (r + 1)) (BallsRows.flip X) I ≤ √n * level (r + 1) n x
  let P : Table n → Prop := fun X => BallsShape.Pat k γ (d / n) X
  let Good : Table n → Prop := fun X => Low X ∧ P X ∧ P (BallsRows.flip X)
  have lo : Real.exp (-((2 + θ) * rate (r + 1) n x)) * #(tables n d) ≤ cnt (tables n d) Low := good_card cp lo
  have t1 : cnt (tables n d) (fun X => ¬ P X) ≤ Real.exp (-(c' * n)) * #(tables n d) := card_good cp (PT d d1 d2 ne)
  have t2 : cnt (tables n d) (fun X => ¬ P (BallsRows.flip X)) ≤ Real.exp (-(c' * n)) * #(tables n d) :=
    card_good cp ((BallsRows.prob_flip fun X => ¬ P X).trans_le (PT d d1 d2 ne))
  have split : cnt (tables n d) Low ≤ cnt (tables n d) Good + cnt (tables n d) (fun X => ¬ P X) + cnt (tables n d) (fun X => ¬ P (BallsRows.flip X)) := by
    rw [← BallsRows.sum_ind, ← BallsRows.sum_ind, ← BallsRows.sum_ind, ← BallsRows.sum_ind, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    by_cases q0 : Low X <;> by_cases q1 : P X <;> by_cases q2 : P (BallsRows.flip X) <;> simp [Good, q0, q1, q2]
  refine fraction ne (Good := Good) (R := fun X Y => (BallsFill.difference Y X).rank ≤ r)
    (fun X => ?_) (fun X Y => ?_) (by positivity) (fun X x1 x2 => ?_) ?_ fun K a X hX Y hY q => not_le.1 (a X hX Y hY q)
  · have : BallsFill.difference X X = 0 := by ext i j; simp [BallsFill.difference]
    rw [this, Matrix.rank_zero]; omega
  · have : BallsFill.difference X Y = -BallsFill.difference Y X := by ext i j; simp [BallsFill.difference]
    intro q; rw [this, ← neg_one_smul ℝ (BallsFill.difference Y X), Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]; exact q
  · obtain ⟨⟨x2, x3⟩, x4, x5⟩ := x2
    have rc := row_count x1 (by omega) (by omega) tp.ne' tp x2
    have x1' : BallsRows.flip X ∈ tables n d := view_mem (s := false) x1
    have rc' := row_count x1' (by omega) (by omega) tp.ne' tp x3
    have sh := (abs_le.1 (SH n nN d X p1 p2 (mem_filter.1 x1).2 x4 x5).1).2
    have e1 : ∑ I ∈ powersetCard (r + 1) (univ : Finset (Fin n)), ((#(BallsFill.rowFiber d I X) : ℝ) + #(BallsFill.colFiber d I X)) =
        ∑ I ∈ powersetCard (r + 1) (univ : Finset (Fin n)), (#(BallsFill.rowFiber d I X) : ℝ) + ∑ I ∈ powersetCard (r + 1) (univ : Finset (Fin n)), (#(BallsFill.rowFiber d I (BallsRows.flip X)) : ℝ) := by
      rw [sum_add_distrib]; congr 1; refine sum_congr rfl fun I _ => ?_
      rw [BallsFill.colFiber_card]; rfl
    rw [e1] at sh
    have l0 : 0 ≤ level (r + 1) n x := le_trans (by positivity) (lf.2.2 x hx).1
    have e2 : Real.exp ((BallsFill.mean (r + 1) (d / n) - c) * n) ≤ (n : ℝ) ^ (r + 1) * Real.exp (n * BallsFill.mean (r + 1) (d / n) + tau (r + 1) (d / n) * (√n * level (r + 1) n x)) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by exact_mod_cast n1)))
      have : 0 ≤ tau (r + 1) (d / n) * (√n * level (r + 1) n x) := by positivity
      nlinarith
    have e3 : cnt (tables n d) (fun Y => (BallsFill.difference Y X).rank ≤ r) ≤ #(BallsShape.ball r d X) := cnt_le fun Y y1 y2 => mem_filter.2 ⟨y1, y2⟩
    linarith
  · have small : Real.exp (-(c' * n)) ≤ 1 / 4 * Real.exp (-((2 + θ) * rate (r + 1) n x)) := st2 x hx
    have := mul_le_mul_of_nonneg_right small cp.le
    push_cast
    linarith

end BallsPack
