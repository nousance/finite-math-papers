module

public import Review.BallsGumbelProof.Top
public import Review.BallsShapeProof.Final

@[expose] public section

/-! # All scores are close to their mean, and the pattern test -/

noncomputable section
namespace BallsTypical
open Finset Filter Topology BallsGumbel
open scoped Classical

variable {h : ℕ} {η : ℝ}

/-- An upper bound for tau, the same for all densities. -/
def tauMax (h : ℕ) (f : ℕ → ℝ) : ℝ := Real.sqrt (∑ t ∈ range (h + 1), f t ^ 2) + 1

lemma bern_le {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {F : ℕ → ℝ} (hF : ∀ t, 0 ≤ F t) : BallsNormal.bern h p F ≤ ∑ t ∈ range (h + 1), F t := by
  refine sum_le_sum fun t ht => ?_
  have ht := Nat.lt_succ_iff.1 (mem_range.1 ht)
  have one := BallsNormal.bern_one (h := h) (p := p)
  unfold BallsNormal.bern at one
  have : (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) ≤ 1 := by
    simp only [mul_one] at one
    refine le_trans ?_ one.le
    exact single_le_sum (f := fun t => (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t))
      (fun t ht => (BallsNormal.weight_pos p0 p1 (Nat.lt_succ_iff.1 (mem_range.1 ht))).le) (mem_range.2 (Nat.lt_succ_of_le ht))
  exact mul_le_of_le_one_left (hF t) this

lemma tau_le {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (h0 : 0 < h) (f : ℕ → ℝ) : BallsNormal.tau h p f ≤ tauMax h f := by
  have a := (BallsNormal.tau_least p0 p1 h0 f).2 ⟨0, 0, rfl⟩
  have b : BallsNormal.tau h p f ^ 2 ≤ ∑ t ∈ range (h + 1), f t ^ 2 := by
    refine a.trans (le_trans (le_of_eq ?_) (bern_le p0 p1 fun t => sq_nonneg (f t)))
    congr 1; funext t; ring
  have := Real.le_sqrt_of_sq_le b
  unfold tauMax; linarith

/-- A lower bound for tau, the same for all densities between eta and 1 - eta. -/
lemma tau_ge (hη : 0 < η) {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) : ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, η ≤ p → p ≤ 1 - η → c ≤ BallsNormal.tau h p f := by
  have h0 : 0 < h := lt_of_lt_of_le two_pos (BallsNormal.nonaffine_two hf)
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hp' : (1 / 2 : ℝ) < 1 := by norm_num
  have T0 := BallsNormal.tau_pos hp hp' hf
  refine ⟨Real.sqrt (η ^ h) * BallsNormal.tau h (1 / 2) f, by positivity, fun p a b => ?_⟩
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have pq : 0 < 1 - p := by linarith
  obtain ⟨u, v, e⟩ := (BallsNormal.tau_least p0 p1 h0 f).1
  have low := (BallsNormal.tau_least hp hp' h0 f).2 ⟨u, v, rfl⟩
  have k : η ^ h * BallsNormal.tau h (1 / 2) f ^ 2 ≤ BallsNormal.tau h p f ^ 2 := by
    rw [e]
    refine (mul_le_mul_of_nonneg_left (low.trans (bern_le hp hp' fun t => sq_nonneg _)) (by positivity)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have ht := Nat.lt_succ_iff.1 (mem_range.1 ht)
    have c1 : (1 : ℝ) ≤ h.choose t := by exact_mod_cast Nat.choose_pos ht
    calc η ^ h = η ^ t * η ^ (h - t) := by rw [← pow_add]; congr 1; omega
      _ ≤ p ^ t * (1 - p) ^ (h - t) := mul_le_mul (pow_le_pow_left₀ hη.le a _) (pow_le_pow_left₀ hη.le (by linarith) _) (by positivity) (by positivity)
      _ ≤ h.choose t * (p ^ t * (1 - p) ^ (h - t)) := le_mul_of_one_le_left (by positivity) c1
      _ = _ := by ring
  have tp : 0 ≤ BallsNormal.tau h p f := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ tp
  rw [mul_pow, Real.sq_sqrt (by positivity)]; exact k

/-- The score of an index. -/
def total (f : ℕ → ℝ) {n : ℕ} (X : BallsStrip.Table n) (I : Index n) : ℝ := ∑ j, f (BallsNormal.ones X I j)

lemma facts (hη : 0 < η) : ∀ᶠ a : ℕ × ℕ in reg η, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < a.1 ∧ η ≤ (a.2 : ℝ) / a.1 ∧ (a.2 : ℝ) / a.1 ≤ 1 - η ∧
    0 < (a.2 : ℝ) / a.1 ∧ (a.2 : ℝ) / a.1 < 1 ∧ (tab a).Nonempty := by
  refine reg_iff.2 ⟨1, fun n d hn a b c => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : η ≤ (d : ℝ) / n := by rwa [le_div_iff₀ n0]
  have e2 : (d : ℝ) / n ≤ 1 - η := by rwa [div_le_iff₀ n0]
  have d0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) a
  have dn : (d : ℝ) < n := by nlinarith
  exact ⟨hn, by exact_mod_cast d0, by exact_mod_cast dn, e1, e2, by linarith, by linarith, c⟩

lemma prb_compl {Ω : Type} {S : Finset Ω} (hS : S.Nonempty) (P : Ω → Prop) : prb S (fun ω => ¬ P ω) = 1 - prb S P := by
  have := prb_diff (S := S) (P := fun _ => True) (Q := P) fun _ _ _ => trivial
  simp only [true_and] at this
  rw [this]; congr 1; rw [prb_avg]; simp [avg_one hS]

lemma one_sided (hη : 0 < η) {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ∃ I : Index a.1, #I.2 = h ∧ γ * a.1 < total f X I - a.1 * BallsNormal.bern h (a.2 / a.1) f)
      (reg η) (𝓝 0) := by
  have h0 : 0 < h := lt_of_lt_of_le two_pos (BallsNormal.nonaffine_two hf)
  have hs : (univ : Finset Bool).Nonempty := univ_nonempty
  have T0 : 0 < tauMax h f := by unfold tauMax; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx⟩ := (G_top.eventually_const_lt (show 1 - ε / 2 < 1 by linarith)).exists
  have v := (gumbel_one (sides := univ) h0 hs hη hf x).eventually_const_lt hx
  have lev : Tendsto (fun n : ℕ => level univ h x n * (1 / Real.sqrt n)) atTop (𝓝 0) := by
    have t1 := scale_small (h := h) (sides := univ) h0 hs 1
    have t2 : Tendsto (fun n : ℕ => x / scale (number univ h n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (scale_top (number_top h0 hs))
    have t3 : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have := t1.add (t2.mul t3)
    rw [mul_zero, add_zero] at this
    exact this.congr fun n => by unfold level; ring
  filter_upwards [v, facts hη, (reg_fst (η := η)).eventually (lev.eventually_lt_const (show 0 < γ / tauMax h f by positivity)), card_two (sides := univ) h0 hs,
    (reg_fst (η := η)).eventually ((scale_top (number_top (h := h) (sides := univ) h0 hs)).eventually_gt_atTop 0)] with a v fa le c b0
  obtain ⟨n0, d0, dn, p0, p1, q0, q1, ne⟩ := fa
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prb_nonneg _ _)]
  have n0r : (0 : ℝ) < a.1 := by exact_mod_cast n0
  have sub : prb (tab a) (fun X => ∃ I : Index a.1, #I.2 = h ∧ γ * a.1 < total f X I - a.1 * BallsNormal.bern h (a.2 / a.1) f) ≤
      prb (tab a) fun X => ¬ tops univ h f 0 a X ≤ x := by
    refine prb_mono fun X hX => ?_
    rintro ⟨I, i1, i2⟩ q
    have q := (top_zero c x).1 q ⟨I, mem_indices.2 ⟨mem_univ _, i1⟩⟩
    refine absurd q (not_le.2 ?_)
    rw [value_iff b0]
    have lin := BallsNormal.linear n0 d0 dn hf (mem_filter.1 hX).2 I i1
    unfold total at i2
    rw [lin, add_sub_cancel_left] at i2
    have t0 := BallsNormal.tau_pos q0 q1 hf
    have t1 := tau_le q0 q1 h0 f
    set W := BallsNormal.score h (a.2 / a.1) f X I
    have sq : 0 < Real.sqrt a.1 := Real.sqrt_pos.2 n0r
    have Wp : 0 < W := by
      by_contra r; push Not at r; nlinarith [mul_pos hγ n0r]
    have w1 : γ * a.1 < tauMax h f * W := i2.trans_le (mul_le_mul_of_nonneg_right t1 Wp.le)
    change level univ h x a.1 < W / Real.sqrt a.1
    rw [mul_one_div, div_lt_div_iff₀ sq T0] at le
    rw [lt_div_iff₀ sq]
    have ss : Real.sqrt a.1 * Real.sqrt a.1 = a.1 := Real.mul_self_sqrt n0r.le
    have : (level univ h x a.1 * Real.sqrt a.1) * tauMax h f < W * tauMax h f := by nlinarith
    exact lt_of_mul_lt_mul_right this T0.le
  rw [prb_compl ne] at sub
  linarith

theorem two_sided (hη : 0 < η) {f : ℕ → ℝ} (hf : BallsNormal.Nonaffine h f) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ∃ I : Index a.1, #I.2 = h ∧ γ * a.1 < |total f X I - a.1 * BallsNormal.bern h (a.2 / a.1) f|)
      (reg η) (𝓝 0) := by
  have hf' : BallsNormal.Nonaffine h fun t => -f t := by
    rintro ⟨a, b, H⟩; exact hf ⟨-a, -b, fun t ht => by linarith [H t ht]⟩
  have s := (one_sided hη hf hγ).add (one_sided hη hf' hγ)
  rw [add_zero] at s
  refine squeeze_zero (fun _ => prb_nonneg _ _) (fun a => prb_le_add fun X _ => ?_) s
  rintro ⟨I, i1, i2⟩
  have e1 : total (fun t => -f t) X I = -total f X I := by unfold total; rw [sum_neg_distrib]
  have e2 : BallsNormal.bern h (a.2 / a.1) (fun t => -f t) = -BallsNormal.bern h (a.2 / a.1) f := by
    unfold BallsNormal.bern; rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ => by ring
  rcases lt_abs.1 i2 with r | r
  · exact Or.inl ⟨I, i1, r⟩
  · exact Or.inr ⟨I, i1, by rw [e1, e2]; linarith⟩

lemma bern_top (h : ℕ) (p : ℝ) : BallsNormal.bern h p (fun t => if t = h then 1 else 0) = p ^ h := by
  unfold BallsNormal.bern
  rw [sum_eq_single h]
  · simp
  · intro t _ q; simp [q]
  · intro q; exact absurd (mem_range.2 (Nat.lt_succ_self _)) q

lemma nonaffine_top (h2 : 2 ≤ h) : BallsNormal.Nonaffine h fun t => if t = h then 1 else 0 := by
  rintro ⟨a, b, H⟩
  have h0 := H 0 (by omega)
  have h1 := H 1 (by omega)
  have hh := H h le_rfl
  dsimp only at h0 h1 hh
  rw [ite_eq_right (by omega)] at h0 h1
  rw [ite_eq_left rfl] at hh
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at h0 h1
  rw [← h0] at h1 hh
  have : b = 0 := by linarith
  rw [this] at hh; simp at hh

/-- All counts of full columns on at most k rows are close to their means. -/
def Full {n : ℕ} (k : ℕ) (γ p : ℝ) (X : BallsStrip.Table n) : Prop :=
  ∀ C : Finset (Fin n), #C ≤ k → |(∑ j, ∏ i ∈ C, (if X i j then (1 : ℝ) else 0)) - n * p ^ #C| ≤ γ * n

lemma expand {n : ℕ} (A : Finset (Fin n)) (z : Fin n → Bool) (x : Fin n → ℝ) :
    ∏ i ∈ A, (if z i then x i else 1 - x i) =
      ∑ B ∈ (A.filter fun i => z i = false).powerset, (-1) ^ #B * ∏ i ∈ (A.filter fun i => z i = true) ∪ B, x i := by
  rw [← prod_filter_mul_prod_filter_not A fun i => z i = true]
  have e1 : ∏ i ∈ A with z i = true, (if z i then x i else 1 - x i) = ∏ i ∈ A with z i = true, x i :=
    prod_congr rfl fun i hi => ite_eq_left (mem_filter.1 hi).2
  have e0 : (A.filter fun i => ¬ z i = true) = A.filter fun i => z i = false := filter_congr fun i _ => by simp
  have e2 : ∏ i ∈ A with z i = false, (if z i then x i else 1 - x i) = ∏ i ∈ A with z i = false, (-x i + 1) :=
    prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]; simp; ring
  rw [e1, e0, e2, prod_add, mul_sum]
  refine sum_congr rfl fun B hB => ?_
  have dis : Disjoint (A.filter fun i => z i = true) B := by
    rw [disjoint_left]; intro i a b
    have a := (mem_filter.1 a).2
    have b := (mem_filter.1 (mem_powerset.1 hB b)).2
    rw [a] at b; exact absurd b (by decide)
  rw [prod_union dis, prod_const_one, mul_one, prod_neg]; ring

lemma pat_of_full {n k : ℕ} {γ p : ℝ} {X : BallsStrip.Table n} (hγ : 0 ≤ γ) (H : Full k γ p X) : BallsShape.Pat k (2 ^ k * γ) p X := by
  intro A hA z
  have c : (#{j | ∀ i ∈ A, X i j = z i} : ℝ) = ∑ j, ∏ i ∈ A, (if z i then (if X i j then (1 : ℝ) else 0) else 1 - (if X i j then (1 : ℝ) else 0)) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun j _ => ?_
    split_ifs with q
    · exact (prod_eq_one fun i hi => by rw [q i hi]; cases z i <;> simp).symm
    · push Not at q
      obtain ⟨i, i1, i2⟩ := q
      refine (prod_eq_zero i1 ?_).symm
      revert i2; cases X i j <;> cases z i <;> simp
  have d : ∏ i ∈ A, BallsEnt.bit p (z i) = ∏ i ∈ A, (if z i then p else 1 - p) := prod_congr rfl fun i _ => by unfold BallsEnt.bit; cases z i <;> simp
  rw [c, d]
  simp only [expand]
  rw [sum_comm]
  have dis : ∀ B ∈ (A.filter fun i => z i = false).powerset, (A.filter fun i => z i = true) ∪ B ⊆ A := fun B hB =>
    union_subset (filter_subset _ _) ((mem_powerset.1 hB).trans (filter_subset _ _))
  rw [mul_sum, ← sum_sub_distrib]
  have one : ∀ B ∈ (A.filter fun i => z i = false).powerset,
      |∑ j, (-1) ^ #B * ∏ i ∈ (A.filter fun i => z i = true) ∪ B, (if X i j then (1 : ℝ) else 0) - n * ((-1) ^ #B * ∏ _i ∈ (A.filter fun i => z i = true) ∪ B, p)| ≤ γ * n := fun B hB => by
    have := H _ ((card_le_card (dis B hB)).trans hA)
    rw [← mul_sum, prod_const, show ∀ a b : ℝ, (-1) ^ #B * a - n * ((-1) ^ #B * b) = (-1) ^ #B * (a - n * b) from fun a b => by ring, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact this
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ one).trans ?_)
  rw [card_powerset, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  exact pow_le_pow_right₀ (by norm_num) ((card_le_card (filter_subset _ _)).trans hA)

lemma full_eq {n : ℕ} (X : BallsStrip.Table n) (C : Finset (Fin n)) :
    ∑ j, ∏ i ∈ C, (if X i j then (1 : ℝ) else 0) = total (fun t => if t = #C then 1 else 0) X (true, C) := by
  unfold total
  refine sum_congr rfl fun j _ => ?_
  have e : BallsNormal.ones X (true, C) j = #{i ∈ C | X i j = true} := rfl
  rw [e]; dsimp only
  split_ifs with q
  · exact prod_eq_one fun i hi => ite_eq_left (card_filter_eq_iff.1 q i hi)
  · have : ¬ ∀ i ∈ C, X i j = true := fun r => q (card_filter_eq_iff.2 r)
    push Not at this
    obtain ⟨i, i1, i2⟩ := this
    exact prod_eq_zero i1 (ite_eq_right i2)

lemma full_eq' {n : ℕ} (X : BallsStrip.Table n) (C : Finset (Fin n)) :
    ∑ j, ∏ i ∈ C, (if BallsFill.transpose X i j then (1 : ℝ) else 0) = total (fun t => if t = #C then 1 else 0) X (false, C) := by
  rw [full_eq]; rfl

/-- The pattern test holds with probability tending to one, for the table and its transpose. -/
theorem patterns (hη : 0 < η) (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ¬ (BallsShape.Pat k γ (a.2 / a.1) X ∧ BallsShape.Pat k γ (a.2 / a.1) (BallsFill.transpose X))) (reg η) (𝓝 0) := by
  have g0 : 0 < γ / 2 ^ k := by positivity
  have s := tendsto_finsetSum (Icc 2 k) fun h hh => two_sided (h := h) hη (nonaffine_top (mem_Icc.1 hh).1) g0
  rw [sum_const_zero] at s
  refine squeeze_zero' (Eventually.of_forall fun _ => prb_nonneg _ _) ?_ s
  filter_upwards [facts hη] with a fa
  obtain ⟨n0, d0, dn, p0, p1, q0, q1, ne⟩ := fa
  have n0r : (0 : ℝ) < a.1 := by exact_mod_cast n0
  refine prb_le_sum _ fun X hX hn => ?_
  by_contra q
  push Not at q
  have reg := (mem_filter.1 hX).2
  have all : ∀ (s : Bool) (C : Finset (Fin a.1)), #C ≤ k →
      |total (fun t => if t = #C then 1 else 0) X (s, C) - a.1 * ((a.2 : ℝ) / a.1) ^ #C| ≤ γ / 2 ^ k * a.1 := by
    intro s C hC
    by_cases c2 : 2 ≤ #C
    · have := q #C (mem_Icc.2 ⟨c2, hC⟩) (s, C) rfl
      rwa [bern_top] at this
    · have z : total (fun t => if t = #C then 1 else 0) X (s, C) = a.1 * ((a.2 : ℝ) / a.1) ^ #C := by
        rcases Nat.lt_or_ge 0 #C with c | c
        · obtain ⟨i, rfl⟩ := card_eq_one.1 (show #C = 1 by omega)
          cases s
          · rw [← full_eq', card_singleton, pow_one]; simp only [prod_singleton]
            have := reg.2 i
            rw [card_filter] at this
            have : ∑ j, (if X j i = true then (1 : ℝ) else 0) = a.2 := by exact_mod_cast this
            unfold BallsFill.transpose; rw [this]; field_simp
          · rw [← full_eq, card_singleton, pow_one]; simp only [prod_singleton]
            have := reg.1 i
            rw [card_filter] at this
            have : ∑ j, (if X i j = true then (1 : ℝ) else 0) = a.2 := by exact_mod_cast this
            rw [this]; field_simp
        · obtain rfl := card_eq_zero.1 (Nat.le_zero.1 c)
          cases s
          · rw [← full_eq']; simp
          · rw [← full_eq]; simp
      rw [z, sub_self, abs_zero]; positivity
  have ee : 2 ^ k * (γ / 2 ^ k) = γ := by field_simp
  refine hn ⟨?_, ?_⟩
  · rw [← ee]; exact pat_of_full g0.le fun C hC => by rw [full_eq]; exact all true C hC
  · rw [← ee]; exact pat_of_full g0.le fun C hC => by rw [full_eq']; exact all false C hC

end BallsTypical
