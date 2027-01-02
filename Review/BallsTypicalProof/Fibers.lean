module

public import Review.BallsTypicalProof.Deviation
public import Review.BallsTypicalProof.Sharp

@[expose] public section

/-! # All fibers have their expected size given the scores -/

noncomputable section
namespace BallsTypical
open Finset Filter Topology BallsGumbel
open scoped Classical

variable {h : ℕ} {η : ℝ}

def one (t : ℕ) : ℝ := if t = 1 then 1 else 0

lemma nonaffine_mid {f : ℕ → ℝ} (h2 : 2 ≤ h) (f0 : f 0 = 0) (fh : f h = 0) (f1 : f 1 ≠ 0) : BallsNormal.Nonaffine h f := by
  rintro ⟨a, b, H⟩
  have h0 := H 0 (by omega)
  have h1 := H 1 (by omega)
  have hh := H h le_rfl
  rw [f0] at h0; rw [fh] at hh
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at h0 h1
  rw [← h0, zero_add] at hh h1
  have : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  exact f1 (h1.trans ((mul_eq_zero.1 hh.symm).resolve_right this))

lemma nonaffine_one (h2 : 2 ≤ h) : BallsNormal.Nonaffine h one :=
  nonaffine_mid h2 (by simp [one]) (by unfold one; rw [ite_eq_right (by omega)]) (by simp [one])

lemma vari_one (h2 : 2 ≤ h) : 0 < vari h 1 := by
  have : (2 : ℝ) ≤ h := by exact_mod_cast h2
  unfold vari; push_cast
  apply div_pos <;> nlinarith

lemma nonaffine_vari (h2 : 2 ≤ h) : BallsNormal.Nonaffine h (vari h) :=
  nonaffine_mid h2 (by simp [vari]) (by simp [vari]) (vari_one h2).ne'

lemma nonaffine_log (h2 : 2 ≤ h) : BallsNormal.Nonaffine h fun t => Real.log (h.choose t) := by
  refine nonaffine_mid h2 (by simp) (by simp) ?_
  rw [Nat.choose_one_right]
  exact (Real.log_pos (by exact_mod_cast h2)).ne'

lemma bern_vari (h2 : 2 ≤ h) (p : ℝ) : BallsNormal.bern h p (vari h) = p * (1 - p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
  have bin : ∑ t ∈ range (m + 1), p ^ t * (1 - p) ^ (m - t) * (m.choose t : ℝ) = 1 := by
    rw [← add_pow]; simp
  unfold BallsNormal.bern
  rw [sum_range_succ', sum_range_succ]
  have z : vari (m + 2) (m + 1 + 1) = 0 := by unfold vari; push_cast; ring
  have z0 : vari (m + 2) 0 = 0 := by unfold vari; push_cast; ring
  rw [z, z0, mul_zero, mul_zero, add_zero, add_zero]
  refine Eq.trans (b := p * (1 - p) * ∑ t ∈ range (m + 1), p ^ t * (1 - p) ^ (m - t) * (m.choose t : ℝ)) ?_ (by rw [bin, mul_one])
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have ht := Nat.lt_succ_iff.1 (mem_range.1 ht)
  have c : ((m + 2).choose (t + 1) : ℝ) * ((t + 1) * (m + 1 - t)) = (m + 2) * (m + 1) * m.choose t := by
    have a1 : ((m + 1 : ℕ) + 1) * (m + 1).choose t = (m + 1 + 1).choose (t + 1) * (t + 1) := Nat.add_one_mul_choose_eq (m + 1) t
    have a2 : (m + 1).choose t * (m + 1 - t) = (m + 1) * m.choose t := by
      have := Nat.choose_mul_succ_eq m t
      rw [mul_comm (m.choose t)] at this; exact this.symm
    have a1 : ((m : ℝ) + 1 + 1) * (m + 1).choose t = (m + 1 + 1).choose (t + 1) * (t + 1) := by exact_mod_cast a1
    have a2 : ((m + 1).choose t : ℝ) * (m + 1 - t) = (m + 1) * m.choose t := by
      rw [← Nat.cast_add_one, ← Nat.cast_sub (by omega)]; exact_mod_cast a2
    linear_combination (-(m : ℝ) - 1 + t) * a1 + (m + 2) * a2
  have e : m + 2 - (t + 1) = m - t + 1 := by omega
  have v : vari (m + 2) (t + 1) = (t + 1) * (m + 1 - t) / ((m + 2) * (m + 1)) := by unfold vari; push_cast; ring_nf
  rw [e, v, pow_succ, pow_succ]
  have : ((m : ℝ) + 2) * (m + 1) ≠ 0 := by positivity
  field_simp
  linear_combination p * p ^ t * (1 - p) * (1 - p) ^ (m - t) * c

/-- The fiber of an index; true stands for rows. -/
def fiber {n : ℕ} (d : ℕ) (X : BallsStrip.Table n) (I : Index n) : ℕ :=
  if I.1 then #(BallsFill.rowFiber d I.2 X) else #(BallsFill.colFiber d I.2 X)

def scoreOf (h : ℕ) {n : ℕ} (X : BallsStrip.Table n) (I : Index n) : ℝ := total (fun t => Real.log (h.choose t)) X I

/-- The factor C_n. -/
def factorC (h : ℕ) (a : ℕ × ℕ) : ℝ := Real.sqrt h / Real.sqrt (2 * Real.pi * (a.1 * ((a.2 : ℝ) / a.1 * (1 - a.2 / a.1)))) ^ (h - 1)

lemma sharp_fiber {h : ℕ} (h2 : 2 ≤ h) {ρ : ℝ} (hρ : 0 < ρ) : ∃ K : ℝ, 0 < K ∧ ∀ (n d : ℕ) (X : BallsStrip.Table n) (I : Index n), 0 < n → BallsStrip.Regular X d → #I.2 = h →
    ρ * n ≤ total one X I →
      |fiber d X I / Real.exp (scoreOf h X I) * (Real.sqrt (2 * Real.pi * total (vari h) X I) ^ (h - 1) / Real.sqrt h) - 1| ≤ K / n := by
  obtain ⟨K, K0, H⟩ := sharp_count h2 hρ
  refine ⟨K, K0, ?_⟩
  have row : ∀ (n d : ℕ) (X : BallsStrip.Table n) (A : Finset (Fin n)), 0 < n → BallsStrip.Regular X d → #A = h →
    ρ * n ≤ total one X (true, A) →
      |#(BallsFill.rowFiber d A X) / Real.exp (scoreOf h X (true, A)) * (Real.sqrt (2 * Real.pi * total (vari h) X (true, A)) ^ (h - 1) / Real.sqrt h) - 1| ≤ K / n := by
    intro n d X A hn hX hA ho
    have L := H A (by rw [Fintype.card_coe]; exact hA) n d (fun j => BallsFill.ones X A j) hn (fun j => hA ▸ BallsFill.ones_le X A j)
      (hA ▸ BallsFill.ones_total hX A) (by
        refine ho.trans (le_of_eq ?_)
        unfold total one; rw [card_filter]; push_cast; rfl)
    rw [← BallsFill.fiber_card hX A] at L
    have e : Real.exp (scoreOf h X (true, A)) = ∏ j, (h.choose (BallsFill.ones X A j) : ℝ) := by
      have := BallsFill.exp_score A X
      rw [hA] at this; rw [← this]; unfold BallsFill.score; rw [hA]; rfl
    rw [e]; exact L
  rintro n d X ⟨s, A⟩ hn hX hA ho
  cases s
  · have := row n d (BallsFill.transpose X) A hn ⟨hX.2, hX.1⟩ hA ho
    rw [← BallsFill.colFiber_card] at this
    exact this
  · exact row n d X A hn hX hA ho

/-- With probability tending to one all fibers are C exp(S) up to a factor near one. -/
theorem fibers (hη : 0 < η) (h2 : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a : ℕ × ℕ => prb (tab a) fun X => ∃ I : Index a.1, #I.2 = h ∧
      ε < |fiber a.2 X I / (factorC h a * Real.exp (scoreOf h X I)) - 1|) (reg η) (𝓝 0) := by
  have cont : Tendsto (fun x : ℝ × ℝ => (1 + x.1) / Real.sqrt (1 + x.2) ^ (h - 1)) (𝓝 (0, 0)) (𝓝 1) := by
    have : ContinuousAt (fun x : ℝ × ℝ => (1 + x.1) / Real.sqrt (1 + x.2) ^ (h - 1)) (0, 0) := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    simpa [ContinuousAt] using this
  obtain ⟨δ, δ0, hδ⟩ := Metric.tendsto_nhds_nhds.1 cont ε hε
  have hρ : 0 < η ^ h / 2 := by positivity
  obtain ⟨K, K0, S⟩ := sharp_fiber h2 hρ
  have g : 0 < δ / 2 * η ^ 2 := by positivity
  have s := (two_sided hη (nonaffine_one h2) hρ).add (two_sided hη (nonaffine_vari h2) g)
  rw [add_zero] at s
  refine squeeze_zero' (Eventually.of_forall fun _ => prb_nonneg _ _) ?_ s
  have kn : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [facts hη, (reg_fst (η := η)).eventually (kn.eventually_lt_const δ0)] with a fa ka
  obtain ⟨n0, d0, dn, p0, p1, q0, q1, ne⟩ := fa
  have n0r : (0 : ℝ) < a.1 := by exact_mod_cast n0
  refine prb_le_add fun X hX => ?_
  rintro ⟨I, i1, i2⟩
  by_contra q
  push Not at q
  have q1' := q.1 I i1
  have q2' := q.2 I i1
  set p : ℝ := (a.2 : ℝ) / a.1
  have pq : 0 < 1 - p := by linarith
  have w : η ^ h ≤ BallsNormal.bern h p one := by
    unfold BallsNormal.bern
    refine le_trans ?_ (single_le_sum (fun t ht => mul_nonneg (BallsNormal.weight_pos q0 q1 (Nat.lt_succ_iff.1 (mem_range.1 ht))).le (by unfold one; split_ifs <;> norm_num)) (mem_range.2 (by omega : 1 < h + 1)))
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    rw [Nat.choose_one_right, pow_one, one, ite_eq_left rfl, mul_one]
    calc η ^ h = 1 * η * η ^ (h - 1) := by rw [one_mul, ← pow_succ']; congr 1; omega
      _ ≤ _ := by
        have : η ≤ 1 - p := by linarith
        gcongr
  have o : η ^ h / 2 * a.1 ≤ total one X I := by
    have := (abs_le.1 q1').1
    have : η ^ h * a.1 ≤ a.1 * BallsNormal.bern h p one := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left w n0r.le
    linarith
  have L := S a.1 a.2 X I n0 (mem_filter.1 hX).2 i1 o
  rw [bern_vari h2] at q2'
  set V := total (vari h) X I
  set s := p * (1 - p)
  have s0 : 0 < s := mul_pos q0 pq
  have s1 : η ^ 2 ≤ s := by rw [sq]; exact mul_le_mul p0 (by linarith) hη.le q0.le
  set x := fiber a.2 X I / Real.exp (scoreOf h X I) * (Real.sqrt (2 * Real.pi * V) ^ (h - 1) / Real.sqrt h) - 1 with hx
  set z := V / (a.1 * s) - 1 with hz
  have zb : |z| < δ := by
    have : z = (V - a.1 * s) / (a.1 * s) := by rw [hz]; field_simp
    rw [this, abs_div, abs_of_pos (mul_pos n0r s0), div_lt_iff₀ (mul_pos n0r s0)]
    refine q2'.trans_lt ?_
    have : δ / 2 * η ^ 2 * a.1 ≤ δ / 2 * s * a.1 := by gcongr
    have : 0 < δ * (s * a.1) := by positivity
    linarith
  have xb : |x| < δ := L.trans_lt ka
  have R := hδ (x := (x, z)) (by rw [Prod.dist_eq]; simpa [Real.dist_eq] using ⟨xb, zb⟩)
  rw [Real.dist_eq] at R
  have V0 : 0 < V := by
    have := (abs_le.1 q2').1
    have h3 : 0 < V / (a.1 * s) := by
      by_contra r; push Not at r
      have r1 := (hδ (x := (0, -1)) )
      have vo : vari h 1 * total one X I ≤ V := by
        unfold V total; rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        unfold one
        split_ifs with e
        · rw [e, mul_one]
        · rw [mul_zero]
          have le : BallsNormal.ones X I j ≤ h := i1 ▸ card_filter_le _ _
          have : (BallsNormal.ones X I j : ℝ) ≤ h := by exact_mod_cast le
          have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
          unfold vari
          apply div_nonneg <;> apply mul_nonneg <;> first | exact Nat.cast_nonneg _ | linarith
      have : 0 < vari h 1 * total one X I := mul_pos (vari_one h2) (lt_of_lt_of_le (by positivity) o)
      exact absurd r (not_le.2 (div_pos (by linarith) (mul_pos n0r s0)))
    exact (div_pos_iff_of_pos_right (mul_pos n0r s0)).1 h3
  have e1 : 1 + x = fiber a.2 X I / Real.exp (scoreOf h X I) * (Real.sqrt (2 * Real.pi * V) ^ (h - 1) / Real.sqrt h) := by rw [hx]; ring
  have e2 : 1 + z = V / (a.1 * s) := by rw [hz]; ring
  have e3 : Real.sqrt (2 * Real.pi * V) = Real.sqrt (V / (a.1 * s)) * Real.sqrt (2 * Real.pi * (a.1 * s)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have k1 : 0 < Real.sqrt (V / (a.1 * s)) := by positivity
  have k2 : 0 < Real.sqrt (2 * Real.pi * (a.1 * s)) := by have := Real.pi_pos; positivity
  have k3 : 0 < Real.sqrt h := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < h))
  have k4 := Real.exp_pos (scoreOf h X I)
  have key : fiber a.2 X I / (factorC h a * Real.exp (scoreOf h X I)) = (1 + x) / Real.sqrt (1 + z) ^ (h - 1) := by
    rw [e1, e2, e3, mul_pow]
    change _ / (Real.sqrt h / Real.sqrt (2 * Real.pi * (a.1 * s)) ^ (h - 1) * _) = _
    field_simp
  rw [key] at i2
  exact absurd i2 (not_lt.2 R.le)

end BallsTypical
