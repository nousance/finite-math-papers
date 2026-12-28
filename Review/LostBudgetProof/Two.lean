module

public import Review.LostBudgetProof.Point
public import Review.LostBudgetProof.Log

@[expose] public section

/-!
# Two types with all labels kept: no logarithm
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)} {S : Finset (Types G)} {J : ℕ}
  [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)} [IsProbabilityMeasure μ]

/-- Deviation of the mean of the single trials. -/
def drift (μ : Measure (Types G)) (ω : Draw S (sizes J)) : ℝ :=
  ∑ i, |middle (fun j => (ω j).2) i - ∑ s ∈ S, μ.real {s} * (vec G s).1 i|

/-- All errors together. -/
def total (μ : Measure (Types G)) (ω : Draw S (sizes J)) : ℝ :=
  1/2^J + 3 * off ω (.inl ()) + drift μ ω + extra ω + ∑ s : {s // s ∈ S}, μ.real {s.1} * missed s ω

theorem total_nonneg (ω : Draw S (sizes J)) : 0 ≤ total μ ω := by
  have h1 := off_nonneg ω (.inl ())
  have h2 : 0 ≤ drift μ ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 := extra_nonneg ω
  have h4 : 0 ≤ ∑ s : {s // s ∈ S}, μ.real {s.1} * missed s ω :=
    Finset.sum_nonneg fun s _ => mul_nonneg measureReal_nonneg (missed_nonneg s ω)
  have : (0:ℝ) < 1/2^J := by positivity
  unfold total
  linarith

theorem point_error (hG : G = ⊥) (cS : S.card ≤ 2) (hμ : ∀ᵐ x ∂μ, x ∈ S) (ω : Draw S (sizes J))
    {y' : Types G} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (min : ∀ (y : Types G) (w : ℝ), 0 ≤ w → w ≤ 1 →
      score (fun i => (ω i).2) y' t ≤ score (fun i => (ω i).2) y w + 1/2^J) :
    wasserstein G (pair (first fun i => (ω i).2) y' t) μ ≤ ENNReal.ofReal (14 * total μ ω) := by
  set d := fun i => (ω i).2 with hd
  set x := (ω (.inl ())).1.1 with hx
  obtain ⟨y, hy, w, w0, w1, e, all, eq0, eqm, comb⟩ := two_atoms cS hμ (x := x) (ω (.inl ())).1.2
  set a := off ω (.inl ()) with ha
  have a0 : 0 ≤ a := off_nonneg _ _
  have zx : typeDist G (first d) x = a := rfl
  have T0 := total_nonneg (μ := μ) ω
  have dr0 : 0 ≤ drift μ ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ex0 := extra_nonneg ω
  have ε0 : (0:ℝ) < 1/2^J := by positivity
  have M0 : 0 ≤ ∑ s : {s // s ∈ S}, μ.real {s.1} * missed s ω :=
    Finset.sum_nonneg fun s _ => mul_nonneg measureReal_nonneg (missed_nonneg s ω)
  -- the estimate of the distance
  have dist : w * |typeDist G y x - reach d| ≤ a + extra ω + ∑ s : {s // s ∈ S}, μ.real {s.1} * missed s ω := by
    by_cases yx : y = x
    · rw [eq0 yx, zero_mul]; linarith
    · have wm := eqm yx
      have o := reach_over ω hx.symm all
      have u := reach_under ω ⟨y, hy⟩ hx.symm
      have s := Finset.single_le_sum (f := fun s : {s // s ∈ S} => μ.real {s.1} * missed s ω)
        (fun s _ => mul_nonneg measureReal_nonneg (missed_nonneg s ω)) (Finset.mem_univ ⟨y, hy⟩)
      simp only [← wm] at s
      have m0 := missed_nonneg ⟨y, hy⟩ ω
      have b : |typeDist G y x - reach d| ≤ a + extra ω + missed ⟨y, hy⟩ ω := by
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ w * (a + extra ω + missed ⟨y, hy⟩ ω) := mul_le_mul_of_nonneg_left b w0
        _ = w * (a + extra ω) + w * missed ⟨y, hy⟩ ω := by ring
        _ ≤ 1 * (a + extra ω) + w * missed ⟨y, hy⟩ ω := by
          have := mul_le_mul_of_nonneg_right w1 (by linarith : 0 ≤ a + extra ω)
          linarith
        _ ≤ _ := by linarith
  -- the true pair matches the data
  have mean : ‖(vec G x).1 + w • ((vec G y).1 - (vec G x).1) - middle d‖ ≤ drift μ ω := by
    refine (pi_norm_le_iff_of_nonneg dr0).mpr fun i => ?_
    have one := Finset.single_le_sum (f := fun i => |middle d i - ∑ s ∈ S, μ.real {s} * (vec G s).1 i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    refine le_trans (le_of_eq ?_) one
    rw [comb fun s => (vec G s).1 i, abs_sub_comm, Real.norm_eq_abs]
    congr 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have fit : score d y w ≤ total μ ω - 1/2^J := by
    have n1 : ‖(vec G (first d)).1 + w • ((vec G y).1 - (vec G (first d)).1) - middle d‖ ≤
        a + drift μ ω := by
      have e1 : (vec G (first d)).1 + w • ((vec G y).1 - (vec G (first d)).1) - middle d =
          (1-w) • ((vec G (first d)).1 - (vec G x).1) +
            ((vec G x).1 + w • ((vec G y).1 - (vec G x).1) - middle d) := by
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ mean)
      rw [norm_smul, Real.norm_of_nonneg (by linarith), ← vec_dist hG, zx]
      exact mul_le_of_le_one_left a0 (by linarith)
    have n2 : w * |typeDist G y (first d) - reach d| ≤ a + w * |typeDist G y x - reach d| := by
      have k1 := typeDist_triangle y (first d) x
      have k2 := typeDist_triangle y x (first d)
      rw [typeDist_comm x, zx] at k2
      rw [zx] at k1
      have : |typeDist G y (first d) - reach d| ≤ a + |typeDist G y x - reach d| := by
        have h1 := abs_sub_le (typeDist G y (first d)) (typeDist G y x) (reach d)
        have h2 : |typeDist G y (first d) - typeDist G y x| ≤ a := by
          rw [abs_le]; constructor <;> linarith
        linarith
      calc _ ≤ w * (a + |typeDist G y x - reach d|) := mul_le_mul_of_nonneg_left this w0
        _ = w*a + w * |typeDist G y x - reach d| := by ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right w1 a0]
    unfold score total
    linarith
  have sm : score d y' t ≤ total μ ω := by have := min y w w0 w1; linarith
  have p1 (y : Types G) (t : ℝ) (t0 : 0 ≤ t) :
      ‖(vec G (first d)).1 + t • ((vec G y).1 - (vec G (first d)).1) - middle d‖ ≤ score d y t ∧
      t * |typeDist G y (first d) - reach d| ≤ score d y t :=
    ⟨le_add_of_nonneg_right (mul_nonneg t0 (abs_nonneg _)), le_add_of_nonneg_left (norm_nonneg _)⟩
  have big : score d y w ≤ total μ ω := by linarith
  have res := pair_close (y' := y') hG t0 t1 w0 w1 T0 (v := middle d) (R := reach d) (by
    rw [zx]; unfold total; linarith) ((p1 y' t t0).1.trans sm)
    ((p1 y' t t0).2.trans sm) ((p1 y w w0).1.trans big) ((p1 y w w0).2.trans big)
  rw [← e] at res
  exact res

/-! ## Means -/

theorem acc_first (J : ℕ) : 1/√((sizes J (.inl ()) : ℕ):ℝ) = 1/2^J := by
  have := acc_size (Nat.zero_le J)
  rw [Nat.sub_zero] at this
  rw [show sizes J (.inl ()) = 4^J from rfl, this, acc, pow_zero]

theorem off_mean (hμ : ∀ᵐ x ∂μ, x ∈ S) (i : Idx J) :
    expect μ S (sizes J) (fun ω => off ω i) ≤ (Fintype.card ι + 1) * (1/√((sizes J i : ℕ):ℝ)) := by
  refine (expect_one (sizes_pos J) hμ i fun x => typeDist G (seen G (sizes_pos J i) x.2) x.1.1).trans_le ?_
  exact joint_le hμ fun s => seen_mean (sizes_pos J i) s.1

theorem drift_mean (hG : G = ⊥) (hμ : ∀ᵐ x ∂μ, x ∈ S) :
    expect μ S (sizes J) (drift μ) ≤ Fintype.card ι * (2*(1/2^J)) := by
  have K0 : (0:ℝ) < ((4^J : ℕ):ℝ) := by positivity
  unfold drift
  rw [expect_sum]
  have one (i : ι) : expect μ S (sizes J) (fun ω => |middle (fun j => (ω j).2) i -
      ∑ s ∈ S, μ.real {s} * (vec G s).1 i|) ≤ 2*(1/2^J) := by
    let A : Finset (Idx J) := univ.image fun j : Fin (4^J) => .inr (.inl j)
    have inj : Function.Injective fun j : Fin (4^J) => (.inr (.inl j) : Idx J) := fun a b h => by
      simpa using h
    have cA : A.card = 4^J := by
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    have b := block_mean (μ := μ) (sizes_pos J) hμ (A := A)
      (Finset.card_pos.mp (by rw [cA]; positivity)) (fun k x => (vec G (seen G (sizes_pos J k) x.2)).1 i)
      fun k x y => by
        have h1 := (simplex_le_one (vec G (seen G (sizes_pos J k) x.2)) i).2
        have h2 := (simplex_le_one (vec G (seen G (sizes_pos J k) y.2)) i).1
        linarith
    have m (k : Idx J) : ∑ x, joint μ S (sizes J k) x * (vec G (seen G (sizes_pos J k) x.2)).1 i =
        ∑ s ∈ S, μ.real {s} * (vec G s).1 i := by
      rw [joint_sum fun x => (vec G (seen G (sizes_pos J k) x.2)).1 i,
        ← Finset.sum_coe_sort S fun s => μ.real {s} * (vec G s).1 i]
      exact Finset.sum_congr rfl fun s _ => by rw [seen_unbiased hG]
    simp only [m] at b
    have e (ω : Draw S (sizes J)) : |middle (fun j => (ω j).2) i - ∑ s ∈ S, μ.real {s} * (vec G s).1 i| =
        1/((4^J : ℕ):ℝ) * |∑ k ∈ A, ((vec G (seen G (sizes_pos J k) (ω k).2)).1 i -
          ∑ s ∈ S, μ.real {s} * (vec G s).1 i)| := by
      have ab (Z : ℝ) : 1/((4^J : ℕ):ℝ) * |Z| = |1/((4^J : ℕ):ℝ) * Z| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1/((4^J : ℕ):ℝ))]
      rw [ab]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, cA, Finset.sum_image fun a _ b _ h => inj h, middle,
        nsmul_eq_mul]
      field_simp
    simp only [e]
    rw [expect_mul]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
    have s := acc_first J
    change 1/√((4^J : ℕ):ℝ) = _ at s
    rw [cA, ← s]
    have rr := Real.mul_self_sqrt K0.le
    have r0 := Real.sqrt_pos.mpr K0
    rw [mul_left_comm]
    congr 1
    rw [one_div_mul_eq_div, div_eq_div_iff K0.ne' r0.ne', one_mul, rr]
  refine (Finset.sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem extra_mean (hμ : ∀ᵐ x ∂μ, x ∈ S) :
    expect μ S (sizes J) extra ≤ 12 * Fintype.card ι * (1/2^J) := by
  unfold extra
  rw [expect_sum]
  have one (p : (Σ l : Fin (J+1), Fin (3^(l:ℕ)))) : expect μ S (sizes J) (fun ω =>
      max 0 (off ω (.inr (.inr p)) - 3*(p.1:ℕ)*acc J p.1)) ≤
        acc J p.1 * Real.exp (-(3*(p.1:ℕ))) * (Fintype.card ι * 3) := by
    have σ0 := acc_pos J p.1
    have r : √((sizes J (.inr (.inr p)) : ℕ):ℝ) = 1/acc J p.1 := by
      have := acc_size (J := J) (l := p.1) (by omega)
      change 1/√((sizes J (.inr (.inr p)) : ℕ):ℝ) = _ at this
      rw [← this, one_div_one_div]
    have pt (ω : Draw S (sizes J)) : max 0 (off ω (.inr (.inr p)) - 3*(p.1:ℕ)*acc J p.1) ≤
        acc J p.1 * Real.exp (-(3*(p.1:ℕ))) *
          Real.exp (√((sizes J (.inr (.inr p)) : ℕ):ℝ) * off ω (.inr (.inr p))) := by
      rw [mul_assoc (acc J p.1), ← Real.exp_add, r]
      refine max_le (by positivity) ?_
      have := Real.add_one_le_exp (-(3*(p.1:ℕ)) + 1/acc J p.1 * off ω (.inr (.inr p)))
      have := mul_le_mul_of_nonneg_left (by linarith : -(3*(p.1:ℕ)) + 1/acc J p.1 * off ω (.inr (.inr p)) ≤
        Real.exp (-(3*(p.1:ℕ)) + 1/acc J p.1 * off ω (.inr (.inr p)))) σ0.le
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    refine (expect_mono pt).trans ?_
    rw [expect_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (expect_one (sizes_pos J) hμ (.inr (.inr p)) fun x => Real.exp (√((sizes J (.inr (.inr p)) : ℕ):ℝ) *
      typeDist G (seen G (sizes_pos J (.inr (.inr p))) x.2) x.1.1)).trans_le ?_
    exact joint_le hμ fun s => seen_exp (sizes_pos J _) s.1
  refine (Finset.sum_le_sum fun p _ => one p).trans ?_
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e (l : Fin (J+1)) : ((3^(l:ℕ) : ℕ):ℝ) * (acc J l * Real.exp (-(3*((l:ℕ):ℝ))) * (Fintype.card ι * 3)) =
      (3*Fintype.card ι*(1/2^J)) * ((6:ℝ)^(l:ℕ) * Real.exp (-(3*((l:ℕ):ℝ)))) := by
    rw [acc, show (6:ℝ) = 3*2 by norm_num, mul_pow]; push_cast; ring
  simp only [e]
  rw [← Finset.mul_sum]
  have s : ∑ l : Fin (J+1), (6:ℝ)^(l:ℕ) * Real.exp (-(3*((l:ℕ):ℝ))) ≤ 4 := by
    calc _ ≤ ∑ l : Fin (J+1), (3/4:ℝ)^(l:ℕ) := Finset.sum_le_sum fun l _ => six_eight l
      _ = ∑ l ∈ range (J+1), (3/4:ℝ)^l := Fin.sum_univ_eq_sum_range (fun l => (3/4:ℝ)^l) _
      _ ≤ 1/(1-3/4) := geometric (by norm_num) (by norm_num) _
      _ = 4 := by norm_num
  calc _ ≤ (3*(Fintype.card ι:ℝ)*(1/2^J)) * 4 := mul_le_mul_of_nonneg_left s (by positivity)
    _ = _ := by ring

theorem level_card (l : Fin (J+1)) : (level J l).card = 3^(l:ℕ) := by
  rw [level, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b h
  simpa using h

theorem level_mem {l l' : Fin (J+1)} {i : Idx J} (h : i ∈ level J l) (h' : i ∈ level J l') : l = l' := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨b, _, e⟩ := Finset.mem_image.mp h'
  simp only [Sum.inr.injEq, Sigma.mk.injEq] at e
  exact e.1.symm

theorem first_not (l : Fin (J+1)) : (.inl () : Idx J) ∉ level J l := by simp [level]

theorem none_mean (hμ : ∀ᵐ x ∂μ, x ∈ S) (y : {s // s ∈ S}) {A : Finset (Idx J)} (hA : .inl () ∉ A) :
    expect μ S (sizes J) (none A y) = (1 - μ.real {y.1})^A.card := by
  have := expect_none (μ := μ) (sizes_pos J) hμ A y hA fun _ => 1
  simp only [mul_one, joint_total (sizes_pos J _) hμ] at this
  exact this

theorem missed_mean (hμ : ∀ᵐ x ∂μ, x ∈ S) (y : {s // s ∈ S}) :
    μ.real {y.1} * expect μ S (sizes J) (missed y) ≤ (55 + 108*(Fintype.card ι + 1)) * (1/2^J) := by
  set q := μ.real {y.1} with hq
  have q0 : 0 ≤ q := measureReal_nonneg
  have q1 : q ≤ 1 := measureReal_le_one
  have m0 : (0:ℝ) ≤ Fintype.card ι + 1 := by positivity
  have ε0 : (0:ℝ) < 1/2^J := by positivity
  have bn (l : Fin (J+1)) : (.inl () : Idx J) ∉ before J l := by
    unfold before; split_ifs
    · simp
    · exact first_not _
  unfold missed
  rw [expect_add, expect_sum, mul_add, Finset.mul_sum]
  have last : q * expect μ S (sizes J) (none (level J (Fin.last J)) y) ≤ 1/2^J := by
    rw [none_mean hμ y (first_not _), level_card]
    refine (absent q0 q1 (Nat.one_le_pow _ _ (by norm_num))).trans ?_
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have term (l : Fin (J+1)) : q * expect μ S (sizes J) (fun ω => none (before J l) y ω * (3*(l:ℕ)*acc J l) +
      ∑ i ∈ level J l, none (before J l) y ω * (mark y (ω i) * off ω i)) ≤
        (1/2^J) * (9*(((l:ℕ):ℝ)*(2/3)^(l:ℕ)) + 36*(Fintype.card ι + 1)*(2/3)^(l:ℕ)) := by
    have σ0 := acc_pos J l
    have single (i : Idx J) (hi : i ∈ level J l) :
        expect μ S (sizes J) (fun ω => none (before J l) y ω * (mark y (ω i) * off ω i)) ≤
          (1-q)^(before J l).card * (q * ((Fintype.card ι + 1) * acc J l)) := by
      have ni : i ∉ before J l := by
        unfold before
        split_ifs with h0
        · simp
        · intro h
          have := congrArg Fin.val (level_mem hi h)
          simp only at this
          omega
      have a := expect_none (μ := μ) (sizes_pos J) hμ (before J l) y ni
        fun x => mark y x * typeDist G (seen G (sizes_pos J i) x.2) x.1.1
      change expect μ S (sizes J) (fun ω => none (before J l) y ω * (mark y (ω i) * off ω i)) = _ at a
      rw [a]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
      rw [joint_sum, Finset.sum_eq_single y]
      · refine mul_le_mul_of_nonneg_left ?_ q0
        simp only [mark, ite_true, one_mul]
        refine (seen_mean (sizes_pos J i) y.1).trans (le_of_eq ?_)
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
        rw [← acc_size (J := J) (l := l) (by omega)]
        rfl
      · intro s _ hs
        simp [mark, hs]
      · simp
    have E : expect μ S (sizes J) (fun ω => none (before J l) y ω * (3*(l:ℕ)*acc J l) +
        ∑ i ∈ level J l, none (before J l) y ω * (mark y (ω i) * off ω i)) ≤
          (1-q)^(before J l).card * (3*(l:ℕ)*acc J l) +
            3^(l:ℕ) * ((1-q)^(before J l).card * (q * ((Fintype.card ι + 1) * acc J l))) := by
      rw [expect_add, expect_sum]
      refine add_le_add (le_of_eq ?_) ((Finset.sum_le_sum single).trans (le_of_eq ?_))
      · have : (fun ω : Draw S (sizes J) => none (before J l) y ω * (3*(l:ℕ)*acc J l)) =
            fun ω => (3*(l:ℕ)*acc J l) * none (before J l) y ω := funext fun _ => mul_comm _ _
        rw [this, expect_mul, none_mean hμ y (bn l), mul_comm]
      · rw [Finset.sum_const, level_card, nsmul_eq_mul]; push_cast; ring
    refine (mul_le_mul_of_nonneg_left E q0).trans ?_
    set N := (before J l).card with hN
    have split : q * ((1-q)^N * (3*(l:ℕ)*acc J l) + 3^(l:ℕ) * ((1-q)^N * (q * ((Fintype.card ι + 1) * acc J l)))) =
        (q*(1-q)^N) * (3*(l:ℕ)*acc J l) + (q^2*(1-q)^N) * (3^(l:ℕ) * ((Fintype.card ι + 1) * acc J l)) := by ring
    rw [split]
    by_cases h0 : (l:ℕ) = 0
    · have N0 : N = 0 := by rw [hN]; unfold before; simp [h0]
      rw [N0, h0, acc]
      have : q^2 ≤ 1 := pow_le_one₀ q0 q1
      have k := mul_le_mul_of_nonneg_right this (mul_nonneg m0 ε0.le)
      have k2 := mul_nonneg m0 ε0.le
      simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, zero_add]
      linarith
    · obtain ⟨j, hj⟩ : ∃ j, (l:ℕ) = j+1 := ⟨l-1, by omega⟩
      have N1 : N = 3^j := by
        rw [hN]; unfold before
        rw [dite_eq_right h0, level_card]
        congr 1; simp only; omega
      have n1 : 1 ≤ N := by rw [N1]; exact Nat.one_le_pow _ _ (by norm_num)
      have b1 := absent q0 q1 n1
      have b2 := absent_sq q0 q1 n1
      refine (add_le_add (mul_le_mul_of_nonneg_right b1 (by positivity))
        (mul_le_mul_of_nonneg_right b2 (by positivity))).trans (le_of_eq ?_)
      rw [N1, hj, acc]
      push_cast
      rw [div_pow]
      field_simp
      ring
  refine (add_le_add (Finset.sum_le_sum fun l _ => term l) last).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 : ∑ l : Fin (J+1), ((l:ℕ):ℝ)*(2/3)^(l:ℕ) ≤ 6 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => (l:ℝ)*(2/3)^l) (J+1)]; exact weighted _
  have s2 : ∑ l : Fin (J+1), (2/3:ℝ)^(l:ℕ) ≤ 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => (2/3:ℝ)^l) (J+1)]
    refine (geometric (by norm_num) (by norm_num) _).trans (by norm_num)
  have k1 := mul_le_mul_of_nonneg_left s2 (by positivity : (0:ℝ) ≤ 36*(Fintype.card ι + 1))
  have := mul_le_mul_of_nonneg_left (by linarith : 9*(∑ l : Fin (J+1), ((l:ℕ):ℝ)*(2/3)^(l:ℕ)) +
    36*(Fintype.card ι + 1)*(∑ l : Fin (J+1), (2/3:ℝ)^(l:ℕ)) ≤ 9*6 + 36*(Fintype.card ι + 1)*3) ε0.le
  linarith

theorem total_mean (hG : G = ⊥) (cS : S.card ≤ 2) (hμ : ∀ᵐ x ∂μ, x ∈ S) :
    expect μ S (sizes J) (total μ) ≤ (400*(Fintype.card ι + 1)) * (1/2^J) := by
  have ε0 : (0:ℝ) < 1/2^J := by positivity
  have a1 := off_mean hμ (J := J) (.inl ())
  rw [acc_first] at a1
  have a2 := drift_mean (J := J) hG hμ
  have a3 := extra_mean (J := J) hμ
  have a4 : expect μ S (sizes J) (fun ω => ∑ s : {s // s ∈ S}, μ.real {s.1} * missed s ω) ≤
      2 * ((55 + 108*(Fintype.card ι + 1)) * (1/2^J)) := by
    rw [expect_sum]
    simp only [expect_mul]
    refine (Finset.sum_le_sum fun s _ => missed_mean hμ s).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cS) (by positivity)
  unfold total
  rw [expect_add, expect_add, expect_add, expect_add, expect_const (sizes_pos J) hμ, expect_mul]
  have m0 : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have := mul_nonneg m0 ε0.le
  nlinarith

end LostBudget
