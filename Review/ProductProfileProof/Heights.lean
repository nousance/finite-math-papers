module

public import Review.ProductQuotaProof.TwoRuns
public import Review.ProductQuotaProof.Words
public import Review.ProductSupportProof.Area

@[expose] public section

/-! # The heights over the first coordinate

`bound d a` is the largest second entry of a pair in `front d` whose first entry is at least `a`.
It is compared with the pairs of two runs. -/

noncomputable section
namespace SignProjection.Profile

open Set SignProjection.Front SignProjection.Support SignProjection.Quota
open scoped Classical

variable {d a : ℕ}

theorem reach_mul {m a b : ℕ} (h : Reach m a b) : a * b ≤ (m+1) * 2^m := by
  induction h with
  | zero => norm_num
  | @double m a b h ih =>
    have := (reach_le h).1
    rw [pow_succ]; nlinarith
  | @succ m a b h ih =>
    have := (reach_le h).2
    rw [pow_succ]; nlinarith

theorem two_below {k : ℕ} (hk : k ≤ d) : Below d ((k+1) * 2^(d-k), 2^k + (d-k)) := by
  have r := run_reach (List.replicate k false ++ List.replicate (d-k) true)
  rw [run_two] at r
  have := r.le_front
  simpa [twoRun, Nat.add_sub_cancel' hk] using this

/-- The first kind of lower bound. -/
theorem low_first {k : ℕ} (hk : k ≤ d) (h : a ≤ (k+1) * 2^(d-k)) : 2^k ≤ bound d a := by
  have b := (two_below hk).mono (p := (a, 2^k)) (Prod.mk_le_mk.2 ⟨h, by omega⟩)
  exact ((below_iff_bound (Nat.one_le_two_pow)).1 b).2

theorem low_second {k : ℕ} (hk : k ≤ d) (h : a ≤ 2^k) : (k+1) * 2^(d-k) ≤ bound d a := by
  have b := (below_swap (two_below hk)).mono (p := (a, (k+1) * 2^(d-k)))
    (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
  exact ((below_iff_bound (Nat.mul_pos (Nat.succ_pos _) (by positivity))).1 b).2

theorem bound_mul (h : a ≤ 2^d) : a * bound d a ≤ (d+1) * 2^d := by
  obtain ⟨u, hu, le⟩ := (bound_greatest h).1
  exact (Nat.mul_le_mul_right _ le).trans (reach_mul (front_reach hu))

theorem bound_ge (h : a ≤ 2^d) : d + 1 ≤ bound d a := by
  simpa using low_second le_rfl h

theorem bound_le (h : a ≤ 2^d) : bound d a ≤ 2^d := by
  obtain ⟨u, hu, -⟩ := (bound_greatest h).1
  exact (reach_le (front_reach hu)).2

/-- The product of a maximal pair. -/
theorem front_mul {u b : ℕ} (h : (u, b) ∈ front d) : d * 2^d ≤ 4 * (u * b) := by
  have key {u b : ℕ} (h : (u, b) ∈ front d) {k : ℕ} (hk : k ≤ d) (le : u ≤ 2^k) :
      (k+1) * 2^(d-k) ≤ b := by
    by_contra lt
    have low := (below_swap (two_below hk)).mono (p := (u, (k+1) * 2^(d-k)))
      (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
    have := antichain h (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩) low
    have := (Prod.mk.inj this).2
    omega
  have big {u b : ℕ} (h : (u, b) ∈ front d) {k : ℕ} (hk : k ≤ d) (hd : d ≤ 2 * k)
      (l1 : u ≤ 2^k) (l2 : 2^k ≤ 2 * u) : d * 2^d ≤ 4 * (u * b) := by
    have l3 := key h hk l1
    have e : 2^d = 2^k * 2^(d-k) := by rw [← pow_add]; congr 1; omega
    calc d * 2^d ≤ (2 * k + 2) * 2^d := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (2^k * ((k+1) * 2^(d-k))) := by rw [e]; ring
      _ ≤ 2 * ((2 * u) * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul l2 l3)
      _ = _ := by ring
  have near {u : ℕ} (pos : 1 ≤ u) (le : u ≤ 2^d) :
      Nat.clog 2 u ≤ d ∧ u ≤ 2^(Nat.clog 2 u) ∧ 2^(Nat.clog 2 u) ≤ 2 * u := by
    refine ⟨Nat.clog_le_of_le_pow le, Nat.le_pow_clog (by norm_num) _, ?_⟩
    rcases Nat.lt_or_ge 1 u with two | one
    · have := Nat.pow_pred_clog_lt_self 2 two
      have p : 0 < Nat.clog 2 u := Nat.clog_pos (by norm_num) two
      have e : 2^(Nat.clog 2 u) = 2 * 2^(Nat.clog 2 u).pred := by
        rw [← pow_succ']; congr 1; simp only [Nat.pred_eq_sub_one]; omega
      omega
    · obtain rfl : u = 1 := by omega
      simp
  have r := front_reach h
  have l := reach_le r
  have pu : 1 ≤ u := by have := r.swap.lower; omega
  have pb : 1 ≤ b := by have := r.lower; omega
  obtain ⟨u1, u2, u3⟩ := near pu l.1
  obtain ⟨b1, b2, b3⟩ := near pb l.2
  by_cases hu : d ≤ 2 * Nat.clog 2 u
  · exact big h u1 hu u2 u3
  by_cases hb : d ≤ 2 * Nat.clog 2 b
  · have := big (front_swap h) b1 hb b2 b3
    rwa [mul_comm b u] at this
  exfalso
  set k := max (Nat.clog 2 u) (Nat.clog 2 b) with hk
  have k1 : k ≤ d := by omega
  have := key h k1 (u2.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))
  have b4 := b2.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right (Nat.clog 2 u) _))
  rw [← hk] at b4
  have p : 2^k < 2^(d-k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have : 2^(d-k) ≤ (k+1) * 2^(d-k) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-- The comparison with two runs. -/
theorem bound_two (large : Large d) (h : a ≤ 2^d) : ∃ q ≤ d,
    ((a : ℝ) ≤ (1 + slack d) * ((q+1) * 2^(d-q)) ∧
      (bound d a : ℝ) ≤ (1 + slack d) * (2^q + d)) ∨
    ((a : ℝ) ≤ (1 + slack d) * (2^q + d) ∧
      (bound d a : ℝ) ≤ (1 + slack d) * ((q+1) * 2^(d-q))) := by
  obtain ⟨u, hu, le⟩ := (bound_greatest h).1
  obtain ⟨w, len, e⟩ := reach_word (front_reach hu)
  have prod := front_mul hu
  obtain ⟨q, -, hq, two⟩ := two_runs large w len (by rw [e]; exact prod)
  rw [e] at two
  have s : 0 ≤ 1 + slack d := by have := slack_nonneg d; linarith
  have e1 : (((twoRun d q).1 : ℕ) : ℝ) = (q+1) * 2^(d-q) := by simp [twoRun]
  have e2 : (((twoRun d q).2 : ℕ) : ℝ) ≤ 2^q + d := by
    have : (twoRun d q).2 ≤ 2^q + d := by simp only [twoRun]; omega
    exact_mod_cast this
  have l : (a : ℝ) ≤ u := by exact_mod_cast le
  rw [e1] at two
  refine ⟨q, hq, two.imp (fun ⟨h1, h2⟩ => ⟨l.trans h1, h2.trans ?_⟩)
    fun ⟨h1, h2⟩ => ⟨l.trans (h2.trans ?_), h1⟩⟩ <;>
  exact mul_le_mul_of_nonneg_left e2 s

/-! ## The number of positions -/

/-- The number of positions is a sum of heights. -/
theorem positions_heights (d : ℕ) : {p : ℕ × ℕ | 0 < Spanning.basics d p.1 p.2}.ncard =
    ∑ a ∈ Finset.Ioc d (2^d), (bound d a - d) := by
  have eq : (fun p : ℕ × ℕ => (p.1+1, p.2+1)) '' {p : ℕ × ℕ | 0 < Spanning.basics d p.1 p.2} =
      ((Finset.Ioc d (2^d)).sigma fun a => Finset.Ioc d (bound d a)).image fun s => (s.1, s.2) := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_setOf_eq, Finset.coe_image, Finset.coe_sigma, Set.mem_sigma_iff,
      Finset.mem_coe, Finset.mem_Ioc, Prod.mk.injEq, Prod.exists, Sigma.exists]
    constructor
    · rintro ⟨i, j, h, rfl, rfl⟩
      obtain ⟨h1, h2, h3⟩ := basics_pos.1 h
      obtain ⟨h4, h5⟩ := (below_iff_bound (by omega)).1 h3
      exact ⟨_, _, ⟨⟨by omega, h4⟩, by omega, h5⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩
      refine ⟨x-1, y-1, basics_pos.2 ⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      exact (below_iff_bound (by omega)).2 ⟨h2, h4⟩
  have inj : Function.Injective fun p : ℕ × ℕ => (p.1+1, p.2+1) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simpa using h
  rw [← ncard_image_of_injective _ inj, eq, ncard_coe_finset, Finset.card_image_of_injOn,
    Finset.card_sigma]
  · exact Finset.sum_congr rfl fun a _ => Nat.card_Ioc _ _
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- The difference to the full sum. -/
theorem positions_near (d1 : 1 ≤ d) :
    |(({p : ℕ × ℕ | 0 < Spanning.basics d p.1 p.2}.ncard : ℕ) : ℝ) -
      ∑ a ∈ Finset.Ioc 1 (2^d), (bound d a : ℝ)| ≤ 2 * d * 2^d := by
  have pos : 1 ≤ 2^d := Nat.one_le_two_pow
  have hd : d ≤ 2^d := Nat.lt_two_pow_self.le
  rw [positions_heights, Nat.cast_sum]
  have split : ∑ a ∈ Finset.Ioc 1 (2^d), (bound d a : ℝ) =
      ∑ a ∈ Finset.Ioc 1 d, (bound d a : ℝ) + ∑ a ∈ Finset.Ioc d (2^d), (bound d a : ℝ) := by
    rw [← Finset.sum_union]
    · rw [Finset.Ioc_union_Ioc_eq_Ioc d1 hd]
    · exact Finset.disjoint_left.2 fun x h1 h2 => by
        have := (Finset.mem_Ioc.1 h1).2; have := (Finset.mem_Ioc.1 h2).1; omega
  have e : ∑ a ∈ Finset.Ioc d (2^d), ((bound d a - d : ℕ) : ℝ) =
      ∑ a ∈ Finset.Ioc d (2^d), (bound d a : ℝ) - ((2^d - d : ℕ) : ℝ) * d := by
    rw [← Nat.card_Ioc, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := bound_ge (Finset.mem_Ioc.1 ha).2
    rw [Nat.cast_sub (by omega)]
  have s0 : 0 ≤ ∑ a ∈ Finset.Ioc 1 d, (bound d a : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have s1 : ∑ a ∈ Finset.Ioc 1 d, (bound d a : ℝ) ≤ d * 2^d := by
    refine (Finset.sum_le_card_nsmul _ _ ((2 : ℝ)^d) fun a ha => ?_).trans ?_
    · exact_mod_cast bound_le ((Finset.mem_Ioc.1 ha).2.trans hd)
    · rw [Nat.card_Ioc, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.sub_le _ _
  have s2 : ((2^d - d : ℕ) : ℝ) * d ≤ d * 2^d := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact_mod_cast Nat.sub_le _ _
  have s3 : 0 ≤ ((2^d - d : ℕ) : ℝ) * d := by positivity
  rw [split, e, abs_le]
  constructor <;> linarith

end SignProjection.Profile
