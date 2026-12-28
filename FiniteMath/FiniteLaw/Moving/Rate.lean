module

public import FiniteMath.FiniteLaw.Moving.Boundary
public import FiniteMath.FiniteLaw.JSSSparseRate

/-! The exponential rate with a common cutoff on the closed simplex. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Filter Finset Shannon JSS.Sparse
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {F : Type*} [Field F] {k : ℕ}

theorem Law.collision_pos (law : Law w) (k : ℕ) : 0 < RateGap.collision w k := by
  obtain ⟨i,h⟩ := law.has_pos
  exact sum_pos' (fun j _ => pow_nonneg (law.1 j) (k+1)) ⟨i,mem_univ i,pow_pos h _⟩

theorem Law.base_pos (law : Law w) (a : ι → F) (k : ℕ) : 0 < Exact.base a w k :=
  (law.collision_pos k).trans_le (le_max_right _ _)

theorem base_point (a : ι → F) (law : Law w) (single : ¬Two w) (k : ℕ) :
    1 ≤ Exact.base a w k := by
  obtain ⟨x,hx⟩ := law.has_pos
  have e : w x = 1 := by
    have : ∑ i, w i = w x := by
      apply sum_eq_single_of_mem x (mem_univ _)
      intro i _ hi
      exact le_antisymm (le_of_not_gt (fun h => single ⟨i,x,hi,h,hx⟩)) (law.1 i)
    exact this.symm.trans law.2
  refine le_trans ?_ (le_max_right _ _)
  have hs := single_le_sum (s := univ) (f := fun i => w i ^ (k+1))
    (fun j _ => pow_nonneg (law.1 j) _) (mem_univ x)
  simpa [e] using hs

theorem entropy_le_rate (a : ι → F) (law : Law w) (k : ℕ) :
    Real.exp (-entropy w)^k ≤ Exact.base a w k := by
  let u := restrict w
  have hp : ∀ i, 0 < u i := restrict_pos w
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := univ) (w := u) (p := fun i => u i ^ k)
    (fun i _ => (hp i).le) (restrict_sum law) (fun i _ => pow_pos (hp i) k)
  simp only [smul_eq_mul] at hj
  rw [RateGap.weighted_power_sum] at hj
  have he : (∑ i, u i * Real.log (u i ^ k)) = (k : ℝ) * (-RateGap.entropy u) := by
    simp only [RateGap.entropy, neg_neg, Real.log_pow, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he,restrict_entropy law,restrict_collision law] at hj
  have hh := Real.exp_le_exp.mpr hj
  rw [Real.exp_natCast_mul,Real.exp_log (law.collision_pos k)] at hh
  exact hh.trans (le_max_right _ _)

theorem below_root (a : ι → F) (law : Law w) (two : Two w)
    [Algebra ℚ F] (ha : Function.Injective a) (hk : 0 < k)
    {α : ℝ} (hα : 0 < α) (gap : Exact.base a w k < α^k) :
    ∀ᶠ p in moving w, Exact.tail a p.1 k p.2 ≤ (α^k)^p.2 := by
  obtain ⟨q,hq,_,A,heq,hz,_,_,hrank⟩ := exists_specialization_multiplicative a 0
  have : Fact q.Prime := hq
  have hb : Function.Injective (fun i => PadicInt.toZMod (A i)) :=
    fun i j h => ha ((heq i j).mp h)
  obtain ⟨b,hb0,hbα⟩ := exists_between gap
  have bpos := (law.base_pos a k).trans hb0
  let β := b ^ (k : ℝ)⁻¹
  have hβ : 0 < β := Real.rpow_pos_of_pos bpos _
  have hroot : β ^ k = b := Real.rpow_inv_natCast_pow bpos.le hk.ne'
  have hβα : β < α := lt_of_pow_lt_pow_left₀ k hα.le (hroot.trans_lt hbα)
  have margin : Real.exp (-entropy w) < β :=
    lt_of_pow_lt_pow_left₀ k hβ.le ((entropy_le_rate a law k).trans_lt (hb0.trans_eq hroot.symm))
  obtain ⟨W,hd⟩ := residual (k := k) law two hb margin
  have hm : ∀ᶠ v in near w, Exact.base a v k < b :=
    ((continuous_base a k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hb0
  filter_upwards [hd, tendsto_fst.eventually (eventually_positive w),tendsto_fst.eventually hm,
    tendsto_snd.eventually (sparse_rate_bound q W hk hβ.le le_rfl hβα)] with p hd hv hm hrate
  rcases p with ⟨v,n⟩
  dsimp only at hd hv hm hrate ⊢
  rw [← hroot] at hm
  obtain ⟨hzv,hcv⟩ := max_lt_iff.mp hm
  have hz' : (∑ i, if PadicInt.toZMod (A i) = 0 then v i else 0) ≤ β := by
    simp only [hz]
    exact le_of_pow_le_pow_left₀ hk.ne' hβ.le hzv.le
  have reduced := sparse_reduction (W := W) (n := n) hv.1 hv.2 hb hk hβ.le hcv.le hz'
    (fun r n => (β^r)^n) (fun _ => pow_nonneg (pow_nonneg hβ.le _) _)
    (by simpa only [DenseBound,mass_eq] using hd)
  refine le_trans ?_ (reduced.trans hrate)
  apply sum_le_sum
  intro X _
  have hn : 0 ≤ ∏ i, ∏ j, v (X i j) :=
    prod_nonneg (fun _ _ => prod_nonneg fun _ _ => (hv.1 _).le)
  split
  · rename_i h
    have h' := (Nat.add_le_add_right (hrank n n X) k).trans h
    rw [ite_eq_left (by simpa only [Matrix.map_map,Function.comp_def] using h')]
  · exact ite_nonneg hn le_rfl

theorem laws_compact (ι : Type) [Fintype ι] : IsCompact {w : ι → ℝ | Law w} := by
  have eq : {w : ι → ℝ | Law w} = Set.Icc (0 : ι → ℝ) 1 ∩ {w | ∑ i, w i = 1} := by
    ext w
    constructor
    · intro h
      change Law w at h
      refine ⟨⟨h.1,fun i => ?_⟩,h.2⟩
      exact (single_le_sum (fun j _ => h.1 j) (mem_univ i)).trans_eq h.2
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ (fun i _ =>
    continuous_apply i)) continuous_const)

variable [Algebra ℚ F]

theorem local_upper (a : ι → F) (ha : Function.Injective a) (law : Law w) (hk : 0 < k)
    {T : ℝ} (hT : Exact.base a w k < T) :
    ∀ᶠ p in moving w, Exact.tail a p.1 k p.2 ≤ T^p.2 := by
  by_cases two : Two w
  · have hpos := (law.base_pos a k).trans hT
    have he := Real.rpow_inv_natCast_pow hpos.le hk.ne'
    exact (below_root a law two ha hk (Real.rpow_pos_of_pos hpos _) (hT.trans_eq he.symm)).mono
      (fun _ h => by rwa [he] at h)
  · filter_upwards [tendsto_fst.eventually (eventually_positive w)] with p hp
    exact (tail_le_one a ⟨fun i => (hp.1 i).le,hp.2⟩ k p.2).trans
      (one_le_pow₀ ((base_point a law two k).trans hT.le))



/-- One cutoff for every point of the closed simplex, including point masses. -/
theorem uniform_upper (a : ι → F) (ha : Function.Injective a) (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ {w : ι → ℝ | Law w},
      Exact.tail a v k n ≤ (Exact.base a v k * Real.exp ε)^n := by
  apply compact_cutoff (laws_compact ι) (fun _ h => h)
  intro w hw
  have law : Law w := hw
  have inc : Exact.base a w k < Exact.base a w k * Real.exp ε :=
    lt_mul_of_one_lt_right (law.base_pos a k) (Real.one_lt_exp_iff.mpr hε)
  obtain ⟨T,hT,hT'⟩ := exists_between inc
  refine law_box (P := fun v n => Exact.tail a v k n ≤ (Exact.base a v k * Real.exp ε)^n)
    (fun n => isClosed_le (continuous_tail a k n) (((continuous_base a k).mul continuous_const).pow n)) ?_
  have win : ∀ᶠ v in near w, T < Exact.base a v k * Real.exp ε :=
    (((continuous_base a k).mul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually_const_lt hT'
  filter_upwards [local_upper a ha law hk hT,tendsto_fst.eventually win] with p hp hv
  exact hp.trans (pow_le_pow_left₀ ((law.base_pos a k).trans hT).le hv.le p.2)

/-- The logarithm is uniform across changing supports. The event is the tail. -/
theorem uniform_log (a : ι → F) (ha : Function.Injective a) (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ {w : ι → ℝ | Law w},
      |(n:ℝ)⁻¹ * Real.log (Exact.tail a v k n) - Real.log (Exact.base a v k)| < ε := by
  filter_upwards [uniform_upper a ha hk (half_pos hε), eventually_gt_atTop k] with n h hn
  intro v hv
  have law : Law v := hv
  have pos := law.base_pos a k
  have lo : (Exact.base a v k)^n ≤ Exact.tail a v k n :=
    product_lower_of_weights a v law.1 law.2 k n hn
  have lb := Real.log_le_log (pow_pos pos n) lo
  have ub := Real.log_le_log ((pow_pos pos n).trans_le lo) (h v hv)
  rw [Real.log_pow] at lb
  rw [Real.log_pow,Real.log_mul pos.ne' (Real.exp_pos _).ne',Real.log_exp] at ub
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans hn)
  rw [abs_lt, inv_mul_eq_div]
  exact ⟨by rw [lt_sub_iff_add_lt,lt_div_iff₀ hn']; nlinarith,
         by rw [sub_lt_iff_lt_add,div_lt_iff₀ hn']; nlinarith⟩

end JSS.Moving
