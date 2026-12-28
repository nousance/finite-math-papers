module

public import FiniteMath.FiniteLaw.JSSDense
public import FiniteMath.FiniteLaw.JSSSpecialize

@[expose] public section

/-!
# A finite-law corank bound in characteristic zero

The two exponential bases come from forcing k zero rows, or making k+1
specified rows equal. All probabilities below are finite sums of products of
the letter weights. Both the positive integer k and the law are fixed before
the eventual quantifier over the size n.

The final real theorem proves Conjecture 1.3 of Jain, Sah and Sawhney, Rank
deficiency of random matrices (Conjecture 1.2 in arXiv v1). It concerns the
numbered inequality only. No multiplicative asymptotic is asserted here.
-/

namespace JSS
open Filter Finset
open scoped Classical Topology
noncomputable section

private theorem choose_exponents {q k : ℕ} [Fact q.Prime] {M T : ℝ}
    (hk : 0 < k) (hm : 0 < M) (hmt : M < T) (ht : T < 1)
    (hq : 1/M < (q:ℝ)) :
    ∃ h δ : ℝ, 0 < h ∧ h ≤ 1 ∧ 0 < δ ∧ δ < 1/8 ∧
      ((q:ℝ)^(-h))^k = M ∧ ((q:ℝ)^(-(1-4*δ)*h))^k < T := by
  have hp : 1 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hp0 := zero_lt_one.trans hp
  have hi : (q:ℝ)⁻¹ ≤ M := by
    rw [← one_div]
    exact (div_le_iff₀ hp0).mpr (by simpa [mul_comm] using ((div_lt_iff₀ hm).mp hq).le)
  let f (x : ℝ) := ((q:ℝ)^(-x))^k
  have hf : Continuous f :=
    ((Real.continuous_const_rpow hp0.ne').comp continuous_id.neg).pow k
  have h₁ : f 1 ≤ M := by
    unfold f
    rw [Real.rpow_neg_one]
    exact (pow_le_pow_of_le_one (inv_nonneg.mpr hp0.le)
      (hi.trans (hmt.trans ht).le) (show 1 ≤ k from hk)).trans (by simpa)
  have h₀ : M < f 0 := by simpa [f] using hmt.trans ht
  obtain ⟨h,⟨hh₀,hh₁⟩,heq⟩ :=
    intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hf.continuousOn
      (show M ∈ Set.Icc (f 1) (f 0) from ⟨h₁,h₀.le⟩)
  have hh : 0 < h := hh₀.lt_of_ne (by intro e; rw [e, heq] at h₀; exact lt_irrefl _ h₀)
  let g (d : ℝ) := f ((1-4*d)*h)
  have hg : Continuous g :=
    hf.comp ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const)
  have hl : g 0 < T := by simpa [g, heq] using hmt
  have hr : ∀ᶠ d in 𝓝[>] (0:ℝ), g d < T :=
    (hg.continuousAt.eventually (gt_mem_nhds hl)).filter_mono nhdsWithin_le_nhds
  have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), d < 1/8 :=
    (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num) : ∀ᶠ d in 𝓝 (0:ℝ), d < 1/8).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hδ',hδT⟩ := (eventually_mem_nhdsWithin.and (hd.and hr)).exists
  refine ⟨h,δ,hh,hh₁,hδ,hδ',heq,?_⟩
  simpa only [g,f,neg_mul] using hδT

variable {ι : Type} [Fintype ι]

/-- Arbitrary finite support in a field of characteristic zero.
The bound works for every real exponential base strictly exceeding
both of the two elementary probabilities. -/
theorem product_upper {F : Type*} [Field F] [Algebra ℚ F]
    (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (k : ℕ) (hk : 0 < k) (T : ℝ)
    (hzero : (∑ i, if a i = 0 then w i else 0)^k < T)
    (hcol : (∑ i, w i^(k+1)) < T) :
    ∀ᶠ n : ℕ in atTop,
      (∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0) ≤ T^n := by
  by_cases ht : 1 ≤ T
  · filter_upwards with n
    calc
      _ ≤ ∑ X : Matrix (Fin n) (Fin n) ι, Sparse.weight w X := by
        apply sum_le_sum
        intro X _
        split
        · exact le_rfl
        · exact (Sparse.weight_pos hpos X).le
      _ = 1 := Sparse.weight_sum hsum
      _ ≤ _ := one_le_pow₀ ht
  have ht' := lt_of_not_ge ht
  have : Nonempty ι := by
    by_contra! h
    simp at hsum
  have : Nontrivial ι := by
    by_contra! h
    let i : ι := Classical.arbitrary ι
    have hwi : w i = 1 := by
      rw [← hsum, sum_eq_single i]
      · exact fun j _ hji => (hji (Subsingleton.elim _ _)).elim
      · simp
    have hc := hcol.trans ht'
    rw [sum_eq_single i] at hc
    · simp [hwi] at hc
    · exact fun j _ hji => (hji (Subsingleton.elim _ _)).elim
    · simp
  let p := ∑ i, if a i = 0 then w i else 0
  let c := ∑ i, w i^(k+1)
  let M := max (p^k) c
  have hp : 0 ≤ p := sum_nonneg (fun i _ => by split; exact (hpos _).le; exact le_rfl)
  have hc : 0 < c := sum_pos (fun i _ => pow_pos (hpos i) _) univ_nonempty
  have hm : 0 < M := hc.trans_le (le_max_right _ _)
  have hmt : M < T := max_lt hzero hcol
  obtain ⟨N,hN⟩ := exists_nat_gt (1/M)
  obtain ⟨q,hq,hNq,A,hA,hz,_,hr⟩ := exists_specialization_with_zero a N

  have hres : Function.Injective (fun i => PadicInt.toZMod (A i)) :=
    fun i j h => ha ((hA i j).mp h)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  obtain ⟨h,δ,hh,hh',hδ,hδ',hbase,hT⟩ :=
    choose_exponents (q:=q) (k:=k) hk hm hmt ht' (hN.trans (by exact_mod_cast hNq))
  have hpow : p ≤ (q:ℝ)^(-h) := by
    apply (pow_le_pow_iff_left₀ hp (Real.rpow_nonneg hq0.le _) hk.ne').mp
    rw [hbase]
    exact le_max_left _ _
  have hzero' : (∑ i, if PadicInt.toZMod (A i) = 0 then w i else 0) ≤ (q:ℝ)^(-h) := by
    simpa only [hz] using hpow
  have hcol' : c ≤ ((q:ℝ)^(-h))^k := hbase.symm ▸ le_max_right _ _
  filter_upwards [padic_product_rate hpos hsum hres hk hcol' hzero' hδ hδ' hh hh'] with n hn
  refine le_trans ?_ (hn.trans (pow_le_pow_left₀ (by positivity) hT.le _))
  apply sum_le_sum
  intro X _
  split
  · rename_i hX
    have hX' : ((X.map A).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n :=
      (Nat.add_le_add_right (hr n n X) k).trans hX
    rw [ite_eq_left hX']
  · split
    · exact (Sparse.weight_pos hpos X).le
    · exact le_rfl

/-- Jain–Sah–Sawhney, Rank deficiency of random matrices, Conjecture 1.3 (1.2 in arXiv v1).
The rank is the real matrix rank. Each index is an independent choice
with mass w, and distinct indices encode distinct real letters. -/
theorem jain_sah_sawhney
    (a : ι → ℝ) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ X : Matrix (Fin n) (Fin n) ι,
        if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0) ≤
        ((∑ i, if a i = 0 then w i else 0) + ε)^(k*n) +
        ((∑ i, w i^(k+1)) + ε)^n := by
  let p := ∑ i, if a i = 0 then w i else 0
  let c := ∑ i, w i^(k+1)
  have hp : 0 ≤ p := sum_nonneg (fun i _ => by split; exact (hpos _).le; exact le_rfl)
  have hc : 0 ≤ c := sum_nonneg fun i _ => (pow_pos (hpos i) _).le
  let T := max ((p+ε)^k) (c+ε)
  have h₁ : p^k < T :=
    lt_of_lt_of_le (pow_lt_pow_left₀ (lt_add_of_pos_right p hε) hp hk.ne') (le_max_left _ _)
  have h₂ : c < T := (lt_add_of_pos_right _ hε).trans_le (le_max_right _ _)
  filter_upwards [product_upper a ha w hpos hsum k hk T h₁ h₂] with n hn
  refine hn.trans ?_
  change T^n ≤ (p+ε)^(k*n) + (c+ε)^n
  rw [pow_mul]
  rcases le_total ((p+ε)^k) (c+ε) with h|h
  · rw [show T = c+ε from max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [show T = (p+ε)^k from max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

end
end JSS
