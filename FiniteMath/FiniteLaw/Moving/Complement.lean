module

public import FiniteMath.FiniteLaw.Moving.Ratios

/-! A neighbourhood bound for arrays with none of the labelled events.
The fixed residue alphabet simultaneously reflects all cross products, so
the exceptional family is determined by the limiting law alone. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Filter Finset Matrix Shannon JSS.Sparse JSS.Shannon.Residual
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {q k : ℕ} [Fact q.Prime]
    {b : ι → ZMod q} {F : Type*} [Field F]

theorem Unequal.exists_root (neq : Unequal w) (law : Law w) (a : ι → F) (hk : 0 < k) :
    ∃ β : ℝ, 0 < β ∧ β^k = Exact.base a w k ∧ Real.exp (-entropy w) < β := by
  let := neq.two.nontrivial
  have hn : ∃ i j, restrict w i ≠ restrict w j := by
    obtain ⟨i,j,hi,hj,ne⟩ := neq
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,ne⟩
  have hz : 0 ≤ ∑ i, if a i = 0 then w i else 0 := sum_nonneg (fun _ _ => ite_nonneg (law.1 _) le_rfl)
  obtain ⟨β,hβ,e,_,_,g⟩ :=
    RateGap.exists_root_entropy_gap hz (restrict_pos w) (restrict_sum law) hn hk
  rw [RateGap.base,restrict_collision law] at e
  rw [restrict_entropy law] at g
  exact ⟨β,hβ,e,g⟩

theorem space_bound {v : ι → ℝ} (hp : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (hb : Function.Injective b) (hk : 0 < k)
    {β : ℝ} (hβ : 0 ≤ β) (he : Exact.base b v k ≤ β^k) : SpaceBound v b β k := by
  rw [residue_base] at he
  obtain ⟨hz,hm⟩ := max_le_iff.mp he
  intro I _ _ S d hdim hdk
  exact sparse_subspace_le hp hs hb hk hβ hm
    (le_of_pow_le_pow_left₀ hk.ne' hβ hz) S hdim hdk

theorem complement (law : Law w) (neq : Unequal w) (hk : 0 < k)
    (a : ι → F) [Algebra ℚ F] (ha : Function.Injective a) :
    ∃ T : ℝ, 0 < T ∧ T < Exact.base a w k ∧ ∀ᶠ p in moving w,
      mass p.1 (fun X : Square p.2 ι =>
        (X.map a).rank + k ≤ p.2 ∧ ¬occurs a k X) ≤ T^p.2 := by
  obtain ⟨q,hq,_,A,heq,hz,_,hprod,hrank⟩ := exists_specialization_multiplicative a 0
  have : Fact q.Prime := hq
  let b := fun i => PadicInt.toZMod (A i)
  have hb : Function.Injective b := fun i j h => ha ((heq i j).mp h)
  have ref : SameProducts a b := ⟨hz,hprod⟩
  obtain ⟨β,hβ,root,gap⟩ := neq.exists_root law a hk
  obtain ⟨α,haH,haβ⟩ := exists_between gap
  have hα := (Real.exp_pos _).trans haH
  have slack : β^(k-1)*α < Exact.base a w k := by
    rw [← root]
    have h := mul_lt_mul_of_pos_left haβ (pow_pos hβ (k-1))
    rwa [← pow_succ,Nat.sub_add_cancel hk] at h
  have win : ∀ᶠ c in 𝓝[>] β, β < c ∧ c^(k-1)*α < Exact.base a w k := by
    have h : Continuous (fun c : ℝ => c^(k-1)*α) := by fun_prop
    filter_upwards [eventually_mem_nhdsWithin,
      (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const slack]
      with c hc h'
    exact ⟨hc,h'⟩
  obtain ⟨c,hc,cs⟩ := win.exists
  have cp := hβ.trans hc
  have around : ∀ᶠ v in near w, Exact.base b v k < c^k := by
    apply ((continuous_base b k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
    rw [ref.eq_base,← root]
    exact pow_lt_pow_left₀ hc hβ.le hk.ne'
  obtain ⟨W,hdense⟩ := residual (k := k) law neq.two hb haH
  obtain ⟨τ,hτ,hτM,hgap⟩ := terminal law neq hb hk (pivotBound W k)
  rw [ref.eq_base] at hτM
  let s := max τ (c^(k-1)*α)
  have hs : 0 ≤ s := hτ.trans (le_max_left _ _)
  obtain ⟨T,hsT,hTM⟩ := exists_between (max_lt hτM cs)
  have habs := polynomial_absorption hs hsT
    (C := (sparseFactor q W k : ℝ) * ((k : ℝ)+1)) (by positivity) (4*pivotBound W k)
  refine ⟨T, hs.trans_lt hsT, hTM, ?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w), tendsto_fst.eventually around,
    tendsto_fst.eventually hgap, hdense, tendsto_snd.eventually habs] with p hv hm hg hd hab
  rcases p with ⟨v,n⟩
  dsimp only at hv hm hg hd hab ⊢
  refine (mass_mono hv.1 (F := fun X : Square n ι =>
    ((X.map A).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + k ≤ n ∧ ¬occurs a k X) ?_).trans ?_
  · intro X hX
    have hr := (Nat.add_le_add_right (hrank n n X) k).trans hX.1
    exact ⟨by simpa only [Matrix.map_map,Function.comp_def] using hr,hX.2⟩
  have main := reduction_off hv.1 hv.2 cp.le hτ (space_bound hv.1 hv.2 hb hk cp.le hm.le)
    hg (ref.force w k n) (fun X => flip_label X a k)
    (fun r => pow_nonneg (pow_nonneg hα.le r) n) hd
  refine main.trans ((mul_le_mul_of_nonneg_left (Shannon.Residual.cost_le hτ hα.le
    (haβ.trans hc).le k n) (by positivity)).trans ?_)
  convert hab using 1
  ring

end JSS.Moving
