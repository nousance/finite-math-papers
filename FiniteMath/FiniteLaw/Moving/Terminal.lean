module

public import FiniteMath.FiniteLaw.Moving.Rate

/-! At the limiting law keep the zero and proportional spaces. The remaining
systems on at most C coordinates have a common margin. One product measure
dominating both laws controls *all* such systems, with no enumeration of the
systems and no division by a vanishing weight. -/

@[expose] public section
noncomputable section
namespace JSS.Moving

open Filter Finset JSS.Sparse JSS.Extremizer JSS.Shannon.Residual
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w v : ι → ℝ} {I : Type} [Fintype I] [DecidableEq I]

private theorem all_words (u : ι → ℝ) :
    (∑ x : I → ι, ∏ i, u (x i)) = (∑ i, u i) ^ Fintype.card I := by
  rw [← Fintype.prod_sum (κ := fun _ : I => ι) (fun _ j => u j)]
  simp

/-- The upper comparison needs only a bound on the number of coordinates. -/
theorem local_change (law : Law w) (hv : ∀ i, 0 ≤ v i)
    {C : ℕ} (size : Fintype.card I ≤ C) (E : (I → ι) → Prop) [DecidablePred E] :
    (∑ x : I → ι, if E x then ∏ i, v (x i) else 0) ≤
      (∑ x : I → ι, if E x then ∏ i, w (x i) else 0) +
      (∑ i, max (w i) (v i)) ^ C - 1 := by
  let u (i : ι) := max (w i) (v i)
  have hun : 1 ≤ ∑ i, u i := law.2.symm.trans_le (sum_le_sum (fun _ _ => le_max_left _ _))
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (add_le_add_right (pow_le_pow_right₀ hun size) _)
  rw [← all_words (I := I) u, ← show (∑ i, w i) ^ Fintype.card I = 1 by rw [law.2,one_pow],
    ← all_words (I := I) w, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases e : E x
  · rw [ite_eq_left e,ite_eq_left e,add_comm]
    exact add_le_add_right (prod_le_prod₀ (fun _ _ => hv _) (fun _ _ => le_max_right _ _)) _
  · rw [ite_eq_right e,ite_eq_right e,zero_add,zero_add]
    exact prod_le_prod₀ (fun _ _ => law.1 _) (fun _ _ => le_max_left _ _)

variable {q k : ℕ} [Fact q.Prime] {b : ι → ZMod q}

theorem residue_base (b : ι → ZMod q) (w : ι → ℝ) (k : ℕ) :
    Exact.base b w k = max ((∑ i, if b i = 0 then w i else 0)^k) (∑ i, w i^(k+1)) := by
  unfold Exact.base
  congr 2
  apply sum_congr rfl
  intro i _
  by_cases h : b i = 0 <;> simp [h]

theorem terminal (law : Law w) (uneq : Unequal w) (hb : Function.Injective b)
    (hk : 0 < k) (C : ℕ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ < Exact.base b w k ∧
      ∀ᶠ v in near w, SpaceGap v b k C τ (geometricExceptional (symbolMass w b) k) := by
  have nu : ∃ x y, 0 < symbolMass w b x ∧ 0 < symbolMass w b y ∧
      symbolMass w b x ≠ symbolMass w b y := by
    obtain ⟨x,y,hx,hy,hn⟩ := uneq
    exact ⟨b x,b y,by simpa only [symbolMass_letter hb] using And.intro hx (And.intro hy hn)⟩
  obtain ⟨η,hη,hgap⟩ := subspace_uniform_gap (symbolMass w b)
    (symbolMass_nonneg law.1) (symbolMass_sum law.2) nu k hk
  let M := Exact.base b w k
  refine ⟨max 0 (M-η/2),le_max_left _ _,max_lt (law.base_pos b k) (sub_lt_self _ (by positivity)),?_⟩
  have margin : ∀ᶠ v in near w, (∑ i, max (w i) (v i)) ^ C < 1 + η/2 := by
    have hc : Continuous (fun u : ι → ℝ => (∑ i, max (w i) (u i)) ^ C) := by fun_prop
    apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
    simp only [max_self,law.2,one_pow]
    linarith
  filter_upwards [margin,eventually_positive w] with v hclose hv
  intro J _ _ size S hdim hbad
  have hcod : k ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S) := by
    have h := S.finrank_quotient_add_finrank
    rw [Module.finrank_pi] at h
    omega
  have h := hgap J S hcod (fun h => hbad (Or.inl h)) (fun h => hbad (Or.inr h))
  rw [← symbolMass_subspace_mass w b S,symbolMass_collision hb k,symbolMass_zero] at h
  rw [← residue_base b w k] at h
  change (∑ x : J → ι, if b ∘ x ∈ S then ∏ j, w (x j) else 0) ≤ M - η at h
  exact (local_change law (fun i => (hv.1 i).le) size (fun x => b ∘ x ∈ S)).trans
    (le_trans (by linarith only [h,hclose]) (le_max_right _ _))

end JSS.Moving
