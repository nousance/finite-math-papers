module

public import Review.LawSplitProof.Limit

/-! The probabilities of a rank deficiency near the uniform law. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Split

open Finset Filter Topology JSS.Moving Matrix
open scoped Classical

variable {T : Type*} {l : Filter T} {F : Type*} [Field F]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : κ → F} {emb : ι → κ}
variable {n : T → ℕ} {w : T → κ → ℝ} {u : T → ℝ} {δ : T → ι → ℝ} {d : T → ℝ} {k : ℕ}

theorem atom_zero (h0 : ∀ y, A y ≠ 0) (v : κ → ℝ) : atom A v 0 = 0 :=
  sum_eq_zero fun y _ => ite_eq_right (h0 y)

theorem expected_nonzero (h0 : ∀ y, A y ≠ 0) (v : κ → ℝ) (k m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    JSS.Proper.expected A v k m n = ∑ l ∈ Fintype.piFinset (fun _ : Fin k => range (k+1)),
      if ∑ j, (j.val+1) * l j = k then
        (m.descFactorial (∑ j, (j.val+2) * l j) : ℝ) /
          (∏ j, (((j.val+2).factorial : ℝ) ^ l j * (l j).factorial)) *
          ∏ j, JSS.Proper.blockSum A v n (j.val+1) ^ l j
      else 0 := by
  rw [JSS.Proper.expected_explicit,sum_eq_single 0]
  · simp
  · intro z _ hz
    apply sum_eq_zero
    intro l _
    simp [atom_zero h0,hn,hz]
  · simp

theorem base_le_block [Nonempty κ] (hA : Function.Injective A) (h0 : ∀ y, A y ≠ 0) {v : κ → ℝ}
    (hv : ∀ y, 0 ≤ v y) (hk : 1 ≤ k) (n : ℕ) : JSS.Exact.base A v k ^ n ≤ JSS.Proper.blockSum A v n k := by
  have hb : JSS.Exact.base A v k = ∑ y, v y^(k+1) := by
    change max (atom A v 0 ^ k) (∑ y, v y^(k+1)) = _
    rw [atom_zero h0,zero_pow (by omega)]
    exact max_eq_right (sum_nonneg fun y _ => pow_nonneg (hv y) _)
  obtain ⟨x⟩ := ‹Nonempty κ›
  let one : ratios A := ⟨1,mem_ratios.mpr ⟨x,x,h0 x,h0 x,div_self (h0 x)⟩⟩
  have hone : pattern A v (fun _ : Fin k => one) = ∑ y, v y^(k+1) := by
    unfold pattern
    apply sum_congr rfl
    intro i _
    simp only [one,one_mul,JSS.Proper.atom_letter hA,prod_const,card_univ,Fintype.card_fin]
    ring
  rw [hb,← hone]
  exact single_le_sum (f := fun g : Fin k → ratios A => pattern A v g ^ n)
    (fun g _ => pow_nonneg (JSS.Proper.pattern_nonneg hv g) n) (mem_univ _)

namespace Near

theorem eventually_laws (h : Near A emb l n w u δ d) (hc : 2 ≤ Fintype.card ι) :
    ∀ᶠ s in l, w s ∈ JSS.Proper.laws κ (1/4) := by
  have : ∀ᶠ s in l, ∀ y, w s y ≤ 1 - 1/4 := by
    rw [eventually_all]
    intro y
    apply (h.weight_limit y).eventually_le_const
    split
    · have : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hc
      calc 1/(Fintype.card ι : ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) this
        _ < _ := by norm_num
    · norm_num
  exact this.mono fun s hs => ⟨⟨h.nonneg s,h.total s⟩,hs⟩

/-- The limit of the scaled probability of a rank event. -/
theorem scaled_limit [Algebra ℚ F] (h : Near A emb l n w u δ d) (hc : 2 ≤ Fintype.card ι) (hk : 1 ≤ k)
    {m : T → ℕ} (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s) {ρ : T → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (hρ1 : ∀ᶠ s in l, ρ s ≤ 1) {c : (j : ℕ) → (Fin j → ratios A) → ℝ}
    (hlim : ∀ j, 1 ≤ j → j ≤ k → ∀ g : Fin j → ratios A, (∀ i, Sym A emb (g i)) →
      Tendsto (fun s => (m s : ℝ)^(j+1) * ρ s^j * ((1 - u s)^(j+1))^(n s) *
        Real.exp (n s * (Fintype.card ι * ∑ x, pairs (fun i => shift A emb g (δ s) i x)))) l (𝓝 (c j g)))
    (E : ∀ s, Matrix (Fin (m s)) (Fin (n s)) κ → Prop)
    (hE : (∀ s X, E s X ↔ (X.map A).rank + k ≤ m s) ∨ (∀ s X, E s X ↔ (X.map A).rank + k = m s)) :
    Tendsto (fun s => ((Fintype.card ι : ℝ)^(n s) * ρ s)^k * JSS.Sparse.mass (w s) (E s)) l
      (𝓝 (blocks k fun j => (∑ g : Fin (j.val+1) → ratios A, if ∀ i, Sym A emb (g i) then c (j.val+1) g else 0) /
        (j.val+2).factorial)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty κ := this.map emb
  have hn : Tendsto n l atTop := tendsto_atTop_mono' l (hmn.mono fun s hs => hs.le) hm
  have hR (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) := h.block_limit hm (hmn.mono fun s hs => hs.le) hρ hρ1 hj (hlim j hj hjk)
  have hB := blocks_tendsto (k := k) hm (q := fun s => (Fintype.card ι : ℝ)^(n s) * ρ s)
    (W := fun s j => JSS.Proper.blockSum A (w s) (n s) j) (fun j => hR (j.val+1) (by omega) (by omega))
  obtain ⟨γ,hγ,hgood⟩ := JSS.Proper.uniform_good (k := k) A h.inj hk (η := 1/4) (by norm_num)
  have hexp : Tendsto (fun s => Real.exp (-γ * n s)) l (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn).const_mul_atTop_of_neg (by linarith)
  have herr := (hR k hk le_rfl).mul hexp
  rw [mul_zero] at herr
  have hdiff : Tendsto (fun s => ((Fintype.card ι : ℝ)^(n s) * ρ s)^k *
      (JSS.Sparse.mass (w s) (E s) - JSS.Proper.expected A (w s) k (m s) (n s))) l (𝓝 0) := by
    apply squeeze_zero_norm' _ herr
    filter_upwards [hn.eventually hgood,h.eventually_laws hc,hmn,hm.eventually_ge_atTop 1] with s hg hw hs hm1
    have g := hg (w s) hw
    have bound : |JSS.Sparse.mass (w s) (E s) - JSS.Proper.expected A (w s) k (m s) (n s)| ≤
        JSS.Exact.base A (w s) k ^ (n s) * Real.exp (-γ * n s) := by
      refine (JSS.Proper.rect_abs hw.1.1 hw.1.2 _).trans ?_
      rcases hE with h | h
      · rw [show E s = _ from funext fun X => propext (h s X)]
        exact g.rect_tail _ hs
      · rw [show E s = _ from funext fun X => propext (h s X)]
        exact g.rect_exact _ hs
    have hq : 0 ≤ ((Fintype.card ι : ℝ)^(n s) * ρ s)^k := by have := hρ s; positivity
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hq]
    refine (mul_le_mul_of_nonneg_left bound hq).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h1 : (1:ℝ) ≤ (m s : ℝ)^(k+1) := one_le_pow₀ (by exact_mod_cast hm1)
    have h2 := base_le_block h.inj h.nonzero (h.nonneg s) hk (n s)
    calc _ ≤ ((Fintype.card ι : ℝ)^(n s) * ρ s)^k * JSS.Proper.blockSum A (w s) (n s) k :=
          mul_le_mul_of_nonneg_left h2 hq
      _ ≤ (m s : ℝ)^(k+1) * (((Fintype.card ι : ℝ)^(n s) * ρ s)^k * JSS.Proper.blockSum A (w s) (n s) k) :=
          le_mul_of_one_le_left (mul_nonneg hq (JSS.Proper.blockSum_nonneg (h.nonneg s) _ _)) h1
      _ = _ := by ring
  have := hB.add hdiff
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [hn.eventually_ge_atTop 1] with s hs
  rw [← expected_nonzero h.nonzero (w s) k (m s) (by omega)]
  ring

end Near
end JSS.Split
