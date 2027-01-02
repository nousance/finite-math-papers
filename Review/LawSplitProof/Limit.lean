module

public import Review.LawSplitProof.Weights

/-! The scaled block weights converge. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Split

open Finset Filter Topology JSS.Moving
open scoped Classical

variable {T : Type*} {l : Filter T} {F : Type*} [Field F]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : κ → F} {emb : ι → κ}
variable {n : T → ℕ} {w : T → κ → ℝ} {u : T → ℝ} {δ : T → ι → ℝ} {d : T → ℝ}

theorem ratio_ne (g : ratios A) : (g : F) ≠ 0 := by
  obtain ⟨x,y,hx,hy,h⟩ := mem_ratios.mp g.property
  rw [← h]
  exact div_ne_zero hx hy

theorem ratio_cons_ne {j : ℕ} (g : Fin j → ratios A) (i : Fin (j+1)) :
    (Fin.cons 1 (fun i => (g i : F)) : Fin (j+1) → F) i ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simpa using ratio_ne (g i)

theorem sym_cons {j : ℕ} {g : Fin j → ratios A} (hg : ∀ i, Sym A emb (g i)) (i : Fin (j+1)) :
    Sym A emb ((Fin.cons 1 (fun i => (g i : F)) : Fin (j+1) → F) i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact fun x => ⟨x,by simp⟩
  · simpa using hg i

namespace Near

variable [Nonempty ι]

theorem shift_eq (h : Near A emb l n w u δ d) {j : ℕ} {g : Fin j → ratios A} (hg : ∀ i, Sym A emb (g i))
    (i : Fin (j+1)) : ∃ σ : Equiv.Perm ι, ∀ x,
      (Fin.cons 1 (fun i => (g i : F)) : Fin (j+1) → F) i * A (emb x) = A (emb (σ x)) ∧
        ∀ η : ι → ℝ, shift A emb g η i x = η (σ x) := by
  obtain ⟨σ,hσ⟩ := exists_perm h.inj h.nonzero h.emb_inj (ratio_cons_ne g i) (sym_cons hg i)
  refine ⟨σ,fun x => ⟨hσ x,fun η => ?_⟩⟩
  unfold shift
  rw [hσ]
  exact JSS.Proper.atom_letter (a := fun x => A (emb x)) (h.inj.comp h.emb_inj) (σ x)

/-- The mass of a pattern of symmetries as a contribution of the new letters and one of the old letters. -/
theorem pattern_split (h : Near A emb l n w u δ d) {j : ℕ} {g : Fin j → ratios A}
    (hg : ∀ i, Sym A emb (g i)) :
    ∃ e : T → ℝ, (∀ s, 0 ≤ e s ∧ e s ≤ u s^(j+1)) ∧ ∀ᶠ s in l, pattern A (w s) g =
      e s + (1 - u s)^(j+1) * ∑ x, ∏ i, (1/(Fintype.card ι : ℝ) + shift A emb g (δ s) i x) := by
  refine ⟨fun s => ∑ y with y ∉ Set.range emb, w s y * ∏ i, atom A (w s) ((g i : F) * A y),fun s => ⟨?_,?_⟩,?_⟩
  · exact sum_nonneg fun y _ => mul_nonneg (h.nonneg s y)
      (prod_nonneg fun i _ => JSS.Proper.atom_nonneg (h.nonneg s) _)
  · have hb (y : κ) (hy : y ∉ Set.range emb) (i : Fin j) : atom A (w s) ((g i : F) * A y) ≤ u s := by
      by_cases hz : ∃ z, A z = g i * A y
      · obtain ⟨z,hz⟩ := hz
        rw [← hz,JSS.Proper.atom_letter h.inj]
        apply h.new_le
        rintro ⟨x,rfl⟩
        obtain ⟨σ,hσ⟩ := exists_perm h.inj h.nonzero h.emb_inj (ratio_ne (g i)) (hg i)
        have := hσ (σ.symm x)
        rw [Equiv.apply_symm_apply,hz] at this
        exact hy ⟨_,h.inj (mul_left_cancel₀ (ratio_ne (g i)) this)⟩
      · have : atom A (w s) (g i * A y) = 0 := sum_eq_zero fun y _ => ite_eq_right fun h => hz ⟨y,h⟩
        rw [this]
        exact h.u_nonneg s
    calc _ ≤ ∑ y with y ∉ Set.range emb, w s y * u s^j := by
          apply sum_le_sum
          intro y hy
          rw [mem_filter] at hy
          apply mul_le_mul_of_nonneg_left _ (h.nonneg s y)
          refine (prod_le_prod₀ (fun i _ => JSS.Proper.atom_nonneg (h.nonneg s) _)
            fun i _ => hb y hy.2 i).trans (le_of_eq (by simp))
      _ = _ := by rw [← sum_mul,← h.new s,pow_succ]; ring
  · filter_upwards [h.old] with s hs
    unfold pattern
    rw [split_sum h.emb_inj]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    have factor (i : Fin (j+1)) : atom A (w s)
        ((Fin.cons 1 (fun i => (g i : F)) : Fin (j+1) → F) i * A (emb x)) =
        (1 - u s) * (1/(Fintype.card ι : ℝ) + shift A emb g (δ s) i x) := by
      obtain ⟨σ,hσ⟩ := h.shift_eq hg i
      rw [(hσ x).1,(hσ x).2,JSS.Proper.atom_letter h.inj,hs]
    have hprod := prod_congr (rfl : (univ : Finset (Fin (j+1))) = univ) fun i _ => factor i
    rw [Fin.prod_univ_succ,prod_mul_distrib] at hprod
    simp only [Fin.cons_zero,one_mul,Fin.cons_succ,prod_const,card_univ,Fintype.card_fin] at hprod
    rw [JSS.Proper.atom_letter h.inj] at hprod
    exact hprod

/-- The power of a pattern of symmetries. -/
theorem sym_growth (h : Near A emb l n w u δ d) {j : ℕ} (hj : 1 ≤ j) {g : Fin j → ratios A}
    (hg : ∀ i, Sym A emb (g i)) :
    Tendsto (fun s => ((Fintype.card ι : ℝ)^j * pattern A (w s) g / (1 - u s)^(j+1))^(n s) *
      Real.exp (-(n s * (Fintype.card ι * ∑ x, pairs (fun i => shift A emb g (δ s) i x))))) l (𝓝 1) := by
  obtain ⟨e,he,hp⟩ := h.pattern_split hg
  have hu1 : ∀ᶠ s in l, u s ≤ 1 := h.u_zero.eventually_le_const one_pos
  have he2 : ∀ᶠ s in l, e s ≤ u s^2 := hu1.mono fun s hs =>
    (he s).2.trans (pow_le_pow_of_le_one (h.u_nonneg s) hs (by omega))
  have main := pattern_growth (n := n) (δ := fun s => shift A emb g (δ s)) (e := e) (u := u) (d := d) (l := l)
    (h.sum_zero.mono fun s hs i => by
      obtain ⟨σ,hσ⟩ := h.shift_eq hg i
      simp_rw [fun x => (hσ x).2 (δ s)]
      rw [Equiv.sum_comp σ (δ s),hs])
    h.d_nonneg
    (h.d_bound.mono fun s hs i x => by
      obtain ⟨σ,hσ⟩ := h.shift_eq hg i
      rw [(hσ x).2]
      exact hs _)
    h.d_zero h.d_three h.u_zero
    (squeeze_zero' (Eventually.of_forall fun s => (he s).1) he2 (by simpa using h.u_zero.pow 2))
    (squeeze_zero' (Eventually.of_forall fun s => mul_nonneg (Nat.cast_nonneg _) (he s).1)
      (he2.mono fun s hs => mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) h.u_two)
  apply main.congr'
  filter_upwards [hp] with s hs
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hs,pow_succ (Fintype.card ι : ℝ) j,mul_div_cancel_right₀ _ hc]

/-- The scaled block weights converge to a sum over the patterns of symmetries. -/
theorem block_limit (h : Near A emb l n w u δ d) {m : T → ℕ} (hm : Tendsto m l atTop)
    (hmn : ∀ᶠ s in l, m s ≤ n s) {ρ : T → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hρ1 : ∀ᶠ s in l, ρ s ≤ 1)
    {j : ℕ} (hj : 1 ≤ j) {c : (Fin j → ratios A) → ℝ}
    (hc : ∀ g : Fin j → ratios A, (∀ i, Sym A emb (g i)) →
      Tendsto (fun s => (m s : ℝ)^(j+1) * ρ s^j * ((1 - u s)^(j+1))^(n s) *
        Real.exp (n s * (Fintype.card ι * ∑ x, pairs (fun i => shift A emb g (δ s) i x)))) l (𝓝 (c g))) :
    Tendsto (fun s => (m s : ℝ)^(j+1) * ((Fintype.card ι : ℝ)^(n s) * ρ s)^j *
      JSS.Proper.blockSum A (w s) (n s) j) l (𝓝 (∑ g : Fin j → ratios A,
        if ∀ i, Sym A emb (g i) then c g else 0)) := by
  have hn : Tendsto n l atTop := tendsto_atTop_mono' l hmn hm
  unfold JSS.Proper.blockSum
  simp_rw [mul_sum]
  apply tendsto_finsetSum
  intro g _
  split
  · rename_i hg
    have hlim := (hc g hg).mul (h.sym_growth hj hg)
    rw [mul_one] at hlim
    apply hlim.congr'
    filter_upwards [h.u_zero.eventually_lt_const one_pos] with s hs
    have h1 : (1 - u s)^(j+1) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [Real.exp_neg,div_pow,mul_pow,mul_pow]
    field_simp
    rw [← pow_mul,← pow_mul,Nat.mul_comm j (n s)]
    ring
  · rename_i hg
    have hlim := (pattern_tendsto (A := A) h.weight_limit g).const_mul ((Fintype.card ι : ℝ)^j)
    obtain ⟨θ,h1,h2⟩ := exists_between (outside_loss h.inj h.emb_inj g hg)
    have hpos (s : T) : 0 ≤ (Fintype.card ι : ℝ)^j * pattern A (w s) g :=
      mul_nonneg (by positivity) (JSS.Proper.pattern_nonneg (h.nonneg s) g)
    have hdec := poly_decay hn hpos h2 (hlim.eventually_le_const h1) (j+1)
    apply squeeze_zero' _ _ hdec
    · refine Eventually.of_forall fun s => ?_
      have := hρ s
      have := JSS.Proper.pattern_nonneg (h.nonneg s) g
      positivity
    · filter_upwards [hmn,hρ1] with s hs hr
      have e : (m s : ℝ)^(j+1) * ((Fintype.card ι : ℝ)^(n s) * ρ s)^j * pattern A (w s) g^(n s) =
          (m s : ℝ)^(j+1) * ((Fintype.card ι : ℝ)^j * pattern A (w s) g)^(n s) * ρ s^j := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j (n s)]
        ring
      rw [e]
      have h3 : 0 ≤ (m s : ℝ)^(j+1) * ((Fintype.card ι : ℝ)^j * pattern A (w s) g)^(n s) :=
        mul_nonneg (by positivity) (pow_nonneg (hpos s) _)
      refine (mul_le_of_le_one_right h3 (pow_le_one₀ (hρ s) hr)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _)
        (pow_nonneg (hpos s) _)

end Near
end JSS.Split
