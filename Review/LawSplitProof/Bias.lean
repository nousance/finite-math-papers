module

public import Review.LawSplitProof.Probability
public import Mathlib.Data.Nat.Choose.Cast

/-! Two unequal weights near the uniform law. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Split

open Finset Filter Topology JSS.Moving Matrix
open scoped Classical

variable {T : Type*} {l : Filter T} {F : Type*} [Field F] {k : ℕ}
variable {ι : Type} [Fintype ι] {b : ι → F}

/-- Powers of the logarithm lose against the number itself. -/
theorem log_decay {n : T → ℕ} (hn : Tendsto n l atTop) (c K : ℝ) (p : ℕ) :
    Tendsto (fun s => (c * Real.log (n s) + K)^p / n s) l (𝓝 0) := by
  have hc : Tendsto (fun s => (n s : ℝ)) l atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 p one_ne_zero).comp hc
  have h2 := h1.const_mul ((|c| + |K|)^p)
  rw [mul_zero] at h2
  apply squeeze_zero_norm' _ h2
  have h3 := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop 1
  filter_upwards [h3] with s hs
  simp only [Function.comp] at hs ⊢
  rw [Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast,one_mul,add_zero,← mul_div_assoc,← mul_pow]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by linarith : 0 < Real.log (n s)),add_mul]
  have := abs_nonneg K
  nlinarith

theorem pairs_const (J : ℕ) (y : ℝ) : pairs (fun _ : Fin J => y) = (J.choose 2 : ℝ) * y^2 := by
  induction J with
  | zero => simp [pairs]
  | succ J ih =>
    rw [pairs_succ,ih,Nat.choose_succ_succ' J 1]
    simp
    ring

/-- Only the first and the last size occur. -/
theorem blocks_two (hk : 2 ≤ k) (C : Fin k → ℝ) (h : ∀ j : Fin k, j.val ≠ 0 → j.val + 1 ≠ k → C j = 0) :
    blocks k C = (C ⟨0,by omega⟩)^k / k.factorial + C ⟨k-1,by omega⟩ := by
  let z : Fin k := ⟨0,by omega⟩
  let e : Fin k := ⟨k-1,by omega⟩
  have hze : z ≠ e := by simp only [z,e,ne_eq,Fin.mk.injEq]; omega
  have hsum : ∀ c : Fin k → ℕ, (∀ j, j ≠ z → j ≠ e → c j = 0) →
      ∑ j, (j.val+1) * c j = c z + k * c e := by
    intro c hc
    rw [← sum_subset (subset_univ {z,e}),sum_pair hze]
    · have : e.val + 1 = k := by simp only [e]; omega
      rw [this]
      simp [z]
    · intro j _ hj
      simp only [mem_insert,mem_singleton,not_or] at hj
      rw [hc j hj.1 hj.2,mul_zero]
  have hprod : ∀ c : Fin k → ℕ, (∀ j, j ≠ z → j ≠ e → c j = 0) →
      ∏ j, (C j)^(c j) / ((c j).factorial : ℝ) =
        (C z)^(c z) / (c z).factorial * ((C e)^(c e) / (c e).factorial) := by
    intro c hc
    rw [← prod_subset (subset_univ {z,e}),prod_pair hze]
    intro j _ hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    rw [hc j hj.1 hj.2]
    simp
  have h1z : ∀ (x : ℕ) (j : Fin k), j ≠ z → (Pi.single z x : Fin k → ℕ) j = 0 := fun x j hj => by
    rw [Pi.single_apply]
    exact ite_eq_right hj
  have h1e : ∀ (x : ℕ) (j : Fin k), j ≠ e → (Pi.single e x : Fin k → ℕ) j = 0 := fun x j hj => by
    rw [Pi.single_apply]
    exact ite_eq_right hj
  unfold blocks
  rw [sum_eq_add (Pi.single z k : Fin k → ℕ) (Pi.single e 1)]
  · rw [hsum _ fun j hj _ => h1z k j hj,hsum _ fun j _ hj => h1e 1 j hj,
      hprod _ fun j hj _ => h1z k j hj,hprod _ fun j _ hj => h1e 1 j hj,
      h1z k e hze.symm,h1e 1 z hze]
    simp [z,e]
  · intro hc
    have := congrFun hc e
    rw [h1z k e hze.symm] at this
    simp at this
  · rintro c _ ⟨h1,h2⟩
    split
    · rename_i hs
      by_cases hall : ∀ j, j ≠ z → j ≠ e → c j = 0
      · exfalso
        rw [hsum c hall] at hs
        rcases Nat.lt_or_ge (c e) 1 with h0 | h0
        · apply h1
          funext j
          by_cases hj : j = z
          · subst hj
            rw [Pi.single_eq_same]
            have : c e = 0 := by omega
            rw [this] at hs
            omega
          · rw [h1z k j hj]
            by_cases hj' : j = e
            · rw [hj']; omega
            · exact hall j hj hj'
        · have h3 : c e = 1 := by
            by_contra h3
            have : 2 ≤ c e := by omega
            have := Nat.mul_le_mul_left k this
            omega
          apply h2
          funext j
          by_cases hj : j = e
          · subst hj
            rw [Pi.single_eq_same,h3]
          · rw [h1e 1 j hj]
            by_cases hj' : j = z
            · rw [h3] at hs
              rw [hj']; omega
            · exact hall j hj' hj
      · push Not at hall
        obtain ⟨j,hj1,hj2,hj3⟩ := hall
        apply prod_eq_zero (mem_univ j)
        have : C j = 0 := h j (fun hh => hj1 (Fin.ext hh)) (fun hh => hj2 (Fin.ext (by simp only [e]; omega)))
        rw [this,zero_pow hj3,zero_div]
    · rfl
  · intro hc
    exfalso
    apply hc
    rw [Fintype.mem_piFinset]
    intro j
    rw [mem_range]
    by_cases hj : j = z
    · subst hj; rw [Pi.single_eq_same]; omega
    · rw [h1z k j hj]; omega
  · intro hc
    exfalso
    apply hc
    rw [Fintype.mem_piFinset]
    intro j
    rw [mem_range]
    by_cases hj : j = e
    · subst hj; rw [Pi.single_eq_same]; omega
    · rw [h1e 1 j hj]; omega

/-- The laws of Section 22.1 are near the uniform law. -/
theorem bias_near (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) (ha : 2 ≤ Fintype.card ι) (hk : 2 ≤ k)
    {m n : T → ℕ} (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s) {v : T → ι → ℝ}
    (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x) {t : ℝ}
    (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t)) :
    Near b id l n (fun s x => 1/(Fintype.card ι : ℝ) + v s x) (fun _ => 0) v
      (fun s => Real.sqrt (∑ x, v s x^2)) := by
  have hn : Tendsto n l atTop := tendsto_atTop_mono' l (hmn.mono fun s hs => hs.le) hm
  have ha1 : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 1 ≤ Fintype.card ι)
  have hq (s : T) : 0 ≤ ∑ x, v s x^2 := sum_nonneg fun x _ => sq_nonneg _
  have key : ∀ᶠ s in l, n s * ∑ x, v s x^2 ≤ 1 * Real.log (n s) + (|t| + 1) := by
    filter_upwards [ht.eventually_le_const (u := |t| + 1) (by have := le_abs_self t; linarith),hmn,
      hm.eventually_ge_atTop 1] with s h1 h2 h3
    have h4 : 0 ≤ Real.log (m s) := Real.log_natCast_nonneg _
    have h5 : Real.log (m s) ≤ Real.log (n s) :=
      Real.log_le_log (by exact_mod_cast h3) (by exact_mod_cast h2.le)
    have h6 : (2:ℝ)/k ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]
      exact_mod_cast hk
    have h7 : (2:ℝ)/k * Real.log (m s) ≤ Real.log (m s) := mul_le_of_le_one_left h4 h6
    have h8 : n s * ∑ x, v s x^2 ≤ n s * Fintype.card ι * ∑ x, v s x^2 := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (hq s)) ha1
    linarith
  have hn1 := hn.eventually_ge_atTop 1
  have sq0 : Tendsto (fun s => ∑ x, v s x^2) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall hq) _ (log_decay hn 1 (|t|+1) 1)
    filter_upwards [key,hn1] with s h1 h2
    rw [pow_one,le_div_iff₀ (by exact_mod_cast h2),mul_comm]
    exact h1
  refine ⟨hb,h0,Function.injective_id,fun s y => hw s y,fun s => ?_,Eventually.of_forall fun s x => by simp,
    fun s => ?_,fun s => Real.sqrt_nonneg _,Eventually.of_forall fun s x => ?_,?_,?_,tendsto_const_nhds,?_⟩
  · rw [sum_add_distrib,hv s]
    simp only [sum_const,card_univ,nsmul_eq_mul,add_zero]
    exact mul_one_div_cancel (by linarith)
  · simp only [id]
    rw [sum_add_distrib,hv s]
    simp only [sum_const,card_univ,nsmul_eq_mul,add_zero]
    rw [mul_one_div_cancel (by linarith),sub_self]
  · exact Real.abs_le_sqrt (single_le_sum (f := fun x => v s x^2) (fun x _ => sq_nonneg _) (mem_univ x))
  · have := (Real.continuous_sqrt.tendsto 0).comp sq0
    rwa [Real.sqrt_zero] at this
  · have h3 := (Real.continuous_sqrt.tendsto 0).comp (log_decay hn 1 (|t|+1) 3)
    rw [Real.sqrt_zero] at h3
    apply squeeze_zero' (Eventually.of_forall fun s => by positivity) _ h3
    filter_upwards [key,hn1] with s h1 h2
    have hn0 : (0:ℝ) < n s := by exact_mod_cast h2
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hn0,mul_pow,← pow_mul,show 3*2 = 2*3 from rfl,pow_mul,Real.sq_sqrt (hq s)]
    calc _ = (n s * ∑ x, v s x^2)^3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hn0.le (hq s)) h1 3
  · simpa using tendsto_const_nhds

/-- The exponent of one block after scaling. -/
theorem bias_term (hk : 2 ≤ k) {m : T → ℕ} (hm : Tendsto m l atTop) {τ : T → ℝ} {t : ℝ}
    (hτ : Tendsto (fun s => τ s - 2/k * Real.log (m s)) l (𝓝 t)) {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    Tendsto (fun s => (m s : ℝ)^(j+1) * Real.exp (-((2 + 2/k) * Real.log (m s)))^j *
      Real.exp (((j+1).choose 2 : ℝ) * τ s)) l
      (𝓝 (if j = 1 ∨ j = k then Real.exp (((j+1).choose 2 : ℝ) * t) else 0)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc : (((j+1).choose 2 : ℕ) : ℝ) = (j+1) * j / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have rewrite : ∀ᶠ s in l, Real.exp (((j+1).choose 2 : ℝ) * (τ s - 2/k * Real.log (m s)) +
      (-(((j:ℝ)-1) * (k-j) / k)) * Real.log (m s)) =
      (m s : ℝ)^(j+1) * Real.exp (-((2 + 2/k) * Real.log (m s)))^j *
      Real.exp (((j+1).choose 2 : ℝ) * τ s) := by
    filter_upwards [hm.eventually_ge_atTop 1] with s hs
    have hm0 : (0:ℝ) < m s := by exact_mod_cast hs
    have e : (m s : ℝ)^(j+1) = Real.exp (((j+1 : ℕ) : ℝ) * Real.log (m s)) := by
      rw [Real.exp_natCast_mul,Real.exp_log hm0]
    rw [e,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,hc]
    congr 1
    push_cast
    field_simp
    ring
  apply Tendsto.congr' rewrite
  have h1 := hτ.const_mul ((j+1).choose 2 : ℝ)
  split
  · rename_i h
    have hz : ((j:ℝ)-1) * (k-j) = 0 := by
      rcases h with h | h
      · rw [h]; simp
      · rw [h]; simp
    rw [hz]
    simp only [zero_div,neg_zero,zero_mul,add_zero]
    exact (Real.continuous_exp.tendsto _).comp h1
  · rename_i h
    push Not at h
    apply Real.tendsto_exp_atBot.comp
    apply h1.add_atBot
    have hneg : -(((j:ℝ)-1) * (k-j) / k) < 0 := by
      have h2 : (0:ℝ) < j - 1 := by
        have : (2:ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
        linarith
      have h3 : (0:ℝ) < k - j := by
        have : (j:ℝ) + 1 ≤ k := by exact_mod_cast (by omega : j+1 ≤ k)
        linarith
      have := div_pos (mul_pos h2 h3) hk0
      linarith
    exact (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm)).const_mul_atTop_of_neg hneg

theorem bias_limit [Algebra ℚ F] (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) (ha : 2 ≤ Fintype.card ι)
    (hG : ∀ g : F, g ≠ 0 → (∀ x, ∃ y, g * b x = b y) → g = 1) (hk : 2 ≤ k)
    {m n : T → ℕ} (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s) {v : T → ι → ℝ}
    (hv : ∀ s, ∑ x, v s x = 0) (hw : ∀ s x, 0 ≤ 1/(Fintype.card ι : ℝ) + v s x) {t : ℝ}
    (ht : Tendsto (fun s => n s * Fintype.card ι * ∑ x, v s x^2 - 2/k * Real.log (m s)) l (𝓝 t))
    (E : ∀ s, Matrix (Fin (m s)) (Fin (n s)) ι → Prop)
    (hE : (∀ s X, E s X ↔ (X.map b).rank + k ≤ m s) ∨ (∀ s X, E s X ↔ (X.map b).rank + k = m s)) :
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) *
      JSS.Sparse.mass (fun x => 1/(Fintype.card ι : ℝ) + v s x) (E s) / (m s : ℝ)^(2*k+2)) l
      (𝓝 (Real.exp (k*t) / (2^k * k.factorial) + Real.exp (((k+1).choose 2 : ℝ) * t) / (k+1).factorial)) := by
  have near := bias_near hb h0 ha hk hm hmn hv hw ht
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hone (g : ratios b) (hg : Sym b id (g : F)) : (g : F) = 1 := hG g (ratio_ne g) hg
  have hlim := near.scaled_limit (k := k) (c := fun j _ => if j = 1 ∨ j = k then
      Real.exp (((j+1).choose 2 : ℝ) * t) else 0) ha (by omega) hm hmn
    (ρ := fun s => Real.exp (-((2 + 2/k) * Real.log (m s)))) (fun s => (Real.exp_pos _).le)
    (Eventually.of_forall fun s => by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.log (m s) := Real.log_natCast_nonneg _
      have : 0 ≤ (2 + 2/(k:ℝ)) * Real.log (m s) := by positivity
      linarith)
    (fun j hj hjk g hg => by
      apply (bias_term hk hm (τ := fun s => n s * Fintype.card ι * ∑ x, v s x^2) ht hj hjk).congr
      intro s
      have hs (i : Fin (j+1)) (x : ι) : shift b id g (v s) i x = v s x := by
        have h1 : (Fin.cons 1 (fun i => (g i : F)) : Fin (j+1) → F) i = 1 := by
          refine Fin.cases ?_ (fun i => ?_) i
          · simp
          · simpa using hone (g i) (hg i)
        unfold shift
        rw [h1,one_mul]
        exact JSS.Proper.atom_letter (a := fun x => b (id x)) hb x
      simp_rw [hs,pairs_const]
      rw [← mul_sum]
      simp only [sub_zero,one_pow,mul_one]
      congr 2
      ring)
    E hE
  let one : ratios b := ⟨1,by
    obtain ⟨x⟩ := hne
    exact mem_ratios.mpr ⟨x,x,h0 x,h0 x,div_self (h0 x)⟩⟩
  have hsum (j : ℕ) : (∑ g : Fin j → ratios b, if ∀ i, Sym b id (g i : F) then
      (if j = 1 ∨ j = k then Real.exp (((j+1).choose 2 : ℝ) * t) else 0) else 0) =
      if j = 1 ∨ j = k then Real.exp (((j+1).choose 2 : ℝ) * t) else 0 := by
    rw [sum_eq_single (fun _ => one)]
    · rw [ite_eq_left]
      exact fun _ x => ⟨x,by simp [one]⟩
    · intro g _ hg
      apply ite_eq_right
      intro h
      apply hg
      funext i
      exact Subtype.ext (hone (g i) (h i))
    · simp
  simp_rw [hsum] at hlim
  rw [blocks_two hk] at hlim
  · have e1 : ((0+1+1).choose 2 : ℕ) = 1 := rfl
    have e2 : k - 1 + 1 = k := by omega
    have e3 : k - 1 + 2 = k + 1 := by omega
    simp only [e1,e2,e3,zero_add,true_or,or_true,ite_true] at hlim
    have e4 : (Real.exp (((1:ℕ):ℝ) * t) / ((2:ℕ).factorial : ℝ))^k / k.factorial =
        Real.exp (k*t) / (2^k * k.factorial) := by
      rw [div_pow,← Real.exp_natCast_mul,div_div]
      simp
    rw [e4] at hlim
    apply hlim.congr'
    filter_upwards [hm.eventually_ge_atTop 1] with s hs
    have hm0 : (0:ℝ) < m s := by exact_mod_cast hs
    have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have e5 : Real.exp (-((2 + 2/k) * Real.log (m s)))^k = ((m s : ℝ)^(2*k+2))⁻¹ := by
      rw [← Real.exp_natCast_mul,← Real.exp_log (pow_pos hm0 (2*k+2)),← Real.exp_neg,Real.log_pow]
      congr 1
      push_cast
      field_simp
    rw [mul_pow,e5,← pow_mul]
    ring
  · intro j h1 h2
    rw [ite_eq_right (by omega),zero_div]

end JSS.Split
