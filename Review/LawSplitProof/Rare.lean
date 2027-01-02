module

public import Review.LawSplitProof.Bias

/-! A rare new letter. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Split

open Finset Filter Topology JSS.Moving Matrix
open scoped Classical

variable {T : Type*} {l : Filter T} {F : Type*} [Field F] {k : ℕ}
variable {ι : Type} [Fintype ι] {b : ι → F} {c : F}

/-- The size of the new mass. -/
theorem rare_mass {m n : T → ℕ} (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s) {u : T → ℝ}
    (hu : ∀ s, 0 ≤ u s) (hu1 : ∀ s, u s ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    (h : Tendsto (fun s => (m s : ℝ) * (1 - u s)^(n s)) l (𝓝 lam)) :
    Tendsto u l (𝓝 0) ∧ Tendsto (fun s => n s * u s^2) l (𝓝 0) := by
  have hn : Tendsto n l atTop := tendsto_atTop_mono' l (hmn.mono fun s hs => hs.le) hm
  let K := -Real.log (lam/2)
  have key : ∀ᶠ s in l, n s * u s ≤ 1 * Real.log (n s) + K := by
    filter_upwards [h.eventually_const_le (by linarith : lam/2 < lam),hmn,hm.eventually_ge_atTop 1] with s h1 h2 h3
    have hm0 : (0:ℝ) < m s := by exact_mod_cast h3
    have h4 : 0 < (m s : ℝ) * (1 - u s)^(n s) := lt_of_lt_of_le (by linarith) h1
    have h5 : 0 < (1 - u s)^(n s) := pos_of_mul_pos_right h4 hm0.le
    have h6 : 0 < 1 - u s := by
      rcases (sub_nonneg.mpr (hu1 s)).eq_or_lt with h0 | h0
      · rw [← h0,zero_pow (by omega)] at h5
        exact absurd h5 (lt_irrefl _)
      · exact h0
    have h7 := Real.log_le_log (by linarith : 0 < lam/2) h1
    rw [Real.log_mul hm0.ne' h5.ne',Real.log_pow] at h7
    have h8 := Real.log_le_sub_one_of_pos h6
    have h9 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) (n s))
    have h10 : Real.log (m s) ≤ Real.log (n s) := Real.log_le_log hm0 (by exact_mod_cast h2.le)
    simp only [K]
    nlinarith
  have hn1 := hn.eventually_ge_atTop 1
  constructor
  · apply squeeze_zero' (Eventually.of_forall hu) _ (log_decay hn 1 K 1)
    filter_upwards [key,hn1] with s h1 h2
    rw [pow_one,le_div_iff₀ (by exact_mod_cast h2),mul_comm]
    exact h1
  · apply squeeze_zero' (Eventually.of_forall fun s => by positivity) _ (log_decay hn 1 K 2)
    filter_upwards [key,hn1] with s h1 h2
    rw [le_div_iff₀ (by exact_mod_cast h2)]
    calc _ = (n s * u s)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (hu s)) h1 2

/-- The letters with one more letter. -/
def adjoin (b : ι → F) (c : F) (o : Option ι) : F := o.elim c b

theorem adjoin_injective (hb : Function.Injective b) (hc : c ∉ Set.range b) :
    Function.Injective (adjoin b c) := by
  rintro (_|x) (_|y) h
  · rfl
  · exact absurd ⟨y,h.symm⟩ hc
  · exact absurd ⟨x,h⟩ hc
  · exact congrArg some (hb h)

theorem rare_near (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) (hc : c ∉ Set.range b) (hc0 : c ≠ 0)
    {m n : T → ℕ} (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s) {w : T → Option ι → ℝ}
    (hw : ∀ s o, 0 ≤ w s o) (hs : ∀ s, ∑ o, w s o = 1) {v : ι → ℝ} {r : T → ι → ℝ}
    (hr : ∀ x, Tendsto (fun s => Real.sqrt (n s) * r s x) l (𝓝 0))
    (hold : ∀ s x, w s (some x) = (1 - w s none) * (1/(Fintype.card ι : ℝ) + v x / Real.sqrt (n s) + r s x))
    {lam : ℝ} (hlam : 0 < lam) (h : Tendsto (fun s => (m s : ℝ) * (1 - w s none)^(n s)) l (𝓝 lam)) :
    Near (adjoin b c) some l n w (fun s => w s none) (fun s x => v x / Real.sqrt (n s) + r s x)
      (fun s => (∑ x, |v x| + 1) / Real.sqrt (n s)) := by
  have hn : Tendsto n l atTop := tendsto_atTop_mono' l (hmn.mono fun s hs => hs.le) hm
  have hn1 := hn.eventually_ge_atTop 1
  have hsq : Tendsto (fun s => Real.sqrt (n s)) l atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
  have le_one (s : T) : w s none ≤ 1 := by
    rw [← hs s]; exact single_le_sum (f := w s) (fun o _ => hw s o) (mem_univ _)
  obtain ⟨hu,hu2⟩ := rare_mass hm hmn (fun s => hw s none) le_one hlam h
  have hV : 0 ≤ ∑ x, |v x| := sum_nonneg fun x _ => abs_nonneg _
  refine ⟨adjoin_injective hb hc,?_,Option.some_injective _,hw,hs,Eventually.of_forall fun s x => ?_,
    fun s => ?_,fun s => by positivity,?_,hsq.const_div_atTop _,?_,hu,hu2⟩
  · rintro (_|x)
    · exact hc0
    · exact h0 x
  · rw [hold s x]; ring
  · have h1 := hs s
    rw [Fintype.sum_option] at h1
    linarith
  · rw [eventually_all]
    intro x
    have h1 := (hr x).abs
    rw [abs_zero] at h1
    filter_upwards [h1.eventually_le_const one_pos,hn1] with s h2 h3
    have h4 : 0 < Real.sqrt (n s) := Real.sqrt_pos.mpr (by exact_mod_cast h3)
    rw [le_div_iff₀ h4,← abs_of_pos h4,← abs_mul,abs_of_pos h4,add_mul,div_mul_cancel₀ _ h4.ne',mul_comm (r s x)]
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    exact single_le_sum (f := fun x => |v x|) (fun x _ => abs_nonneg _) (mem_univ x)
  · have h1 := hsq.const_div_atTop ((∑ x, |v x| + 1)^3)
    apply h1.congr'
    filter_upwards [hn1] with s h3
    have h4 : 0 < Real.sqrt (n s) := Real.sqrt_pos.mpr (by exact_mod_cast h3)
    have h5 : (n s : ℝ) = Real.sqrt (n s)^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    nth_rewrite 2 [h5]
    field_simp

/-- The exponent of a symmetry pattern in the limit. -/
def energy (b : ι → F) (v : ι → ℝ) {j : ℕ} (g : Fin j → F) : ℝ :=
  Fintype.card ι * ∑ x, pairs (fun i => atom b v ((Fin.cons 1 g : Fin (j+1) → F) i * b x))

theorem rare_term (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) (hc : c ∉ Set.range b) (hc0 : c ≠ 0)
    {m n : T → ℕ} (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s) {u : T → ℝ}
    {v : ι → ℝ} {r : T → ι → ℝ} (hr : ∀ x, Tendsto (fun s => Real.sqrt (n s) * r s x) l (𝓝 0))
    {lam : ℝ} (h : Tendsto (fun s => (m s : ℝ) * (1 - u s)^(n s)) l (𝓝 lam)) {j : ℕ}
    (g : Fin j → ratios (adjoin b c)) :
    Tendsto (fun s => (m s : ℝ)^(j+1) * 1^j * ((1 - u s)^(j+1))^(n s) *
        Real.exp (n s * (Fintype.card ι * ∑ x, pairs (fun i =>
          shift (adjoin b c) some g (fun x => v x / Real.sqrt (n s) + r s x) i x)))) l
      (𝓝 (lam^(j+1) * Real.exp (energy b v (fun i => (g i : F))))) := by
  have hn : Tendsto n l atTop := tendsto_atTop_mono' l (hmn.mono fun s hs => hs.le) hm
  have hn1 := hn.eventually_ge_atTop 1
  have lim (z : F) : Tendsto (fun s => Real.sqrt (n s) *
      atom b (fun x => v x / Real.sqrt (n s) + r s x) z) l (𝓝 (atom b v z)) := by
    unfold atom
    simp_rw [mul_sum]
    apply tendsto_finsetSum
    intro x _
    split
    · have := (hr x).const_add (v x)
      rw [add_zero] at this
      apply this.congr'
      filter_upwards [hn1] with s h3
      have h4 : 0 < Real.sqrt (n s) := Real.sqrt_pos.mpr (by exact_mod_cast h3)
      field_simp
    · simpa using tendsto_const_nhds
  have hpairs (x : ι) : Tendsto (fun s => (n s : ℝ) * pairs (fun i =>
      shift (adjoin b c) some g (fun x => v x / Real.sqrt (n s) + r s x) i x)) l
      (𝓝 (pairs (fun i => atom b v ((Fin.cons 1 (fun i => (g i : F)) : Fin (j+1) → F) i * b x)))) := by
    have : Tendsto (fun s => pairs (fun i => Real.sqrt (n s) *
        shift (adjoin b c) some g (fun x => v x / Real.sqrt (n s) + r s x) i x)) l
        (𝓝 (pairs (fun i => atom b v ((Fin.cons 1 (fun i => (g i : F)) : Fin (j+1) → F) i * b x)))) := by
      unfold pairs
      apply tendsto_finsetSum
      intro i _
      apply tendsto_finsetSum
      intro i' _
      split
      · exact (lim _).mul (lim _)
      · exact tendsto_const_nhds
    apply this.congr
    intro s
    rw [pairs_scale,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hexp := (Real.continuous_exp.tendsto _).comp
    ((tendsto_finsetSum univ fun x _ => hpairs x).const_mul (Fintype.card ι : ℝ))
  apply ((h.pow (j+1)).mul hexp).congr
  intro s
  simp only [Function.comp]
  rw [one_pow,mul_one,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (n s)]
  congr 2
  rw [← mul_sum]
  ring

theorem rare_limit [Algebra ℚ F] (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) (ha : 2 ≤ Fintype.card ι)
    (hc : c ∉ Set.range b) (hc0 : c ≠ 0) (hk : 1 ≤ k)
    {m n : T → ℕ} (hm : Tendsto m l atTop) (hmn : ∀ᶠ s in l, m s < n s) {w : T → Option ι → ℝ}
    (hw : ∀ s o, 0 ≤ w s o) (hs : ∀ s, ∑ o, w s o = 1) {v : ι → ℝ} {r : T → ι → ℝ}
    (hr : ∀ x, Tendsto (fun s => Real.sqrt (n s) * r s x) l (𝓝 0))
    (hold : ∀ s x, w s (some x) = (1 - w s none) * (1/(Fintype.card ι : ℝ) + v x / Real.sqrt (n s) + r s x))
    {lam : ℝ} (hlam : 0 < lam) (h : Tendsto (fun s => (m s : ℝ) * (1 - w s none)^(n s)) l (𝓝 lam))
    (E : ∀ s, Matrix (Fin (m s)) (Fin (n s)) (Option ι) → Prop)
    (hE : (∀ s X, E s X ↔ (X.map (adjoin b c)).rank + k ≤ m s) ∨
      (∀ s X, E s X ↔ (X.map (adjoin b c)).rank + k = m s)) :
    Tendsto (fun s => (Fintype.card ι : ℝ)^(n s * k) * JSS.Sparse.mass (w s) (E s)) l
      (𝓝 (blocks k fun j => lam^(j.val+2) * (∑ g : Fin (j.val+1) → ratios (adjoin b c),
        if ∀ i, Sym (adjoin b c) some (g i : F) then Real.exp (energy b v (fun i => (g i : F))) else 0) /
          (j.val+2).factorial)) := by
  have near := rare_near hb h0 hc hc0 hm hmn hw hs hr hold hlam h
  have hlim := near.scaled_limit (k := k)
    (c := fun j g => lam^(j+1) * Real.exp (energy b v (fun i => (g i : F)))) ha hk hm hmn
    (ρ := fun _ => 1) (fun s => zero_le_one) (Eventually.of_forall fun s => le_rfl)
    (fun j hj hjk g _ => rare_term hb h0 hc hc0 hm hmn hr h g) E hE
  have e (j : ℕ) : (∑ g : Fin j → ratios (adjoin b c), if ∀ i, Sym (adjoin b c) some (g i : F) then
      lam^(j+1) * Real.exp (energy b v (fun i => (g i : F))) else 0) =
      lam^(j+1) * ∑ g : Fin j → ratios (adjoin b c), if ∀ i, Sym (adjoin b c) some (g i : F) then
        Real.exp (energy b v (fun i => (g i : F))) else 0 := by
    rw [mul_sum]
    exact sum_congr rfl fun g _ => by split <;> simp
  simp_rw [e] at hlim
  apply hlim.congr
  intro s
  rw [mul_one,← pow_mul]

/-- The symmetry group. -/
def group (b : ι → F) : Set F := {g | g ≠ 0 ∧ (fun y => g * y) '' Set.range b = Set.range b}

theorem group_sym (hb : Function.Injective b) {g : F} : g ∈ group b ↔ g ≠ 0 ∧ ∀ x, ∃ y, g * b x = b y := by
  unfold group
  rw [Set.mem_ofPred_eq]
  apply and_congr_right
  intro hg0
  constructor
  · intro h x
    have : g * b x ∈ Set.range b := by rw [← h]; exact ⟨b x,⟨x,rfl⟩,rfl⟩
    obtain ⟨y,hy⟩ := this
    exact ⟨y,hy.symm⟩
  · intro h
    choose f hf using h
    have hi : Function.Injective f := fun x y e => by
      have := (hf x).trans ((congrArg b e).trans (hf y).symm)
      exact hb (mul_left_cancel₀ hg0 this)
    have hs := Finite.surjective_of_injective hi
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨f x,(hf x).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨b x,⟨x,rfl⟩,hf x⟩

theorem group_ratio [Nonempty ι] (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) {g : F} (hg : g ∈ group b) :
    g ∈ ratios (adjoin b c) := by
  obtain ⟨x⟩ := ‹Nonempty ι›
  obtain ⟨y,hy⟩ := ((group_sym hb).mp hg).2 x
  exact mem_ratios.mpr ⟨some y,some x,h0 y,h0 x,by
    change b y / b x = g
    rw [← hy,mul_div_cancel_right₀ _ (h0 x)]⟩

theorem group_finite [Nonempty ι] (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) : (group b).Finite :=
  (Finset.finite_toSet (ratios (adjoin b 0))).subset fun _ hg => group_ratio hb h0 hg

theorem group_finsum [Nonempty ι] (hb : Function.Injective b) (h0 : ∀ x, b x ≠ 0) (j : ℕ) (f : (Fin j → F) → ℝ) :
    ∑ g : Fin j → ratios (adjoin b c), (if ∀ i, Sym (adjoin b c) some (g i : F) then f (fun i => (g i : F)) else 0) =
      ∑ᶠ g : Fin j → group b, f (fun i => (g i : F)) := by
  have : Finite (group b) := group_finite hb h0
  have : Fintype (group b) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,← sum_filter]
  symm
  apply sum_bij (fun g _ => fun i => (⟨(g i : F),group_ratio hb h0 (g i).property⟩ : ratios (adjoin b c)))
  · intro g _
    rw [mem_filter]
    exact ⟨mem_univ _,fun i => ((group_sym hb).mp (g i).property).2⟩
  · intro g _ g' _ h
    funext i
    have := congrFun h i
    exact Subtype.ext (congrArg (fun z => z.val) this)
  · intro g hg
    rw [mem_filter] at hg
    exact ⟨fun i => ⟨g i,(group_sym hb).mpr ⟨ratio_ne _,hg.2 i⟩⟩,mem_univ _,rfl⟩
  · intro g _
    rfl

end JSS.Split
