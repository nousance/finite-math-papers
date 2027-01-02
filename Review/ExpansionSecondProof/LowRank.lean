module

public import Review.ExpansionSecondProof.Shorts
public import Review.ExpansionSecondProof.Asym
public import Review.ExpansionProof.CoarseWide
public import Review.ExpansionExclusions.Solution

@[expose] public section

/-! # Squares with rank at most n − 2 -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n : ℕ}

/-- A smaller base absorbs constants, powers and a shift. -/
theorem eventually_absorb (C : ℝ) (k L : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C * ((n:ℝ)+1)^k * a^(n-L) ≤ b^n := by
  have hb := ha.trans hab
  have hδ : 0 < Real.log (b/a) := Real.log_pos ((one_lt_div ha).mpr hab)
  filter_upwards [eventually_poly_le (C / a^L) k hδ, eventually_ge_atTop L] with n hn hL
  have h₁ : a^n * (a^L)⁻¹ = a^(n-L) := by
    rw [← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hL]
  calc C * ((n:ℝ)+1)^k * a^(n-L) = C / a^L * ((n:ℝ)+1)^k * a^n := by rw [← h₁]; ring
    _ ≤ Real.exp (Real.log (b/a) * n) * a^n := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = b^n := by
      rw [mul_comm (Real.log _), Real.exp_natCast_mul, Real.exp_log (by positivity), ← mul_pow,
        div_mul_cancel₀ _ ha.ne']

/-- Exchange of rows and columns for the common law of the entries. -/
theorem mass_flip3 (l : Fin 3 → ℝ) (E : (Fin m → Fin n → Fin 3) → Prop) :
    mass (weight fun _ : Fin n => weight fun _ : Fin m => l) (fun M => E (flip3 M)) =
      mass (weight fun _ : Fin m => weight fun _ : Fin n => l) E := mass_flip l E

/-- The rows of an array with one column removed. -/
def dropCol (j : Fin (m+1)) (M : Fin n → Fin (m+1) → Fin 3) : Fin n → Fin m → Fin 3 :=
  fun i a => M i (j.succAbove a)

theorem mass_dropCol {l : Fin 3 → ℝ} (hl : Law l) (j : Fin (m+1))
    (E : (Fin n → Fin m → Fin 3) → Prop) :
    mass (weight fun _ : Fin n => weight fun _ : Fin (m+1) => l) (fun M => E (dropCol j M)) =
      mass (weight fun _ : Fin n => weight fun _ : Fin m => l) E := by
  have h₁ := mass_flip3 (m := m+1) (n := n) l (fun X => E (flip3 fun a => X (j.succAbove a)))
  have h₂ := mass_drop (Law.weight (ι := Fin n) fun _ => hl) j (fun X => E (flip3 X))
  have h₃ := mass_flip3 (m := n) (n := m) l E
  exact h₁.trans (h₂.trans h₃)

/-- After removing any column there is still a relation. -/
def Deep (M : Fin n → Fin m → Fin 3) : Prop := ∀ j, ∃ z, z ≠ 0 ∧ z j = 0 ∧ Rel M z

theorem mass_deep_col {l : Fin 3 → ℝ} (hl : Law l) (j : Fin (m+1)) :
    mass (weight fun _ : Fin n => weight fun _ : Fin (m+1) => l)
      (fun M => ∃ z, z ≠ 0 ∧ z j = 0 ∧ Rel M z) ≤
    mass (weight fun _ : Fin n => weight fun _ : Fin m => l) (fun M => ∃ z, z ≠ 0 ∧ Rel M z) := by
  rw [← mass_dropCol hl j]
  refine mass_mono (Law.weight fun _ => Law.weight fun _ => hl).nonneg fun M hM => ?_
  obtain ⟨z, hz, hj, hr⟩ := hM
  refine ⟨fun a => z (j.succAbove a), fun h0 => hz (funext fun k => ?_), fun i => ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨a, rfl⟩
    · exact hj
    · exact congrFun h0 a
  · have := hr i
    unfold dot3 at this ⊢
    rw [Fin.sum_univ_succAbove _ j, hj, zero_mul, zero_add] at this
    exact this

/-- Short relations together with a second missing column. -/
theorem mass_short_deep {l : Fin 3 → ℝ} (hl : Law l) {c D : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hc : ∀ a, l a ≤ c) (_hD₀ : 0 ≤ D) (L : ℕ) (hn : 0 < n)
    (hD : ∀ j, mass (weight fun _ : Fin n => weight fun _ : Fin m => l)
      (fun M => ∃ z, z ≠ 0 ∧ z j = 0 ∧ Rel M z) ≤ D) :
    mass (weight fun _ : Fin n => weight fun _ : Fin m => l)
      (fun M => (∃ z, z ≠ 0 ∧ Rel M z ∧ sz z ≤ L) ∧ Deep M) ≤
        m ^ L * n ^ L * m * (c ^ (n - L) * D) := by
  have hlaw := Law.weight (ι := Fin n) (fun _ => Law.weight (ι := Fin m) fun _ => hl)
  let Ev (f : Fin L → Fin m) (g : Fin L → Fin n) (j : Fin m) (M : Fin n → Fin m → Fin 3) : Prop :=
    (∃ z, z ≠ 0 ∧ z j = 0 ∧ Rel M z) ∧
    ∀ i, i ∉ univ.image g → ∃ h : ∃ z, Test3 (univ.image f) (univ.image g) M z,
      h.choose j ≠ 0 ∧ dot3 h.choose (M i) = 0
  refine (mass_mono hlaw.nonneg (F := fun M => ∃ x ∈ (univ : Finset (((Fin L → Fin m) ×
    (Fin L → Fin n)) × Fin m)), Ev x.1.1 x.1.2 x.2 M) fun M hM => ?_).trans ?_
  · obtain ⟨⟨z, hz, hr, hL⟩, hM⟩ := hM
    obtain ⟨z', hz', hle⟩ := exists_minRel hz hr
    obtain ⟨f, g, hex, hrel, hprop⟩ := exists_exposed hz' (hle.trans hL) hn
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz'.1
    exact ⟨((f, g), j), mem_univ _, hM j, fun i _ => ⟨hex, (hprop j hj).1, hrel i⟩⟩
  · refine (mass_exists_mem_le_card hlaw.nonneg _ _ (c := c ^ (n - L) * D) fun x _ => ?_).trans_eq ?_
    · obtain ⟨⟨f, g⟩, j⟩ := x
      dsimp only
      rw [mass_uncurry]
      let J : Finset (Fin n × Fin m) := (univ.image g)ᶜ ×ˢ {j}
      have hJ (i : Fin n) (k : Fin m) : (i, k) ∈ J ↔ i ∉ univ.image g ∧ k = j := by
        rw [mem_product, mem_compl, mem_singleton]
      have h := expose_event (ι := Fin n × Fin m) (R := Fin 3) (w := fun _ => l) (fun _ => hl) J
        (fun A => ∃ z, z ≠ 0 ∧ z j = 0 ∧ Rel (fun i k => A (i, k)) z)
        (fun A p a => ∃ h : ∃ z, Test3 (univ.image f) (univ.image g) (fun i k => A (i, k)) z,
          h.choose j ≠ 0 ∧ dot3 h.choose (update (fun k => A (p.1, k)) j a) = 0)
        (fun A B hAB => by
          refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun hj =>
            forall_congr' fun i => ?_
          have : dot3 z (fun k => A (i, k)) = dot3 z (fun k => B (i, k)) := by
            refine sum_congr rfl fun k _ => ?_
            by_cases hk : k = j
            · rw [hk, hj, zero_mul, zero_mul]
            · dsimp only
              rw [hAB (i, k) fun h => hk ((hJ i k).mp h).2]
          dsimp only
          rw [this])
        (fun A B hAB => by
          funext p a
          have h₁ : Test3 (univ.image f) (univ.image g) (fun i k => A (i, k)) =
              Test3 (univ.image f) (univ.image g) (fun i k => B (i, k)) :=
            Test3_congr _ _ fun i hi => funext fun k => hAB (i, k) fun h => ((hJ i k).mp h).1 hi
          have h₂ : update (fun k => A (p.1, k)) j a = update (fun k => B (p.1, k)) j a := by
            funext k
            by_cases hk : k = j
            · rw [hk, update_self, update_self]
            · rw [update_of_ne hk, update_of_ne hk]
              exact hAB (p.1, k) fun h => hk ((hJ _ k).mp h).2
          rw [h₁, h₂]) hc₀
        (fun A _ p _ => mass_single hc hc₀ _ fun a b ha hb => by
          obtain ⟨h, h₁, h₂⟩ := ha
          obtain ⟨_, _, h₄⟩ := hb
          rw [dot3_update] at h₂ h₄
          have : h.choose j * (letter3 a - letter3 b) = 0 := by linear_combination h₂ - h₄
          exact letter3_injective (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h₁)))
      refine (mass_mono (Law.weight fun _ => hl).nonneg fun A hA => ?_).trans (h.trans ?_)
      · refine ⟨hA.1, fun p hp => ?_⟩
        obtain ⟨i, k⟩ := p
        obtain ⟨hi, rfl⟩ := (hJ i k).mp hp
        have := hA.2 i hi
        have e : update (fun k' => A (i, k')) k (A (i, k)) = fun k' => A (i, k') :=
          update_eq_self k (fun k' => A (i, k'))
        dsimp only
        rw [e]; exact this
      · have h₂ := hD j
        rw [mass_uncurry] at h₂
        refine mul_le_mul (pow_le_pow_of_le_one hc₀ hc₁ ?_) h₂
          (mass_nonneg (Law.weight fun _ => hl).nonneg _) (by positivity)
        rw [card_product, card_singleton, mul_one, card_compl, Fintype.card_fin]
        have : (univ.image g).card ≤ L := card_image_le.trans (by simp)
        omega
    · rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
      simp

/-- The real rank of an array. -/
def rk (M : Fin n → Fin m → Fin 3) : ℕ := ((rowMat M).map (Int.castRingHom ℝ)).rank

theorem rk_flip (M : Fin n → Fin m → Fin 3) : rk (flip3 M) = rk M := by
  unfold rk
  rw [← rank_transpose]; rfl

theorem exists_real_kernel {ι : Type} [Fintype ι] (A : Matrix ι (Fin m) ℝ) (h : A.rank < m) :
    ∃ x : Fin m → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 := by
  by_contra! hcon
  have hinj : Injective A.mulVecLin := (injective_iff_map_eq_zero _).mpr fun x hx => by
    by_contra h0; exact hcon x h0 hx
  have := LinearMap.finrank_range_of_inj hinj
  rw [Module.finrank_fin_fun] at this
  rw [finrank_range_mulVecLin] at this
  omega

theorem deep_of_rk {M : Fin n → Fin m → Fin 3} (h : rk M + 2 ≤ m) : Deep M := by
  intro j
  let A := (rowMat M).map (Int.castRingHom ℝ)
  have hA : A.rank + 2 ≤ m := h
  -- two dimensions of kernel, one condition
  let f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := A.mulVecLin
  have hk : 2 ≤ Module.finrank ℝ (LinearMap.ker f) := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun] at this
    rw [show Module.finrank ℝ (LinearMap.range f) = A.rank from finrank_range_mulVecLin A] at this
    omega
  let g : LinearMap.ker f →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (LinearMap.ker f).subtype
  have hg : ¬ Injective g := by
    intro hinj
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at this
    omega
  obtain ⟨x, hx, hx₀⟩ : ∃ x, g x = 0 ∧ x ≠ 0 := by
    by_contra! h
    exact hg ((injective_iff_map_eq_zero g).mpr h)
  obtain ⟨z, h₁, h₂, h₃⟩ := int_relation M (univ.erase j) (x := x) (fun h0 => hx₀ (Subtype.ext h0))
    (fun k hk => by
      have : k = j := by simpa using hk
      rw [this]; exact hx) x.2
  exact ⟨z, h₁, h₂ j (by simp), h₃⟩

theorem rel_real {M : Fin n → Fin m → Fin 3} {z : Fin m → ℤ} (h : Rel M z) :
    (rowMat M).map (Int.castRingHom ℝ) *ᵥ (fun j => (z j : ℝ)) = 0 := by
  funext i
  have := h i
  rw [← rowMat_mulVec] at this
  have := congrArg ((↑) : ℤ → ℝ) this
  simpa [mulVec, dotProduct] using this

theorem rk_lt_iff {M : Fin n → Fin m → Fin 3} : rk M < m ↔ ∃ z, z ≠ 0 ∧ Rel M z := by
  constructor
  · intro h
    obtain ⟨x, hx, hx₀⟩ := exists_real_kernel _ h
    obtain ⟨z, h₁, _, h₃⟩ := int_relation M univ hx (fun j hj => absurd (mem_univ j) hj) hx₀
    exact ⟨z, h₁, h₃⟩
  · rintro ⟨z, hz, hr⟩
    refine lt_of_le_of_ne ((rank_le_card_width _).trans_eq (by simp)) fun h => hz ?_
    have hinj : Injective ((rowMat M).map (Int.castRingHom ℝ)).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      have := LinearMap.finrank_range_add_finrank_ker
        ((rowMat M).map (Int.castRingHom ℝ)).mulVecLin
      rw [Module.finrank_fin_fun, finrank_range_mulVecLin] at this
      unfold rk at h
      omega
    have := hinj ((rel_real hr).trans (map_zero _).symm)
    funext j
    have := congrFun this j
    rw [Pi.zero_apply] at this ⊢
    exact_mod_cast this

theorem prob_eq_mass (ρ δ : ℝ) (E : (Fin n → Fin m → Fin 3) → Prop) :
    FiniteMath.Boundary.prob ρ (FiniteMath.Boundary.pos ρ δ) (FiniteMath.Boundary.neg ρ δ) E =
      mass (weight fun _ : Fin n => weight fun _ : Fin m => entry3 ρ δ) E := rfl

theorem not_full_of_rel {M : Fin n → Fin m → Fin 3} (h : ∃ z, z ≠ 0 ∧ Rel M z) :
    ¬ FiniteMath.Boundary.full (FiniteMath.Boundary.mat M) := by
  intro hf
  obtain ⟨z, hz, hr⟩ := h
  apply hz
  have : (fun j => (z j : ℚ)) = 0 := by
    apply hf
    funext i
    have := hr i
    have := congrArg ((↑) : ℤ → ℚ) this
    simp only [dot3, Int.cast_sum, Int.cast_mul, Int.cast_zero] at this
    simp only [vecMul, dotProduct, map_apply, Pi.zero_apply, zero_mul, sum_const_zero]
    exact this
  funext j
  have := congrFun this j
  rw [Pi.zero_apply] at this ⊢
  exact_mod_cast this

/-- The part of low rank with a short relation among the columns. -/
theorem low_rank_short (T : ℝ) (s : ℕ) {c : ℝ} (hc : 1/4 < c) :
    ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w → (n:ℝ) * δ^2 ≤ T →
      mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
        (fun M => (∃ z, z ≠ 0 ∧ Rel M z ∧ sz z ≤ s) ∧ Deep M) ≤ c ^ n / 4 := by
  obtain ⟨ε, hε, hε', hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ (1/2+ε)^2 < c := by
    refine ⟨min ((c-1/4)/2) (1/4), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
    have h₁ := min_le_left ((c-1/4)/2) (1/4:ℝ)
    have h₂ := min_le_right ((c-1/4)/2) (1/4:ℝ)
    have h₃ : 0 < min ((c-1/4)/2) (1/4:ℝ) := lt_min (by linarith) (by norm_num)
    nlinarith
  obtain ⟨w, hw, h⟩ := FiniteMath.Boundary.wide_rank_failure_base T (1/2+ε) (by linarith)
  refine ⟨min w ε, lt_min hw hε, ?_⟩
  have h' : ∀ᶠ n : ℕ in atTop, _ := (tendsto_sub_atTop_nat 1).eventually h
  filter_upwards [h', eventually_absorb 4 (2*s+1) (s+1) (a := (1/2+ε)^2) (by positivity) hεc,
    eventually_ge_atTop (s+1)] with n h₁ h₂ hn ρ δ hρ hρ' hδ hT
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have hW : Win ε ρ δ := ⟨hρ, hρ'.trans (min_le_right _ _), hδ.trans (min_le_right _ _)⟩
  have hl := hW.law (by linarith)
  have hD : ∀ j : Fin (k+1), mass (weight fun _ : Fin (k+1) => weight fun _ : Fin (k+1) => entry3 ρ δ)
      (fun M => ∃ z, z ≠ 0 ∧ z j = 0 ∧ Rel M z) ≤ (1/2+ε)^k := by
    intro j
    refine (mass_deep_col hl j).trans ?_
    refine (mass_mono (Law.weight fun _ => Law.weight fun _ => hl).nonneg fun M hM =>
      not_full_of_rel hM).trans ?_
    rw [← prob_eq_mass]
    rw [Nat.add_sub_cancel] at h₁
    refine h₁ (k+1) (Nat.le_succ k) ρ δ hρ (hρ'.trans (min_le_left _ _)) (le_trans ?_ hT)
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (sq_nonneg _)
  refine (mass_short_deep hl (c := 1/2+ε) (by linarith) (by linarith)
    (hW.letter_le (by linarith)) (by positivity) s (Nat.succ_pos k) hD).trans ?_
  have h₃ : (1/2+ε)^(k+1-s) * (1/2+ε)^k ≤ ((1/2+ε)^2)^(k+1-(s+1)) := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have h₄ : (0:ℝ) ≤ ((k+1:ℕ):ℝ) := Nat.cast_nonneg _
  have h₅ : ((k+1:ℕ):ℝ) ^ s * ((k+1:ℕ):ℝ) ^ s * ((k+1:ℕ):ℝ) ≤ (((k+1:ℕ):ℝ)+1)^(2*s+1) := by
    calc _ = ((k+1:ℕ):ℝ)^(2*s+1) := by ring
      _ ≤ _ := pow_le_pow_left₀ h₄ (by linarith) _
  have h₆ := mul_le_mul h₅ h₃ (by positivity) (by positivity)
  linarith

/-- Squares of rank at most n − 2 have upper base at most 1/4. -/
theorem low_rank (T : ℝ) {c : ℝ} (hc : 1/4 < c) : ∃ w > 0, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ →
    ρ ≤ w → |δ| ≤ w → (n:ℝ) * δ^2 ≤ T →
      mass (weight fun _ : Fin n => weight fun _ : Fin n => entry3 ρ δ)
        (fun M => rk M + 2 ≤ n) ≤ c ^ n := by
  obtain ⟨s, c₀, w₁, _, hc₀, hc₀', hw₁, h₁⟩ :=
    FiniteMath.Boundary.Verification.unbordered_deficit_gap 2 2 (by norm_num) (by norm_num) (max T 0) (le_max_right _ _)
  obtain ⟨w₂, hw₂, h₂⟩ := low_rank_short T s hc
  refine ⟨min (min w₁ w₂) (1/2), lt_min (lt_min hw₁ hw₂) (by norm_num), ?_⟩
  have h₁' : ∀ᶠ n : ℕ in atTop, _ := (tendsto_sub_atTop_nat 2).eventually h₁
  filter_upwards [h₁', h₂, eventually_absorb 2 0 2 (a := c₀) (b := c) hc₀ (by norm_num at hc₀'; linarith),
    eventually_ge_atTop 2] with n h₁ h₂ h₃ hn ρ δ hρ hρ' hδ hT
  obtain ⟨t, rfl⟩ : ∃ t, n = t+2 := ⟨n-2, by omega⟩
  rw [Nat.add_sub_cancel] at h₁ h₃
  have hl : Law (entry3 ρ δ) := law3 hρ (by linarith [hρ'.trans (min_le_right _ _)])
    (hδ.trans (min_le_right _ _))
  have hlaw := Law.weight (ι := Fin (t+2)) fun _ => Law.weight (ι := Fin (t+2)) fun _ => hl
  have hρ₁ := (hρ'.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ₂ := (hρ'.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ₂ := (hδ.trans (min_le_left _ _)).trans (min_le_right _ _)
  have g₂ := h₂ ρ δ hρ hρ₂ hδ₂ hT
  have g₁ := h₁ ρ δ hρ hρ₁ (le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith)
    (sq_nonneg _)) (hT.trans (le_max_left _ _)))
  let Gap (X : Fin (t+2) → Fin (t+2) → Fin 3) : Prop :=
    let A := (Matrix.of fun i j => ![(0 : ℤ),1,-1] (X j i)).map (Int.castRingHom ℝ)
    A.rank ≤ t ∧
      (∀ u : Fin (t+2) → ℝ, u ᵥ* A = 0 → u ≠ 0 → s < (univ.filter fun i => u i ≠ 0).card) ∧
      (∀ v : Fin (t+2) → ℝ, A *ᵥ v = 0 → v ≠ 0 → s < (univ.filter fun j => v j ≠ 0).card)
  have g₃ : mass (weight fun _ : Fin (t+2) => weight fun _ : Fin (t+2) => entry3 ρ δ) Gap ≤ c₀^t := by
    refine le_trans (le_of_eq ?_) g₁
    unfold mass
    refine sum_congr rfl fun X _ => ?_
    by_cases hX : Gap X
    · exact (ite_eq_left hX).trans (Eq.symm (ite_eq_left hX))
    · exact (ite_eq_right hX).trans (Eq.symm (ite_eq_right hX))
  have g₄ : mass (weight fun _ : Fin (t+2) => weight fun _ : Fin (t+2) => entry3 ρ δ)
      (fun M => (∃ z, z ≠ 0 ∧ Rel (flip3 M) z ∧ sz z ≤ s) ∧ Deep (flip3 M)) ≤ c^(t+2) / 4 := by
    rw [mass_flip3 (m := t+2) (n := t+2) (entry3 ρ δ) (fun M => (∃ z, z ≠ 0 ∧ Rel M z ∧ sz z ≤ s) ∧ Deep M)]
    exact g₂
  have short (M : Fin (t+2) → Fin (t+2) → Fin 3) (u : Fin (t+2) → ℝ) (hu : u ≠ 0)
      (hM : (rowMat M).map (Int.castRingHom ℝ) *ᵥ u = 0)
      (hs : (univ.filter fun i => u i ≠ 0).card ≤ s) : ∃ z, z ≠ 0 ∧ Rel M z ∧ sz z ≤ s := by
    obtain ⟨z, h₁, h₂, h₃⟩ := int_relation M (univ.filter fun i => u i ≠ 0) hu
      (fun j hj => by by_contra h; exact hj (mem_filter.mpr ⟨mem_univ _, h⟩)) hM
    exact ⟨z, h₁, h₃, (sz_le_of_support h₂).trans hs⟩
  refine (mass_mono hlaw.nonneg (F := fun M => (((∃ z, z ≠ 0 ∧ Rel M z ∧ sz z ≤ s) ∧ Deep M) ∨
    ((∃ z, z ≠ 0 ∧ Rel (flip3 M) z ∧ sz z ≤ s) ∧ Deep (flip3 M))) ∨ Gap (flip3 M))
    fun M hM => ?_).trans ((mass_or_le hlaw.nonneg _ _).trans ?_)
  · have hM' : rk (flip3 M) + 2 ≤ t+2 := by rw [rk_flip]; exact hM
    by_cases h₁ : ∃ z, z ≠ 0 ∧ Rel M z ∧ sz z ≤ s
    · exact Or.inl (Or.inl ⟨h₁, deep_of_rk hM⟩)
    by_cases h₂ : ∃ z, z ≠ 0 ∧ Rel (flip3 M) z ∧ sz z ≤ s
    · exact Or.inl (Or.inr ⟨h₂, deep_of_rk hM'⟩)
    refine Or.inr ⟨by have : rk M ≤ t := by omega
                      exact this, fun u hu hu₀ => ?_, fun v hv hv₀ => ?_⟩
    · by_contra hs
      refine h₂ (short _ u hu₀ ?_ (not_lt.mp hs))
      rw [← vecMul_transpose]
      exact hu
    · by_contra hs
      exact h₁ (short _ v hv₀ hv (not_lt.mp hs))
  · have g₅ := mass_or_le hlaw.nonneg (fun M => (∃ z, z ≠ 0 ∧ Rel M z ∧ sz z ≤ s) ∧ Deep M)
      (fun M => (∃ z, z ≠ 0 ∧ Rel (flip3 M) z ∧ sz z ≤ s) ∧ Deep (flip3 M))
    have g₆ : mass (weight fun _ : Fin (t+2) => weight fun _ : Fin (t+2) => entry3 ρ δ)
        (fun M => Gap (flip3 M)) ≤ c₀^t := by
      rw [mass_flip3 (m := t+2) (n := t+2) (entry3 ρ δ) Gap]; exact g₃
    rw [pow_zero, mul_one] at h₃
    linarith

end FiniteMath.SecondTerm
end
