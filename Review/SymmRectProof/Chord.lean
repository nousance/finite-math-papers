module

public import Review.SymmFirstProof.Count
public import Review.SymmRectProof.Witness

@[expose] public section

/-! # Counting pivots level by level -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmDeduct
open FiniteMath.SymmCount FiniteMath.SymmRect Finset Module Filter Matrix
open scoped Classical

variable {s : ℕ}

/-- The level of a pivot. -/
def level (U : Board s) (L : ℕ) : ℕ := ⌊min (Real.logb 2 (heavyMax U L)) ((s:ℝ)/2)⌋₊

theorem entries_eq (q : ℕ) [Fact q.Prime] (U : Board s) :
    (ints U).map (Int.cast : ℤ → ZMod q) = entries (ZMod q) U := by
  ext i j; simp only [ints, entries, Matrix.map_apply, Matrix.of_apply]; split <;> simp

theorem exists_border {q : ℕ} [Fact q.Prime] (S : Submodule (ZMod q) (Fin s → ZMod q)) (d : ℕ)
    (h : d ≤ finrank (ZMod q) S) :
    ∃ Λ : Matrix (Fin s) (Fin d) (ZMod q), Λ.rank = d ∧ ∀ j, (fun i => Λ i j) ∈ S := by
  let b := finBasis (ZMod q) S
  refine ⟨Matrix.of fun i j => (b (Fin.castLE h j)).1 i, ?_, fun j => (b _).2⟩
  have li : LinearIndependent (ZMod q)
      (Matrix.of fun i j => (b (Fin.castLE h j)).1 i : Matrix (Fin s) (Fin d) (ZMod q))ᵀ.row :=
    (b.linearIndependent.map' S.subtype (Submodule.ker_subtype _)).comp _ (Fin.castLE_injective h)
  rw [← rank_transpose, li.rank_matrix, Fintype.card_fin]

/-- The pivots with two names at `q` of dimension at least `d`. -/
def named (q s d r : ℕ) (𝒯 : Finset (Submodule (ZMod q) (Fin s → ZMod q))) : Finset (Board s) :=
  univ.filter fun U => (∀ i j, U i j = U j i) ∧ ∃ S ∈ 𝒯, ∃ S' ∈ 𝒯, d ≤ finrank (ZMod q) S ∧
    d ≤ finrank (ZMod q) S' ∧
    ∀ (m k : ℕ) (Λ : Matrix (Fin s) (Fin m) (ZMod q)) (Λ' : Matrix (Fin s) (Fin k) (ZMod q)),
      (∀ j, (fun i => Λ i j) ∈ S) → (∀ j, (fun i => Λ' i j) ∈ S') →
      (fromBlocks ((ints U).map (Int.cast : ℤ → ZMod q)) Λ' Λᵀ 0).rank ≤ s + r

theorem named_card (q s d r : ℕ) [Fact q.Prime] (𝒯 : Finset (Submodule (ZMod q) (Fin s → ZMod q)))
    (N : ℝ) (N0 : 0 ≤ N)
    (h : ∀ (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) (ZMod q)), Λ₁.rank = d → Λ₂.rank = d →
      (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ (bordered (entries (ZMod q) U) Λ₁ Λ₂).rank ≤ s + r).card : ℝ) ≤ N) :
    ((named q s d r 𝒯).card : ℝ) ≤ (𝒯.card:ℝ) * 𝒯.card * N := by
  let 𝒜 := (𝒯 ×ˢ 𝒯).filter fun w => d ≤ finrank (ZMod q) w.1 ∧ d ≤ finrank (ZMod q) w.2
  have pick : ∀ w : Submodule (ZMod q) (Fin s → ZMod q) × Submodule (ZMod q) (Fin s → ZMod q),
      ∃ Λ : Matrix (Fin s) (Fin d) (ZMod q) × Matrix (Fin s) (Fin d) (ZMod q), w ∈ 𝒜 →
        Λ.1.rank = d ∧ Λ.2.rank = d ∧ (∀ j, (fun i => Λ.1 i j) ∈ w.1) ∧ ∀ j, (fun i => Λ.2 i j) ∈ w.2 := by
    intro w
    by_cases hw : w ∈ 𝒜
    · obtain ⟨-, a1, a2⟩ := mem_filter.1 hw
      obtain ⟨Λ, b1, b2⟩ := exists_border w.1 d a1
      obtain ⟨Λ', b1', b2'⟩ := exists_border w.2 d a2
      exact ⟨(Λ, Λ'), fun _ => ⟨b1, b1', b2, b2'⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hw⟩
  choose Λ hΛ using pick
  let F : Submodule (ZMod q) (Fin s → ZMod q) × Submodule (ZMod q) (Fin s → ZMod q) →
      Finset (Board s) := fun w => univ.filter fun U =>
        (∀ i j, U i j = U j i) ∧ (bordered (entries (ZMod q) U) (Λ w).1 (Λ w).2).rank ≤ s + r
  have sub : named q s d r 𝒯 ⊆ 𝒜.biUnion F := by
    intro U hU
    obtain ⟨-, a1, S, hS, S', hS', d1, d2, a2⟩ := mem_filter.1 hU
    have hw : (S, S') ∈ 𝒜 := mem_filter.2 ⟨mem_product.2 ⟨hS, hS'⟩, d1, d2⟩
    obtain ⟨-, -, b3, b4⟩ := hΛ _ hw
    refine mem_biUnion.2 ⟨_, hw, mem_filter.2 ⟨mem_univ _, a1, ?_⟩⟩
    rw [← entries_eq]
    exact a2 d d _ _ b3 b4
  have c𝒜 : (𝒜.card : ℝ) ≤ (𝒯.card:ℝ) * 𝒯.card := by
    have := card_filter_le (𝒯 ×ˢ 𝒯) fun w => d ≤ finrank (ZMod q) w.1 ∧ d ≤ finrank (ZMod q) w.2
    rw [card_product] at this
    exact_mod_cast this
  calc ((named q s d r 𝒯).card : ℝ) ≤ ((𝒜.biUnion F).card : ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ ∑ w ∈ 𝒜, ((F w).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _w ∈ 𝒜, N := sum_le_sum fun w hw => h _ _ (hΛ w hw).1 (hΛ w hw).2.1
    _ = 𝒜.card * N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- Parameters for the adaptive variant of Appendix E.1. -/
def bigL (τ : ℝ) : ℕ := ⌈1/τ⌉₊
def delta (τ : ℝ) : ℝ := (2:ℝ)^(-((bigL τ:ℝ)+1))
def Qzero (τ : ℝ) : ℝ := max (⌈4/delta τ⌉₊+1) (max ((2:ℝ)^(2+4/τ)) 3)

theorem bigL_pos {τ : ℝ} (τ0 : 0 < τ) : 1 ≤ bigL τ := Nat.ceil_pos.2 (by positivity)

theorem Qzero_gt (τ : ℝ) : 4/delta τ < Qzero τ :=
  lt_of_le_of_lt (Nat.le_ceil _) (lt_of_lt_of_le (by linarith) (le_max_left _ _))

theorem exists_catalogue (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ : ℝ) (τ0 : 0 < τ)
    (τ1 : τ < 1/10) : ∃ P 𝒮 t₁, IsCatalogue τ (Qzero τ) P 𝒮 t₁ := by
  obtain ⟨P, hP, 𝒮, t₁, H⟩ := SymmAdapt.adaptive hFR τ (Qzero τ) τ0 τ1
    ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨P, 𝒮, t₁, hP, H⟩

/-- The level case of Theorem E.2 without the strict saving, plus the bound on `h` in Lemma E.1. -/
theorem chord (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ : ℝ) (τ0 : 0 < τ) (τ1 : τ < 1/10) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      (∀ U ∈ pivots s, Real.logb 2 (heavyMax U (bigL τ)) ≤ s/2 + τ*s) ∧
      ∀ j : ℕ, 2*j ≤ s → (((pivots s).filter fun U => level U (bigL τ) = j).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - j*s/4 + 4*τ*(s:ℝ)^2 + τ*s) := by
  obtain ⟨P, 𝒮, t₁, hcat⟩ := exists_catalogue hFR τ τ0 τ1
  obtain ⟨s₁, hs₁, H⟩ := witness hFR τ (Qzero τ) τ0 (bigL τ) (bigL_pos τ0) (Qzero_gt τ) P 𝒮 t₁ hcat
  have thr : ∀ q : ℕ, ∃ s₂ : ℕ, q ∈ P → ∀ [Fact q.Prime], ∀ s : ℕ, s₂ ≤ s → ∀ d : ℕ, 2*d ≤ s →
      ∀ (r : ℕ) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) (ZMod q)), Λ₁.rank = d → Λ₂.rank = d →
      (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ (bordered (entries (ZMod q) U) Λ₁ Λ₂).rank ≤ s + r).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + τ*(s:ℝ)^2) := by
    intro q
    by_cases hq : q ∈ P
    · obtain ⟨h1, h2⟩ := hcat.1 q hq
      have : Fact q.Prime := ⟨h1⟩
      obtain ⟨C, hC⟩ := hFR q h1
      obtain ⟨s₂, h⟩ := SymmFirst.bordered_mod τ τ0 (by linarith) q
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h2) C hC
      exact ⟨s₂, fun _ _ => h⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose s₂ hs₂ using thr
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (Real.logb 2 P.card / τ)
  refine ⟨max s₁ (max (P.sup s₂) n₀), fun s hs => ?_⟩
  have g1 := (le_max_left _ _).trans hs
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have g3 : (n₀:ℝ) ≤ s := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  refine ⟨fun U hU => (H s g1 U hU).1, fun j hj => ?_⟩
  set d := ⌈(j:ℝ) - 2*τ*s⌉₊ with hd
  set r := ⌊τ*s⌋₊ with hr
  have hdj : d ≤ j := Nat.ceil_le.2 (by linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) τ0.le) s0])
  have sub : ((pivots s).filter fun U => level U (bigL τ) = j) ⊆
      P.biUnion fun q => named q s d r (𝒮 q s) := by
    intro U hU
    obtain ⟨hU, hl⟩ := mem_filter.1 hU
    obtain ⟨-, q, hq, S, hS, S', hS', d1, d2, hrank⟩ := H s g1 U hU
    have hH : (j:ℝ) ≤ Real.logb 2 (heavyMax U (bigL τ)) := by
      have h0 : 0 ≤ min (Real.logb 2 (heavyMax U (bigL τ))) ((s:ℝ)/2) :=
        le_min (Real.logb_nonneg (by norm_num) (by
          exact_mod_cast one_le_heavyMax U _ (bigL_pos τ0))) (by positivity)
      have := Nat.floor_le h0
      rw [show ⌊min (Real.logb 2 (heavyMax U (bigL τ))) ((s:ℝ)/2)⌋₊ = j from hl] at this
      exact this.trans (min_le_left _ _)
    exact mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hU).2.1.1, S, hS, S', hS',
      Nat.ceil_le.2 (by linarith), Nat.ceil_le.2 (by linarith), hrank⟩⟩
  set N : ℝ := (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + τ*(s:ℝ)^2) with hN
  have each : ∀ q ∈ P, ((named q s d r (𝒮 q s)).card : ℝ) ≤
      (2:ℝ)^(τ*(s:ℝ)^2) * (2:ℝ)^(τ*(s:ℝ)^2) * N := by
    intro q hq
    have : Fact q.Prime := ⟨(hcat.1 q hq).1⟩
    refine (named_card q s d r (𝒮 q s) N (by positivity)
      (hs₂ q hq s ((le_sup hq).trans g2) d (by omega) r)).trans ?_
    have := (hcat.2 s (hs₁.trans g1)).1 q hq
    gcongr
  have hPcard : (P.card : ℝ) ≤ (2:ℝ)^(τ*s) := by
    rcases Nat.eq_zero_or_pos P.card with h0 | h0
    · rw [h0]; push_cast; positivity
    · rw [← Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast h0)]
      have := hn₀.le.trans g3
      rwa [div_le_iff₀ τ0, mul_comm] at this
  calc (((pivots s).filter fun U => level U (bigL τ) = j).card : ℝ)
      ≤ ((P.biUnion fun q => named q s d r (𝒮 q s)).card : ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ ∑ q ∈ P, ((named q s d r (𝒮 q s)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _q ∈ P, (2:ℝ)^(τ*(s:ℝ)^2) * (2:ℝ)^(τ*(s:ℝ)^2) * N := sum_le_sum each
    _ = P.card * ((2:ℝ)^(τ*(s:ℝ)^2) * (2:ℝ)^(τ*(s:ℝ)^2) * N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^(τ*s) * ((2:ℝ)^(τ*(s:ℝ)^2) * (2:ℝ)^(τ*(s:ℝ)^2) * N) := by gcongr
    _ = (2:ℝ)^(τ*s + (τ*(s:ℝ)^2 + τ*(s:ℝ)^2 + ((s:ℝ)^2/2 - d*s/4 + r*s/2 + τ*(s:ℝ)^2))) := by
      rw [hN, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    _ ≤ _ := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have a1 : (j:ℝ) - 2*τ*s ≤ d := Nat.le_ceil _
      have a2 : (r:ℝ) ≤ τ*s := Nat.floor_le (by positivity)
      have a3 := mul_le_mul_of_nonneg_right a1 s0
      have a4 := mul_le_mul_of_nonneg_right a2 s0
      nlinarith

/-- Theorem E.2 without the strict saving, with error `5 τ s²`. -/
theorem cumulative (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ : ℝ) (τ0 : 0 < τ)
    (τ1 : τ < 1/10) : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ h : ℝ, 0 ≤ h →
      (((pivots s).filter fun U => (2:ℝ)^h ≤ heavyMax U (bigL τ)).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - h*s/4 + 5*τ*(s:ℝ)^2) := by
  obtain ⟨s₁, H⟩ := chord hFR τ τ0 τ1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (4/τ)
  refine ⟨max s₁ (max n₀ 1), fun s hs h h0 => ?_⟩
  obtain ⟨H1, H2⟩ := H s ((le_max_left _ _).trans hs)
  have g3 : (n₀:ℝ) ≤ s := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hs4 : 4 ≤ τ*s := by
    have := hn₀.le.trans g3
    rwa [div_le_iff₀ τ0, mul_comm] at this
  have s0 : (0:ℝ) < s := by linarith
  let G := (pivots s).filter fun U => (2:ℝ)^h ≤ heavyMax U (bigL τ)
  let M : ℝ := (2:ℝ)^((s:ℝ)^2/2 - (h - τ*s - 1)*s/4 + 4*τ*(s:ℝ)^2 + τ*s)
  have hG : ∀ U ∈ G, 2*level U (bigL τ) ≤ s ∧ h - τ*s - 1 ≤ level U (bigL τ) := by
    intro U hU
    obtain ⟨hU, hh⟩ := mem_filter.1 hU
    have h1 : (1:ℝ) ≤ heavyMax U (bigL τ) := by exact_mod_cast one_le_heavyMax U _ (bigL_pos τ0)
    have h2 : h ≤ Real.logb 2 (heavyMax U (bigL τ)) := by
      rwa [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    have h3 := H1 U hU
    have h4 : 0 ≤ min (Real.logb 2 (heavyMax U (bigL τ))) ((s:ℝ)/2) := le_min (by linarith) (by positivity)
    constructor
    · have : (level U (bigL τ) : ℝ) ≤ s/2 := (Nat.floor_le h4).trans (min_le_right _ _)
      have : (2:ℝ)*level U (bigL τ) ≤ s := by linarith
      exact_mod_cast this
    · have := Nat.lt_floor_add_one (min (Real.logb 2 (heavyMax U (bigL τ))) ((s:ℝ)/2))
      have h5 : h - τ*s ≤ min (Real.logb 2 (heavyMax U (bigL τ))) ((s:ℝ)/2) :=
        le_min (by linarith) (by linarith)
      unfold level; linarith
  have key : (G.card : ℝ) ≤ (s+1) * M := by
    rw [card_eq_sum_card_fiberwise (f := fun U => level U (bigL τ)) (t := range (s+1)) (fun U hU =>
      mem_coe.2 (mem_range.2 (by
        have := (hG U hU).1; change level U (bigL τ) < s+1; omega)))]
    push_cast
    calc ∑ j ∈ range (s+1), ((G.filter fun U => level U (bigL τ) = j).card : ℝ)
        ≤ ∑ _j ∈ range (s+1), M := sum_le_sum fun j _ => by
          rcases (G.filter fun U => level U (bigL τ) = j).eq_empty_or_nonempty with e | ⟨U, hU⟩
          · rw [e, card_empty, Nat.cast_zero]; positivity
          · obtain ⟨a1, a2⟩ := mem_filter.1 hU
            obtain ⟨a3, a4⟩ := hG U a1
            rw [a2] at a3 a4
            refine le_trans (le_trans (Nat.cast_le.2 (card_le_card ?_)) (H2 j a3)) ?_
            · intro V hV
              obtain ⟨b1, b2⟩ := mem_filter.1 hV
              exact mem_filter.2 ⟨(mem_filter.1 b1).1, b2⟩
            · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have := mul_le_mul_of_nonneg_right a4 s0.le
              linarith
      _ = (s+1) * M := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  refine key.trans ?_
  have e1 : (s:ℝ)+1 ≤ (2:ℝ)^(2*(s:ℝ)) := by
    have := log_le (x := (s:ℝ)+1) (by linarith)
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)] at this
    exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  calc ((s:ℝ)+1) * M ≤ (2:ℝ)^(2*(s:ℝ)) * M := by gcongr
    _ = (2:ℝ)^(2*(s:ℝ) + ((s:ℝ)^2/2 - (h - τ*s - 1)*s/4 + 4*τ*(s:ℝ)^2 + τ*s)) := by
      rw [← Real.rpow_add (by norm_num)]
    _ ≤ _ := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := mul_le_mul_of_nonneg_right hs4 s0.le
      nlinarith

end FiniteMath.SymmDeduct
