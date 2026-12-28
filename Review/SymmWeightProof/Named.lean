module

public import Review.SymmWeightProof.Encode
public import Review.SymmWeightProof.Tuples
public import Review.SymmWeightProof.Regime

@[expose] public section

/-! # The weighted count of pivots with named borders -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmWeight
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {s d : ℕ} {β B κ : ℝ}

/-- The constant of the weighted lists, per `s²/T_s`. -/
def costC (β B κ : ℝ) : ℝ := 7 + B + κ*(4*(κ+1)/β+1)

theorem costC_nonneg (β0 : 0 < β) (B0 : 0 ≤ B) (κ0 : 0 ≤ κ) : 0 ≤ costC β B κ := by
  unfold costC; positivity

theorem pow_two (κ : ℝ) (n : ℕ) : ((2:ℝ)^κ)^n = (2:ℝ)^(κ*n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]

/-- Weighted lists cost half of `|T| b` positions. -/
theorem tuple_bits (h : Regime β B s) (κ0 : 0 ≤ κ) (hd : 2*d ≤ s)
    (U : Matrix (Fin s) (Fin s) ℚ) (hU : IntB (s+2) U)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ) (t₁ : Tame (s+2) (2*s) Λ₁) (t₂ : Tame (s+2) (2*s) Λ₂)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (hΔ₂ : Δ₂ ⊆ A \ T) (hΔ₁ : Δ₁ ⊆ Aᶜ \ T)
    (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) ℚ)
    (p1 : core U Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1) (p2 : P * core U Λ₁ Λ₂ T Δ₂ Δ₁ = 1)
    (u : Fin s → ↥(kept A T Δ₂ Δ₁) → Bool → ℝ) (hu : ∀ c, c ∈ T → IsGrid ((2:ℝ)^κ) (u c)) :
    (∑ x ∈ (univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Bool)).filter (fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 → Fits U Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')),
        ∏ c : ↥T, wgt (u c.1) (x c)) ≤
      (2:ℝ)^(κ*(T.card * (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d):ℝ)/2) + costC β B κ * ((s:ℝ)^2/scaleT s)) := by
  have a1 : (1:ℝ) ≤ (2:ℝ)^κ := Real.one_le_rpow one_le_two κ0
  -- the weights of other labels do not matter
  let u' : Fin s → ↥(kept A T Δ₂ Δ₁) → Bool → ℝ := fun c => if c ∈ T then u c else fun _ b => if b then 0 else 1
  have hu' : ∀ c, IsGrid ((2:ℝ)^κ) (u' c) := by
    intro c
    by_cases hc : c ∈ T
    · simp only [u', hc, if_true]; exact hu c hc
    · simp only [u', hc, if_false]
      exact ⟨fun _ b => by split <;> norm_num, fun _ b => by split <;> norm_num, fun _ => by simpa using a1⟩
  have eu : ∀ c : ↥T, u' c.1 = u c.1 := fun c => ite_eq_left c.2
  have gs : (kept A T Δ₂ Δ₁).card ≤ s := by
    have := card_le_univ (kept A T Δ₂ Δ₁); rwa [Fintype.card_fin] at this
  have Ts : T.card ≤ s := by have := card_le_univ T; rwa [Fintype.card_fin] at this
  have key := tuple_mass (η := dens β s) h.hs hd h.rect a1 h.B0 h.dens_pos h.dens_le h.rpow_neg.le h.tiny U hU
    Λ₁ Λ₂ t₁ t₂ A T Δ₂ Δ₁ hΔ₂ hΔ₁ P p1 p2 u' hu' (lights β κ s) (h.lights_small κ0 gs)
  simp only [eu] at key
  refine key.trans ?_
  set b := Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d)
  set g := (kept A T Δ₂ Δ₁).card
  set l := lights β κ s
  set q := (s:ℝ)/scaleT s with hq
  have hc := h.heavy_cost (κ := κ) b
  calc _ ≤ (2:ℝ)^T.card * ((2:ℝ)^(κ*b/2 + (6+B)*q))^T.card * (((2:ℝ)^κ)^g)^l := by gcongr
    _ = (2:ℝ)^((T.card:ℝ) + (κ*b/2 + (6+B)*q)*T.card + κ*g*l) := by
        rw [pow_two, pow_two, pow_two, ← Real.rpow_natCast 2 T.card, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos]
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have q1 := h.one_le_quot
        have ll := h.lights_le κ0
        have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
        have T1 : (T.card:ℝ) ≤ s := by exact_mod_cast Ts
        have g1 : (g:ℝ) ≤ s := by exact_mod_cast gs
        have B0 := h.B0
        have b0 := h.β0
        have e : (s:ℝ)^2/scaleT s = s*q := by rw [hq]; ring
        have e1 : (T.card:ℝ) ≤ s*q := T1.trans (le_mul_of_one_le_right s0 q1)
        have e2 : (6+B)*q*T.card ≤ (6+B)*(s*q) := by
          calc (6+B)*q*T.card ≤ (6+B)*q*s := by gcongr
            _ = _ := by ring
        have e3 : κ*g*l ≤ κ*(4*(κ+1)/β+1)*(s*q) := by
          calc κ*g*l ≤ κ*s*((4*(κ+1)/β+1)*q) := by gcongr
            _ = _ := by ring
        rw [e]; unfold costC
        linarith

/-- The weighted encoding after Theorem 4.2 with the scalar bound of Lemma 4.3. -/
theorem bordered_mass (hs : 1 ≤ s) {K : Type} [Field K] (κ0 : 0 ≤ κ) {σ : Sym2 (Fin s) → Bool → ℝ}
    (hσ : IsSym ((2:ℝ)^κ) σ)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d)
    (hd : 2*d ≤ s) (r : ℕ) (E : ℝ)
    (hE : ∀ (A T Δ₂ Δ₁ : Finset (Fin s)) (k δ : ℕ), Δ₂ ⊆ A \ T → Δ₁ ⊆ Aᶜ \ T →
      Δ₂.card = δ → Δ₁.card = δ → T.card + δ = k → k + d ≤ s →
      (kept A T Δ₂ Δ₁).card + k + δ = s →
      ∀ U, Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U →
      ∀ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
      core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 → P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 →
      (∑ x ∈ (univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Bool)).filter (fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 →
          Fits (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')),
        ∏ c : ↥T, wgt (rowGrid σ (kept A T Δ₂ Δ₁) c.1) (x c)) ≤
        (2:ℝ) ^ (κ*(((k:ℝ)-δ) * (s-k+d) / 2) + E)) :
    (∑ U ∈ (univ : Finset (Fin s → Fin s → Bool)).filter (fun U =>
      (∀ i j, U i j = U j i) ∧ (bordered (entries K U) Λ₁ Λ₂).rank ≤ s + r), bwt σ U) ≤
      (2:ℝ) ^ (κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + E + (κ+5)*s) := by
  have a1 : (1:ℝ) ≤ (2:ℝ)^κ := Real.one_le_rpow one_le_two κ0
  set F := (univ : Finset (Fin s → Fin s → Bool)).filter (fun U =>
      (∀ i j, U i j = U j i) ∧ (bordered (entries K U) Λ₁ Λ₂).rank ≤ s + r) with hF
  let I := (Finset (Fin s) × Finset (Fin s)) × Finset (Fin s) × Finset (Fin s)
  let L : I → Finset (Fin s → Fin s → Bool) := fun l => F.filter fun U =>
    ∃ κ δ : ℕ, (bordered (entries K U) Λ₁ Λ₂).rank + κ = s + d ∧ l.2.1 ⊆ l.1.1 \ l.1.2 ∧
      l.2.2 ⊆ l.1.1ᶜ \ l.1.2 ∧ l.2.1.card = δ ∧ l.2.2.card = δ ∧ l.1.2.card + δ = κ ∧
      (kept l.1.1 l.1.2 l.2.1 l.2.2).card + κ + δ = s ∧ Labelled Λ₁ Λ₂ l.1.1 l.1.2 l.2.1 l.2.2 U
  have b0 := hσ.bwt_nonneg
  have cover : ∀ U ∈ F, ∃ l, U ∈ L l := by
    intro U hU
    have hU' := (mem_filter.1 hU).2
    have hle : (bordered (entries K U) Λ₁ Λ₂).rank ≤ s + d := by
      have := Matrix.rank_le_card_width (bordered (entries K U) Λ₁ Λ₂)
      simpa using this
    obtain ⟨κ, hκ⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨A, T, Δ₂, Δ₁, δ, h⟩ := exists_label Λ₁ Λ₂ h₁ h₂ U hU'.1 κ hκ.symm
    exact ⟨((A, T), Δ₂, Δ₁), mem_filter.2 ⟨hU, κ, δ, hκ.symm, h⟩⟩
  have each : ∀ l, ∑ U ∈ L l, bwt σ U ≤ (2:ℝ) ^ (κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + E + (κ+1)*s) := by
    rintro ⟨⟨A, T⟩, Δ₂, Δ₁⟩
    rcases (L ((A, T), Δ₂, Δ₁)).eq_empty_or_nonempty with h0 | ⟨U₀, h0⟩
    · rw [h0, sum_empty]; positivity
    obtain ⟨hU₀, k, δ, hκ, a1', a2, a3, a4, a5, a6, -⟩ := mem_filter.1 h0
    have hr := (mem_filter.1 hU₀).2.2
    have hκs := kernel_le (entries K U₀) Λ₁ Λ₂ h₁ h₂ k hκ
    let x : ℝ := κ*(((k:ℝ)-δ) * (s-k+d) / 2) + E
    have hM := encoding_mass a1 hσ Λ₁ Λ₂ A T Δ₂ Δ₁ a1' a2 δ a3 a4 _ _ ((2:ℝ)^x) (by positivity) rfl rfl
      (fun U hU P p1 p2 => hE A T Δ₂ Δ₁ k δ a1' a2 a3 a4 a5 hκs a6 U hU P p1 p2)
    have hsub : ∑ U ∈ L ((A, T), Δ₂, Δ₁), bwt σ U ≤
        ∑ U ∈ (univ : Finset (Fin s → Fin s → Bool)).filter (Labelled Λ₁ Λ₂ A T Δ₂ Δ₁), bwt σ U := by
      refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => b0 U
      obtain ⟨-, _, _, -, -, -, -, -, -, -, h⟩ := mem_filter.1 hU
      exact mem_filter.2 ⟨mem_univ _, h⟩
    set g := (kept A T Δ₂ Δ₁).card with hg
    set e := rowsRank Λ₁ (A \ (T ∪ Δ₂)) + rowsRank Λ₂ (Aᶜ \ (T ∪ Δ₁)) with he
    have e1 : e ≤ 2*d := by
      have := rowsRank_le Λ₁ (A \ (T ∪ Δ₂)); have := rowsRank_le Λ₂ (Aᶜ \ (T ∪ Δ₁)); omega
    have e2 : e ≤ g := by
      have := rowsRank_le_card Λ₁ (A \ (T ∪ Δ₂)); have := rowsRank_le_card Λ₂ (Aᶜ \ (T ∪ Δ₁))
      have : g = (A \ (T ∪ Δ₂)).card + (Aᶜ \ (T ∪ Δ₁)).card := by
        rw [hg, kept, card_union_of_disjoint]
        exact disjoint_left.2 fun x hx hx' => mem_compl.1 (mem_sdiff.1 hx').1 (mem_sdiff.1 hx).1
      omega
    have ch : ∀ n : ℕ, ((n.choose 2 : ℕ):ℝ) ≤ (n:ℝ)*(n+1)/2 := fun n => by
      rw [Nat.choose_two_right]
      refine Nat.cast_div_le.trans ?_
      have : ((n*(n-1) : ℕ):ℝ) ≤ (n:ℝ)*(n+1) := by exact_mod_cast Nat.mul_le_mul_left n (by omega : n-1 ≤ n+1)
      push_cast at this ⊢
      linarith
    have ex := exponent s d k δ g e r 0 (by positivity) (by exact_mod_cast hd) (by positivity)
      (by exact_mod_cast hκs) (by positivity) (by exact_mod_cast (by omega : δ ≤ k))
      (by exact_mod_cast a6) (by positivity) (by positivity) (by exact_mod_cast e1)
      (by exact_mod_cast e2) (by positivity) (by exact_mod_cast (by omega : d ≤ k + r))
    calc ∑ U ∈ L ((A, T), Δ₂, Δ₁), bwt σ U
        ≤ ((2:ℝ)^κ) ^ (g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2)) * 2 ^ (g+δ+δ) * (2:ℝ)^x := hsub.trans hM
      _ = (2:ℝ)^(κ*((g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2) : ℕ):ℝ) + ((g+δ+δ : ℕ):ℝ) + x) := by
          rw [pow_two, ← Real.rpow_natCast 2 (g+δ+δ), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have c1 := ch g
          have c2 := ch δ
          have c3 : ((g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2) : ℕ):ℝ) ≤
              (g:ℝ)*(g+1)/2 + δ*(g+e) + δ*(δ+1) := by push_cast; linarith
          have c4 : ((g+δ+δ : ℕ):ℝ) ≤ s := by exact_mod_cast (by omega : g+δ+δ ≤ s)
          have c5 := mul_le_mul_of_nonneg_left (add_le_add_left c3 (((k:ℝ)-δ) * (s-k+d) / 2)) κ0
          have c6 := mul_le_mul_of_nonneg_left ex κ0
          simp only [x]
          linarith
  have w0 : ∀ l U, 0 ≤ if U ∈ L l then bwt σ U else 0 := fun l U => by
    split
    · exact b0 U
    · exact le_rfl
  calc ∑ U ∈ F, bwt σ U ≤ ∑ U ∈ F, ∑ l : I, if U ∈ L l then bwt σ U else 0 := by
        refine sum_le_sum fun U hU => ?_
        obtain ⟨l, hl⟩ := cover U hU
        refine le_trans ?_ (single_le_sum (fun l _ => w0 l U) (mem_univ l))
        rw [ite_eq_left hl]
    _ = ∑ l : I, ∑ U ∈ L l, bwt σ U := by
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext U
        rw [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
    _ ≤ ∑ _l : I, (2:ℝ) ^ (κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + E + (κ+1)*s) := sum_le_sum fun l _ => each l
    _ = (2:ℝ) ^ (4*(s:ℝ)) * (2:ℝ) ^ (κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + E + (κ+1)*s) := by
        have : Fintype.card I = 2 ^ (4*s) := by
          simp only [I, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]; ring
        rw [sum_const, card_univ, this, nsmul_eq_mul]
        congr 1
        push_cast
        rw [← Real.rpow_natCast]; push_cast; rfl
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring

/-- The total weight of the pivots with prescribed names, against `s²/2 - ds/4 + rs/2` positions. -/
def NamedMass (s : ℕ) (κ : ℝ) (σ : Sym2 (Fin s) → Bool → ℝ) (Q : ℝ) : Prop :=
  ∀ (d r : ℕ), 2*d ≤ s → ∀ (m₁ m₂ : ℕ) (H₁ : Matrix (Fin m₁) (Fin s) ℤ)
      (H₂ : Matrix (Fin m₂) (Fin s) ℤ), (∀ i j, |H₁ i j| ≤ s) → (∀ i j, |H₂ i j| ≤ s) →
      ∀ (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℚ), Λ₁.rank = d → Λ₂.rank = d →
      LinearMap.range Λ₁.mulVecLin = LinearMap.ker (H₁.map (Int.cast : ℤ → ℚ)).mulVecLin →
      LinearMap.range Λ₂.mulVecLin = LinearMap.ker (H₂.map (Int.cast : ℤ → ℚ)).mulVecLin →
      (∑ U ∈ (univ : Finset (Fin s → Fin s → Bool)).filter (fun U =>
        (∀ i j, U i j = U j i) ∧ IsUnit (entries ℚ U).det ∧
          (Λ₁ᵀ * (entries ℚ U)⁻¹ * Λ₂).rank ≤ r), bwt σ U) ≤
        (2:ℝ)^(κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + Q)

theorem named_mass (h : Regime β B s) (κ0 : 0 ≤ κ) {σ : Sym2 (Fin s) → Bool → ℝ}
    (hσ : IsSym ((2:ℝ)^κ) σ) :
    NamedMass s κ σ ((costC β B κ + κ + 5) * ((s:ℝ)^2/scaleT s)) := by
  intro d r hd m₁ m₂ H₁ H₂ hH₁ hH₂ Λ₁ Λ₂ r₁ r₂ k₁ k₂
  have s1 := h.hs
  have rebase : ∀ {m : ℕ} (H : Matrix (Fin m) (Fin s) ℤ), (∀ i j, |H i j| ≤ s) →
      ∀ (Λ : Matrix (Fin s) (Fin d) ℚ), Λ.rank = d →
      LinearMap.range Λ.mulVecLin = LinearMap.ker (H.map (Int.cast : ℤ → ℚ)).mulVecLin →
      ∃ (Λ' G : Matrix (Fin s) (Fin d) ℚ) (_ : Λ'.rank = d) (_ : Tame (s+2) (2*s) Λ')
        (G : Matrix (Fin d) (Fin d) ℚ), Λ' = Λ * G := by
    intro m H hH Λ hr hk
    set h := H.map (Int.cast : ℤ → ℚ) with hh
    have dim : h.rank + d = s := by
      have := LinearMap.finrank_range_add_finrank_ker h.mulVecLin
      rw [← hk, Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, hr,
        Module.finrank_fin_fun] at this
      exact this
    have h0 : h * Λ = 0 := by
      ext i j
      have h1 : Λ.mulVec (Pi.single j 1) ∈ LinearMap.ker h.mulVecLin := by
        rw [← hk]; exact ⟨_, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h1
      exact congrFun h1 i
    obtain ⟨Λ', a1, a2, a3⟩ := tame_basis (B := s+2) (by omega) h
      (fun i j => ⟨H i j, rfl, (hH i j).trans (by push_cast; omega)⟩) dim
    obtain ⟨G, hG⟩ := basis_change h dim Λ' Λ a2 h0 hr
    exact ⟨Λ', Λ', a1, a3, G, hG⟩
  obtain ⟨Λ₁', -, a₁, t₁, G₁, e₁⟩ := rebase H₁ hH₁ Λ₁ r₁ k₁
  obtain ⟨Λ₂', -, a₂, t₂, G₂, e₂⟩ := rebase H₂ hH₂ Λ₂ r₂ k₂
  have main := bordered_mass (K := ℚ) s1 κ0 hσ Λ₁' Λ₂' a₁ a₂ hd r (costC β B κ * ((s:ℝ)^2/scaleT s)) (by
    intro A T Δ₂ Δ₁ k δ h2 h1 c2 c1 hT hκ hk U _ P p1 p2
    have hu : IntB (s+2) (entries ℚ U) := IntB.bool (by omega) fun i j => U i j = true
    refine (tuple_bits h κ0 hd (entries ℚ U) hu Λ₁' Λ₂' t₁ t₂ A T Δ₂ Δ₁ h2 h1 P p1 p2
      (fun c => rowGrid σ (kept A T Δ₂ Δ₁) c) (fun c hc => hσ.row fun hc' => ?_)).trans ?_
    · rw [kept, mem_union] at hc'
      rcases hc' with hi | hi <;> exact (mem_sdiff.1 hi).2 (mem_union_left _ hc)
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hdis : Disjoint T Δ₁ := Finset.disjoint_left.2 fun i hi hi' =>
      (Finset.mem_sdiff.1 (h1 hi')).2 hi
    have cc : Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) + k = s + d := by
      have := Finset.card_add_card_compl (T ∪ Δ₁)
      rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at this
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
    have cc' : (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) = s - k + d := by
      have : (Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) : ℝ) + k = s + d := by exact_mod_cast cc
      linarith
    have cT : (T.card : ℝ) = k - δ := by
      have : (T.card : ℝ) + δ = k := by exact_mod_cast hT
      linarith
    rw [cc', cT])
  refine le_trans ?_ (main.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
  · refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => hσ.bwt_nonneg U
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hU
    refine mem_filter.2 ⟨mem_univ _, h1, (bordered_rank _ h2 _ _).trans (Nat.add_le_add_left ?_ _)⟩
    have e : Λ₁'ᵀ * (entries ℚ U)⁻¹ * Λ₂' = G₁ᵀ * (Λ₁ᵀ * (entries ℚ U)⁻¹ * Λ₂) * G₂ := by
      rw [e₁, e₂, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans h3
  · have q1 := h.one_le_quot
    have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    have e : (s:ℝ)^2/scaleT s = s*((s:ℝ)/scaleT s) := by ring
    have : (κ+5)*(s:ℝ) ≤ (κ+5)*((s:ℝ)^2/scaleT s) := by
      rw [e]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right s0 q1) (by positivity)
    linarith

end FiniteMath.SymmWeight
