module

public import Review.SymmNameFlatsProof.Main
public import Review.SymmNameImplicationsProof.Perp

@[expose] public section

/-! # Implications between the forms of the naming statement -/

noncomputable section
namespace FiniteMath.SymmName
open Module

variable {K : Type} [Field K] {t : ℕ}

/-- What inner naming asks of a catalogue, at `ε` and dimension `t`: every nonempty
`P ⊆ {0,1}^t` has a name `S` with `dim S ≥ log₂ |P| - ε t` and `dim S - dim (S ∩ dir P) ≤ ε t`. -/
def InnerNames (ε : ℝ) (𝒮 : Finset (Submodule K (Fin t → K))) : Prop :=
  ∀ P : Set (Fin t → K), P.Nonempty → (∀ x ∈ P, ∀ i, x i = 0 ∨ x i = 1) →
    ∃ S ∈ 𝒮, Real.logb 2 P.ncard - ε * t ≤ finrank K S ∧
      (finrank K S : ℝ) - finrank K (S ⊓ vectorSpan K P : Submodule K (Fin t → K)) ≤ ε * t

/-- What trade naming asks of a catalogue, at `ε` and dimension `t`. -/
def TradeNames (ε : ℝ) (𝒮 : Finset (Submodule K (Fin t → K))) : Prop :=
  ∀ (X Y : Set (Fin t → K)) (σ : ℝ), X.Nonempty → Y.Nonempty →
    (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) → (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
    (2:ℝ) ^ σ ≤ X.ncard → (2:ℝ) ^ σ ≤ Y.ncard →
    ∃ S₁ ∈ 𝒮, ∃ S₂ ∈ 𝒮, σ - ε * t ≤ min (finrank K S₁ : ℝ) (finrank K S₂) -
      2 * (((finrank K S₁ : ℝ) - finrank K (S₁ ⊓ vectorSpan K X : Submodule K (Fin t → K))) +
        ((finrank K S₂ : ℝ) - finrank K (S₂ ⊓ vectorSpan K Y : Submodule K (Fin t → K))))

/-- A property of catalogues holds for catalogues of logarithmic size at most `ε t²` in every
large dimension `t`. -/
def Eventually (ε : ℝ) (N : ∀ t : ℕ, Finset (Submodule K (Fin t → K)) → Prop) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ 𝒮 : Finset (Submodule K (Fin t → K)),
    Real.logb 2 𝒮.card ≤ ε * (t:ℝ)^2 ∧ N t 𝒮

/-- Definition 10.3, inner naming over `K`. -/
def InnerNaming (K : Type) [Field K] : Prop :=
  ∀ ε : ℝ, 0 < ε → Eventually (K := K) ε fun _ => InnerNames ε

/-- Definition 10.4, trade naming over `K`. -/
def TradeNaming (K : Type) [Field K] : Prop :=
  ∀ ε : ℝ, 0 < ε → Eventually (K := K) ε fun _ => TradeNames ε

/-- The conclusion of Conjecture 10.5 for one flat `W`. The fixed encoding is a partial decoding
map from bit strings to integer vectors. The space `S₁^⊥` for the dot product is `Σ + Λ`, where `Σ`
is spanned by integer vectors with descriptions of at most `ε t` bits and `dim Λ ≤ ε t`. -/
def OrderFreeName (dec : List Bool → Option (Fin t → ℤ)) (ε : ℝ)
    (W : AffineSubspace ℚ (Fin t → ℚ)) : Prop :=
  ∃ S₁ ≤ W.direction, (dim W : ℝ) - finrank ℚ S₁ ≤ deficiency W + ε * t ∧
    ∃ (A : Set (Fin t → ℤ)) (Λ : Submodule ℚ (Fin t → ℚ)),
      (∀ v ∈ A, ∃ b : List Bool, (b.length : ℝ) ≤ ε * t ∧ dec b = some v) ∧
      (finrank ℚ Λ : ℝ) ≤ ε * t ∧
      ∀ h : Fin t → ℚ, (∀ v ∈ S₁, h ⬝ᵥ v = 0) ↔
        h ∈ Submodule.span ℚ ((fun (v : Fin t → ℤ) (i : Fin t) => (v i : ℚ)) '' A) ⊔ Λ

/-- Conjecture 10.5 at fixed `ε` and `γ`, for a given encoding. -/
def OrderFreeAt (dec : ∀ t : ℕ, List Bool → Option (Fin t → ℤ)) (ε γ : ℝ) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ W : AffineSubspace ℚ (Fin t → ℚ), Closed W → γ * t ≤ rate W →
    OrderFreeName (dec t) ε W

theorem inner_trade {ε : ℝ} {𝒮 : Finset (Submodule K (Fin t → K))} (h : InnerNames ε 𝒮) :
    TradeNames (5 * ε) 𝒮 := by
  intro X Y σ hX hY hXc hYc hXs hYs
  obtain ⟨S₁, h1, a1, b1⟩ := h X hX hXc
  obtain ⟨S₂, h2, a2, b2⟩ := h Y hY hYc
  have fin : ∀ Z : Set (Fin t → K), (∀ x ∈ Z, ∀ i, x i = 0 ∨ x i = 1) → Z.Nonempty →
      (2:ℝ) ^ σ ≤ Z.ncard → σ ≤ Real.logb 2 Z.ncard := by
    intro Z hZ hn hs
    have : 0 < Z.ncard := (Set.ncard_pos (isCube_finite.subset hZ)).2 hn
    rwa [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast this)]
  have c1 := fin X hXc hX hXs
  have c2 := fin Y hYc hY hYs
  refine ⟨S₁, h1, S₂, h2, ?_⟩
  have : σ - ε * t ≤ min (finrank K S₁ : ℝ) (finrank K S₂) := le_min (by linarith) (by linarith)
  linarith

theorem trade_single {ε : ℝ} {𝒮 : Finset (Submodule K (Fin t → K))} (h : TradeNames ε 𝒮)
    (W : AffineSubspace K (Fin t → K)) (hW : Closed W) :
    ∃ S ∈ 𝒮, cost S W ≤ deficiency W + ε * t := by
  have hp : (0:ℝ) < (cubeSet W).ncard := by exact_mod_cast ncard_pos hW
  have hs : (2:ℝ) ^ rate W ≤ (cubeSet W).ncard := by
    unfold rate; rw [Real.rpow_logb (by norm_num) (by norm_num) hp]
  obtain ⟨S₁, h1, S₂, h2, h3⟩ := h (cubeSet W) (cubeSet W) (rate W) hW.1 hW.1
    (fun _ hx => hx.2) (fun _ hx => hx.2) hs hs
  have hd : vectorSpan K (cubeSet W) = W.direction := by
    rw [← direction_affineSpan, hW.2]
  rw [hd] at h3
  have m1 := min_le_left (finrank K S₁ : ℝ) (finrank K S₂)
  have m2 := min_le_right (finrank K S₁ : ℝ) (finrank K S₂)
  rcases le_total (excess S₁ W) (excess S₂ W) with h4 | h4
  · refine ⟨S₁, h1, ?_⟩
    unfold cost loss deficiency
    unfold excess at *
    linarith
  · refine ⟨S₂, h2, ?_⟩
    unfold cost loss deficiency
    unfold excess at *
    linarith

/-- Bit strings of length at most `m`. -/
abbrev Code (m : ℕ) : Type := Σ k : Fin (m+1), (Fin k → Bool)

theorem card_code (m : ℕ) : Fintype.card (Option (Code m)) = 2 ^ (m+1) := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2^k)]
  generalize m+1 = n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem span_tuple {C : Type} (g : Option C → Fin t → ℚ) (hg : g none = 0) (B : Set (Option C)) :
    ∃ f : Fin t → Option C, Submodule.span ℚ (Set.range (g ∘ f)) = Submodule.span ℚ (g '' B) := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℚ (fun b : B => g b)
  have : Finite κ := hli.finite
  let := Fintype.ofFinite κ
  have hc : Fintype.card κ ≤ t := by simpa using hli.fintype_card_le_finrank
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin t) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let f : Fin t → Option C := fun i => if h : ∃ k, e k = i then (a h.choose : Option C) else none
  have hf : ∀ k, f (e k) = a k := by
    intro k
    have h : ∃ k', e k' = e k := ⟨k, rfl⟩
    simp only [f, dif_pos h, e.injective h.choose_spec]
  refine ⟨f, ?_⟩
  have e1 : Submodule.span ℚ (g '' B) = Submodule.span ℚ (Set.range ((fun b : B => g b) ∘ a)) := by
    rw [hsp]; congr 1; ext x; simp
  rw [e1]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      exact Submodule.subset_span ⟨k, by simp [hf]⟩
    · simp [f, dif_neg h, hg]
  · refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨e k, by simp [hf]⟩

theorem orderFree_inner (dec : List Bool → Option (Fin t → ℤ)) {ε : ℝ} (hε : 0 < ε)
    (ht : 1 ≤ t) (ht2 : 2 ≤ ε * t)
    (h : ∀ W : AffineSubspace ℚ (Fin t → ℚ), Closed W → ε * t ≤ rate W → OrderFreeName dec ε W) :
    ∃ 𝒮 : Finset (Submodule ℚ (Fin t → ℚ)),
      Real.logb 2 𝒮.card ≤ 2 * ε * (t:ℝ)^2 ∧ InnerNames (2 * ε) 𝒮 := by
  classical
  set m := ⌊ε * t⌋₊ with hm
  have hm' : (m : ℝ) ≤ ε * t := Nat.floor_le (by positivity)
  let g : Option (Code m) → Fin t → ℚ := fun c => match c with
    | none => 0
    | some c => match dec (List.ofFn c.2) with
      | none => 0
      | some v => fun i => (v i : ℚ)
  let F : (Fin t → Option (Code m)) → Submodule ℚ (Fin t → ℚ) :=
    fun f => perp (Submodule.span ℚ (Set.range (g ∘ f)))
  refine ⟨insert ⊥ (Finset.univ.image F), ?_, ?_⟩
  · have h1 : (insert ⊥ (Finset.univ.image F)).card ≤ (2^(m+1))^t + 1 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans ?_) 1)
      rw [Finset.card_univ, Fintype.card_fun, card_code, Fintype.card_fin]
    have h2 : (insert ⊥ (Finset.univ.image F)).card ≤ 2^((m+1)*t+1) := by
      refine h1.trans ?_
      rw [← pow_mul, pow_succ 2 ((m+1)*t)]
      have : 0 < 2^((m+1)*t) := by positivity
      omega
    have h3 : (0:ℝ) < (insert ⊥ (Finset.univ.image F)).card := by
      exact_mod_cast Finset.card_pos.2 (Finset.insert_nonempty _ _)
    have h4 : Real.logb 2 (insert ⊥ (Finset.univ.image F)).card ≤ ((m+1)*t+1 : ℕ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) h3, Real.rpow_natCast]
      exact_mod_cast h2
    refine h4.trans ?_
    push_cast
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  · intro P hP hPc
    have hpos : (0:ℝ) < P.ncard := by
      exact_mod_cast (Set.ncard_pos (isCube_finite.subset hPc)).2 hP
    have ht0 : (0:ℝ) ≤ ε * t := by positivity
    obtain ⟨hcl, hsub⟩ := closed_span P hP hPc
    have hrate : Real.logb 2 P.ncard ≤ rate (affineSpan ℚ P) :=
      Real.logb_le_logb_of_le (by norm_num) hpos
        (by exact_mod_cast Set.ncard_le_ncard hsub (cubeSet_finite _))
    by_cases hsmall : Real.logb 2 P.ncard < ε * t
    · refine ⟨⊥, Finset.mem_insert_self _ _, ?_, ?_⟩
      · simp only [finrank_bot, Nat.cast_zero]; linarith
      · simp; linarith
    obtain ⟨S₁, hS1, hr, A, Λ, hA, hΛ, hperp⟩ := h (affineSpan ℚ P) hcl
      ((not_lt.1 hsmall).trans hrate)
    let B : Set (Option (Code m)) := {c | ∃ b : Code m, c = some b ∧ ∃ v ∈ A, dec (List.ofFn b.2) = some v}
    obtain ⟨f, hf⟩ := span_tuple g rfl B
    have hB : g '' B = (fun (v : Fin t → ℤ) (i : Fin t) => (v i : ℚ)) '' A := by
      ext x
      constructor
      · rintro ⟨_, ⟨b, rfl, v, hv, hb⟩, rfl⟩
        exact ⟨v, hv, by simp only [g, hb]⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨b, hb, hd⟩ := hA v hv
        have hbm : b.length ≤ m := Nat.le_floor hb
        refine ⟨some ⟨⟨b.length, by omega⟩, b.get⟩, ⟨_, rfl, v, hv, ?_⟩, ?_⟩
        · simpa using hd
        · have : dec (List.ofFn b.get) = some v := by simpa using hd
          simp only [g, this]
    rw [hB] at hf
    set Sg := Submodule.span ℚ ((fun (v : Fin t → ℤ) (i : Fin t) => (v i : ℚ)) '' A) with hSg
    have hF : F f = perp Sg := by simp only [F, hf]
    have hS1p : perp S₁ = Sg ⊔ Λ := by
      ext x; rw [mem_perp, hperp]
    refine ⟨F f, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ f)), ?_, ?_⟩
    all_goals
      rw [hF]
      have d1 := finrank_perp S₁
      have d2 := finrank_perp Sg
      have d3 : finrank ℚ (Sg ⊔ Λ : Submodule ℚ (Fin t → ℚ)) ≤ finrank ℚ Sg + finrank ℚ Λ :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      rw [hS1p] at d1
      have hle : S₁ ≤ perp Sg := by
        rw [← perp_perp S₁, hS1p]; exact perp_anti le_sup_left
      have d4 : (finrank ℚ (perp Sg) : ℝ) ≤ finrank ℚ S₁ + finrank ℚ Λ := by
        exact_mod_cast (by omega : finrank ℚ (perp Sg) ≤ finrank ℚ S₁ + finrank ℚ Λ)
    · have d5 : (finrank ℚ S₁ : ℝ) ≤ finrank ℚ (perp Sg) := by exact_mod_cast Submodule.finrank_mono hle
      unfold deficiency at hr
      linarith
    · have d6 : (finrank ℚ S₁ : ℝ) ≤
          finrank ℚ (perp Sg ⊓ vectorSpan ℚ P : Submodule ℚ (Fin t → ℚ)) := by
        rw [← direction_affineSpan]
        exact_mod_cast Submodule.finrank_mono (le_inf hle hS1)
      linarith

theorem orderFreeAt_inner (dec : ∀ t : ℕ, List Bool → Option (Fin t → ℤ)) (ε : ℝ) (hε : 0 < ε)
    (h : OrderFreeAt dec ε ε) :
    Eventually (K := ℚ) (2 * ε) fun _ => InnerNames (2 * ε) := by
  obtain ⟨t₀, h₀⟩ := h
  refine ⟨max t₀ (max 1 ⌈2/ε⌉₊), fun t ht => ?_⟩
  have h1 : t₀ ≤ t := (le_max_left _ _).trans ht
  have h2 : 1 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have h3 : ⌈2/ε⌉₊ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have h4 := Nat.ceil_le.1 h3
  rw [div_le_iff₀ hε] at h4
  exact orderFree_inner (dec t) hε h2 (by linarith) (h₀ t h1)

theorem orderFree_naming (dec : ∀ t : ℕ, List Bool → Option (Fin t → ℤ))
    (h : ∀ ε γ : ℝ, 0 < ε → 0 < γ → OrderFreeAt dec ε γ) : InnerNaming ℚ := by
  intro ε hε
  have := orderFreeAt_inner dec (ε/2) (by positivity) (h _ _ (by positivity) (by positivity))
  rwa [mul_div_cancel₀ ε two_ne_zero] at this

theorem inner_trade_naming (h : InnerNaming K) : TradeNaming K := by
  intro ε hε
  obtain ⟨t₀, h₀⟩ := h (ε/5) (by positivity)
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨𝒮, h1, h2⟩ := h₀ t ht
  refine ⟨𝒮, h1.trans ?_, ?_⟩
  · have : (0:ℝ) ≤ (t:ℝ)^2 := by positivity
    nlinarith
  · have := inner_trade h2
    rwa [mul_div_cancel₀ ε (by norm_num : (5:ℝ) ≠ 0)] at this

end FiniteMath.SymmName
