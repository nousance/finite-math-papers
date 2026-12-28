module

public import Review.SymmNameSharpProof.Flat
public import Review.SymmNameImplicationsProof.Main
public import Review.SymmCatalogueProof.Theorem

@[expose] public section

/-! # The coefficient of deficiency is sharp -/

noncomputable section
namespace FiniteMath.SymmName
open Module Finset
open scoped Classical

variable {m : ℕ}

/-- `W` is the flat of all pairs `(x, x+v)` with `v` in the span of the sign draws. -/
def IsFlat {k : ℕ} (ω : Fin k → Fin m → Bool) (W : AffineSubspace ℚ (Fin (m+m) → ℚ)) : Prop :=
  ∀ p, p ∈ W ↔ (fun i => p (Fin.natAdd m i) - p (Fin.castAdd m i)) ∈
    Submodule.span ℚ (Set.range fun j => signs (ω j))

theorem isFlat_cost {k : ℕ} (ω : Fin k → Fin m → Bool) (W : AffineSubspace ℚ (Fin (m+m) → ℚ))
    (hW : IsFlat ω W) (S : Submodule ℚ (Fin (m+m) → ℚ)) :
    (k:ℝ) + 3 * finrank ℚ (S.map (diffMap m)) - 4 * (dependent (S.map (diffMap m)) ω).card ≤
      cost S W := by
  set V := Submodule.span ℚ (Set.range fun j => signs (ω j))
  have h1 := cost_lower V W (direction_eq V W hW) S
  have h2 := dependent_count (S.map (diffMap m)) ω
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (S.map (diffMap m)) V
  have h4 : finrank ℚ V ≤ k := (finrank_range_le_card _).trans (by simp)
  have e2 : (finrank ℚ (S.map (diffMap m)) : ℝ) + k ≤
      finrank ℚ (S.map (diffMap m) ⊔ V : Submodule ℚ (Fin m → ℚ)) +
        (dependent (S.map (diffMap m)) ω).card := by exact_mod_cast h2
  have e3 : (finrank ℚ (S.map (diffMap m) ⊔ V : Submodule ℚ (Fin m → ℚ)) : ℝ) +
      finrank ℚ (S.map (diffMap m) ⊓ V : Submodule ℚ (Fin m → ℚ)) =
      finrank ℚ (S.map (diffMap m)) + finrank ℚ V := by exact_mod_cast h3
  have e4 : (finrank ℚ V : ℝ) ≤ k := by exact_mod_cast h4
  linarith

theorem bad_one (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : 4*k ≤ m) (A : Submodule ℚ (Fin m → ℚ)) :
    ((univ.filter fun ω : Fin k → Fin m → Bool =>
      3 * (finrank ℚ A : ℝ) + δ * m < 4 * (dependent A ω).card).card : ℝ) ≤
      2^(m*k) * (2:ℝ) ^ ((m:ℝ)/4 - δ*(m:ℝ)^2/12) := by
  set B := univ.filter fun ω : Fin k → Fin m → Bool =>
      3 * (finrank ℚ A : ℝ) + δ * m < 4 * (dependent A ω).card with hB
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  rcases Finset.eq_empty_or_nonempty B with h0 | ⟨ω₀, hω₀⟩
  · rw [h0]; simp; positivity
  have h1 := (Finset.mem_filter.1 hω₀).2
  have h2 : (dependent A ω₀).card ≤ k := by simpa using Finset.card_le_univ (dependent A ω₀)
  have h2' : ((dependent A ω₀).card : ℝ) ≤ k := by exact_mod_cast h2
  have hk' : 4*(k:ℝ) ≤ m := by exact_mod_cast hk
  have hP : 3*(finrank ℚ A) ≤ 4*k := by
    have : 3*(finrank ℚ A : ℝ) ≤ 4*k := by nlinarith [mul_nonneg hδ.le hm0]
    exact_mod_cast this
  let G := ⌈δ*m/4⌉₊
  have h3 := many_dependent (k := k) A G (by omega)
  have hsub : B ⊆ univ.filter fun ω : Fin k → Fin m → Bool => G ≤ (dependent A ω).card := by
    intro ω hω
    have h4 := (Finset.mem_filter.1 hω).2
    refine Finset.mem_filter.2 ⟨mem_univ _, Nat.ceil_le.2 ?_⟩
    have : (0:ℝ) ≤ finrank ℚ A := Nat.cast_nonneg _
    linarith
  have h4 := (Nat.mul_le_mul_right (2 ^ ((m - (finrank ℚ A + k)) * G)) (Finset.card_le_card hsub)).trans h3
  have h5 : (B.card : ℝ) * 2 ^ ((m - (finrank ℚ A + k)) * G) ≤ 2^k * 2^(m*k) := by exact_mod_cast h4
  have hG : δ*m/4 ≤ (G:ℝ) := Nat.le_ceil _
  have hMP : (m:ℝ)/3 ≤ ((m - (finrank ℚ A + k) : ℕ) : ℝ) := by
    have : m ≤ 3*(m - (finrank ℚ A + k)) := by omega
    have : (m:ℝ) ≤ 3*((m - (finrank ℚ A + k) : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h6 : δ*(m:ℝ)^2/12 ≤ (((m - (finrank ℚ A + k)) * G : ℕ) : ℝ) := by
    push_cast
    calc δ*(m:ℝ)^2/12 = (m:ℝ)/3 * (δ*m/4) := by ring
      _ ≤ _ := mul_le_mul hMP hG (by positivity) (Nat.cast_nonneg _)
  have h7 : (2:ℝ)^(δ*(m:ℝ)^2/12) ≤ 2 ^ ((m - (finrank ℚ A + k)) * G) := by
    rw [← Real.rpow_natCast 2 ((m - (finrank ℚ A + k)) * G)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h6
  have h8 : (2:ℝ)^k ≤ (2:ℝ)^((m:ℝ)/4) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hp : (0:ℝ) < 2^(δ*(m:ℝ)^2/12) := by positivity
  rw [Real.rpow_sub (by norm_num), ← mul_div_assoc, le_div_iff₀ hp]
  calc _ ≤ (B.card : ℝ) * 2 ^ ((m - (finrank ℚ A + k)) * G) :=
        mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
    _ ≤ 2^k * 2^(m*k) := h5
    _ ≤ (2:ℝ)^((m:ℝ)/4) * 2^(m*k) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = _ := mul_comm _ _

/-- The good event for the draws and the catalogue. -/
def GoodCost (δ : ℝ) {k : ℕ} (𝒮 : Finset (Submodule ℚ (Fin (m+m) → ℚ)))
    (ω : Fin k → Fin m → Bool) : Prop :=
  ∀ W : AffineSubspace ℚ (Fin (m+m) → ℚ), IsFlat ω W →
    Closed W ∧ deficiency W ≤ k ∧ ∀ S ∈ 𝒮, (k:ℝ) - δ*m ≤ cost S W

theorem cost_all (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1/4) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ 𝒮 : Finset (Submodule ℚ (Fin (m+m) → ℚ)),
      Real.logb 2 𝒮.card ≤ η * (m:ℝ)^2 →
      ((univ.filter fun ω : Fin ⌊ε*m⌋₊ → Fin m → Bool => ¬ GoodCost δ 𝒮 ω).card : ℝ) ≤
        δ * 2^(m*⌊ε*m⌋₊) := by
  refine ⟨δ/24, by positivity, max ⌈12/δ⌉₊ ⌈-4*Real.logb 2 δ⌉₊, fun m hm 𝒮 h𝒮 => ?_⟩
  have hm1 : 12/δ ≤ m := Nat.ceil_le.1 ((le_max_left _ _).trans hm)
  have hm2 : -4*Real.logb 2 δ ≤ m := Nat.ceil_le.1 ((le_max_right _ _).trans hm)
  rw [div_le_iff₀ hδ] at hm1
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  set k := ⌊ε*m⌋₊ with hk
  have hk4 : 4*k ≤ m := by
    have h1 : (k:ℝ) ≤ ε*m := Nat.floor_le (by positivity)
    have : 4*(k:ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hsub : (univ.filter fun ω : Fin k → Fin m → Bool => ¬ GoodCost δ 𝒮 ω) ⊆
      𝒮.biUnion fun S => univ.filter fun ω : Fin k → Fin m → Bool =>
        3 * (finrank ℚ (S.map (diffMap m)) : ℝ) + δ * m < 4 * (dependent (S.map (diffMap m)) ω).card := by
    intro ω hω
    have h1 := (Finset.mem_filter.1 hω).2
    by_contra h2
    refine h1 fun W hW => ⟨flat_closed ω W hW, (flat_deficiency _ W hW).trans ?_, fun S hS => ?_⟩
    · exact_mod_cast (finrank_range_le_card _).trans (by simp)
    · have h3 := isFlat_cost ω W hW S
      have h4 : ¬ 3 * (finrank ℚ (S.map (diffMap m)) : ℝ) + δ * m <
          4 * (dependent (S.map (diffMap m)) ω).card := fun h =>
        h2 (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_filter.2 ⟨mem_univ _, h⟩⟩)
      linarith [not_lt.1 h4]
  have hS : (𝒮.card : ℝ) ≤ (2:ℝ)^(δ/24*(m:ℝ)^2) := by
    rcases Nat.eq_zero_or_pos 𝒮.card with h | h
    · rw [h, Nat.cast_zero]; positivity
    · exact (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast h)).1 h𝒮
  have hexp : δ/24*(m:ℝ)^2 + ((m:ℝ)/4 - δ*(m:ℝ)^2/12) ≤ Real.logb 2 δ := by
    nlinarith [mul_le_mul_of_nonneg_right hm1 hm0]
  calc _ ≤ ((𝒮.biUnion fun S => univ.filter fun ω : Fin k → Fin m → Bool =>
        3 * (finrank ℚ (S.map (diffMap m)) : ℝ) + δ * m <
          4 * (dependent (S.map (diffMap m)) ω).card).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ S ∈ 𝒮, ((univ.filter fun ω : Fin k → Fin m → Bool =>
        3 * (finrank ℚ (S.map (diffMap m)) : ℝ) + δ * m <
          4 * (dependent (S.map (diffMap m)) ω).card).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ 𝒮, 2^(m*k) * (2:ℝ) ^ ((m:ℝ)/4 - δ*(m:ℝ)^2/12) :=
        Finset.sum_le_sum fun S _ => bad_one δ hδ k hk4 _
    _ = 𝒮.card * (2^(m*k) * (2:ℝ) ^ ((m:ℝ)/4 - δ*(m:ℝ)^2/12)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^(δ/24*(m:ℝ)^2) * (2^(m*k) * (2:ℝ) ^ ((m:ℝ)/4 - δ*(m:ℝ)^2/12)) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
    _ = (2:ℝ)^(δ/24*(m:ℝ)^2 + ((m:ℝ)/4 - δ*(m:ℝ)^2/12)) * 2^(m*k) := by
        rw [Real.rpow_add (by norm_num)]; ring
    _ ≤ (2:ℝ)^(Real.logb 2 δ) * 2^(m*k) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
    _ = _ := by rw [Real.rpow_logb (by norm_num) (by norm_num) hδ]

/-- The catalogue of Theorem 10.1 names every set of cube points in the inner sense. -/
theorem inner_of_all {s : ℕ} {𝒞 : Finset (Submodule ℚ (Fin s → ℚ))} {N ε : ℝ}
    (h : SymmCount.NamesAll 𝒞 N (ε*s) (ε*s)) : InnerNames ε 𝒞 := by
  intro P hP hPc
  let P' : Finset (SymmCount.Cube s) := univ.filter fun x => SymmCount.value x ∈ P
  have hval : ∀ x ∈ P, ∃ y : SymmCount.Cube s, SymmCount.value y = x := by
    intro x hx
    refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
    rcases hPc x hx i with h | h <;> simp [SymmCount.value, h]
  have hinj : Function.Injective (SymmCount.value (s := s)) := by
    intro x y hxy
    funext i
    have := congrFun hxy i
    simp only [SymmCount.value] at this
    cases h1 : x i <;> cases h2 : y i <;> simp_all
  have himg : SymmCount.value '' (P' : Set (SymmCount.Cube s)) = P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    · intro hx
      obtain ⟨y, rfl⟩ := hval x hx
      exact ⟨y, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, hx⟩), rfl⟩
  have hcard : P.ncard = P'.card := by
    rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have hdir : vectorSpan ℚ P = SymmCount.diffs P' := by
    unfold SymmCount.diffs
    rw [vectorSpan_def]
    congr 1
    ext v
    rw [Set.mem_vsub]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨x', rfl⟩ := hval x hx
      obtain ⟨y', rfl⟩ := hval y hy
      exact ⟨x', Finset.mem_filter.2 ⟨mem_univ _, hx⟩, y', Finset.mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨_, (Finset.mem_filter.1 hx).2, _, (Finset.mem_filter.1 hy).2, rfl⟩
  have hP' : P'.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    obtain ⟨y, rfl⟩ := hval x hx
    exact ⟨y, Finset.mem_filter.2 ⟨mem_univ _, hx⟩⟩
  obtain ⟨S, hS, h1, h2, -⟩ := h.2.2.2 P' hP'
  refine ⟨S, hS, ?_, ?_⟩
  · rw [hcard]; exact h1
  · rw [hdir]; exact h2

theorem inner_naming (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : SymmCount.FreimanRuzsa p Cf) :
    InnerNaming ℚ := by
  obtain ⟨-, 𝒞, -, h⟩ := SymmCount.naming_theorem p Cf hFR
  intro ε hε
  obtain ⟨s₀, h₀⟩ := h ε hε
  exact ⟨s₀, fun t ht => ⟨𝒞 t, (h₀ t ht).1, inner_of_all (h₀ t ht)⟩⟩

theorem sharp (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : SymmCount.FreimanRuzsa p Cf)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1/4) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ 𝒮 : Finset (Submodule ℚ (Fin (m+m) → ℚ)),
      Real.logb 2 𝒮.card ≤ η * (m:ℝ)^2 →
      ((univ.filter fun ω : Fin ⌊ε*m⌋₊ → Fin m → Bool =>
        ¬ ∀ W : AffineSubspace ℚ (Fin (m+m) → ℚ), IsFlat ω W →
          Closed W ∧ |deficiency W - ⌊ε*m⌋₊| ≤ δ*m ∧
            ∀ S ∈ 𝒮, (⌊ε*m⌋₊:ℝ) - δ*m ≤ cost S W).card : ℝ) ≤ δ * 2^(m*⌊ε*m⌋₊) := by
  obtain ⟨η, hη, m₁, h₁⟩ := cost_all ε hε0 hε (δ/2) (by positivity)
  let ε' := min (η/8) (δ/20)
  have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
  obtain ⟨t₀, h₀⟩ := inner_naming p Cf hFR ε' hε'
  refine ⟨η/2, by positivity, max m₁ (max t₀ ⌈2/η+1⌉₊), fun m hm 𝒮 h𝒮 => ?_⟩
  have hm1 : m₁ ≤ m := (le_max_left _ _).trans hm
  have hm2 : t₀ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm3 : 2/η + 1 ≤ m := Nat.ceil_le.1 (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
  have hη2 : 0 < 2/η := by positivity
  obtain ⟨𝒞, hc1, hc2⟩ := h₀ (m+m) (by omega)
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hcardU : Real.logb 2 (𝒮 ∪ 𝒞).card ≤ η * (m:ℝ)^2 := by
    have a1 : ∀ F : Finset (Submodule ℚ (Fin (m+m) → ℚ)), Real.logb 2 F.card ≤ η/2*(m:ℝ)^2 →
        (F.card : ℝ) ≤ (2:ℝ)^(η/2*(m:ℝ)^2) := by
      intro F hF
      rcases Nat.eq_zero_or_pos F.card with h | h
      · rw [h, Nat.cast_zero]; positivity
      · exact (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast h)).1 hF
    have a2 := a1 𝒮 h𝒮
    have a3 := a1 𝒞 (hc1.trans (by
      push_cast
      have : ε' ≤ η/8 := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (m:ℝ))]))
    have a4 : ((𝒮 ∪ 𝒞).card : ℝ) ≤ (2:ℝ)^(1 + η/2*(m:ℝ)^2) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have : ((𝒮 ∪ 𝒞).card : ℝ) ≤ 𝒮.card + 𝒞.card := by exact_mod_cast Finset.card_union_le _ _
      linarith
    have a5 : 1 + η/2*(m:ℝ)^2 ≤ η*(m:ℝ)^2 := by
      have b1 : 1 ≤ η/2 * m := by
        have := mul_le_mul_of_nonneg_left (show 2/η ≤ m by linarith) (show 0 ≤ η/2 by positivity)
        have e : η/2*(2/η) = 1 := by field_simp
        linarith
      nlinarith
    rcases Nat.eq_zero_or_pos (𝒮 ∪ 𝒞).card with h | h
    · rw [h]; simp; positivity
    · rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast h)]
      exact a4.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) a5)
  have h2 := h₁ m hm1 (𝒮 ∪ 𝒞) hcardU
  refine le_trans ?_ (h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  norm_cast
  refine Finset.card_le_card fun ω hω => Finset.mem_filter.2 ⟨mem_univ _, fun hg => ?_⟩
  refine (Finset.mem_filter.1 hω).2 fun W hW => ?_
  obtain ⟨g1, g2, g3⟩ := hg W hW
  refine ⟨g1, abs_le.2 ⟨?_, by nlinarith⟩, fun S hS => ?_⟩
  · obtain ⟨S, hS, hcS⟩ := trade_single (inner_trade hc2) W g1
    have g4 := g3 S (Finset.mem_union_right _ hS)
    have : ε' ≤ δ/20 := min_le_right _ _
    push_cast at hcS
    nlinarith [mul_le_mul_of_nonneg_right this hm0]
  · have := g3 S (Finset.mem_union_left _ hS)
    nlinarith

theorem no_smaller (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ 𝒮 : Finset (Submodule ℚ (Fin (m+m) → ℚ)),
      Real.logb 2 𝒮.card ≤ η * (m:ℝ)^2 →
      ∃ W : AffineSubspace ℚ (Fin (m+m) → ℚ), Closed W ∧
        ∀ S ∈ 𝒮, c * deficiency W + δ*m ≤ cost S W := by
  have hδ : 0 < (1-c)/32 := by linarith
  obtain ⟨η, hη, m₀, h⟩ := cost_all (1/8) (by norm_num) (by norm_num) ((1-c)/32) hδ
  refine ⟨(1-c)/32, η, hδ, hη, max m₀ 16, fun m hm 𝒮 h𝒮 => ?_⟩
  have h1 := h m ((le_max_left _ _).trans hm) 𝒮 h𝒮
  have hm16 : (16:ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  set k := ⌊1/8*(m:ℝ)⌋₊ with hk
  obtain ⟨ω, hω⟩ : ∃ ω : Fin k → Fin m → Bool, GoodCost ((1-c)/32) 𝒮 ω := by
    by_contra hne
    push Not at hne
    rw [Finset.filter_true_of_mem fun ω _ => hne ω] at h1
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← pow_mul] at h1
    push_cast at h1
    have : (0:ℝ) < 2^(m*k) := by positivity
    nlinarith
  let V := Submodule.span ℚ (Set.range fun j => signs (ω j))
  obtain ⟨g1, g2, g3⟩ := hω (pairs V).toAffineSubspace (fun p => Iff.rfl)
  refine ⟨_, g1, fun S hS => ?_⟩
  have g4 := g3 S hS
  have g5 : 1/8*(m:ℝ) < k + 1 := Nat.lt_floor_add_one _
  have g6 := mul_le_mul_of_nonneg_left g2 hc0
  nlinarith

end FiniteMath.SymmName
