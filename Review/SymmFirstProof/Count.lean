module

public import Review.SymmFirstProof.Affine
public import Review.SymmFirstProof.Reduce
public import Review.SymmCountControlProof.Named

@[expose] public section

/-! # Theorem C.1 and Corollary C.2 without the strict saving, with error `ε s²` -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmFirst
open FiniteMath.SymmCount Finset Matrix
open scoped Classical

/-- The exponent of the families, for `T` words of length `g` under a form of size `b`. -/
theorem family_exponent {ε s T b g l c : ℝ} (hε : 0 < ε) (hT0 : 0 ≤ T) (hT : T ≤ s)
    (hb0 : 0 ≤ b) (hb : b ≤ 3/2*s) (hg : 0 ≤ g) (hgs : g ≤ s) (hl : l ≤ ε*s/2+1) (hc : 0 ≤ c)
    (hε1 : ε ≤ 1) :
    T + T/2*(c + (1+ε/2)*(b+2)) + g*l ≤ T*b/2 + (7/8*ε*s^2 + 4*s + s/2*c) := by
  have s0 : 0 ≤ s := hT0.trans hT
  have h1 : T*b ≤ s*(3/2*s) := by gcongr
  have h2 : g*l ≤ s*(ε*s/2+1) := by
    calc g*l ≤ g*(ε*s/2+1) := by gcongr
      _ ≤ _ := by gcongr
  have h3 : T*c ≤ s*c := by gcongr
  have h4 : ε/4*(T*b) ≤ ε/4*(s*(3/2*s)) := by gcongr
  have h5 : T*ε ≤ s*1 := by gcongr
  nlinarith

theorem bordered_mod (ε : ℝ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (q : ℕ) [Fact q.Prime]
    (hq : (2:ℝ)^(2+4/ε) < q) (C : ℕ) (hFR : FreimanRuzsa q C) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ d : ℕ, 2*d ≤ s → ∀ (r : ℕ)
      (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) (ZMod q)), Λ₁.rank = d → Λ₂.rank = d →
      (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ (bordered (entries (ZMod q) U) Λ₁ Λ₂).rank ≤ s + r).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + ε*(s:ℝ)^2) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  set η : ℝ := (2:ℝ)^(-(4/ε)) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by
    rw [neg_nonpos]; positivity)
  have hηq : 2/(q:ℝ) < η/2 := by
    have e : (2:ℝ)^(2+4/ε) = 4/η := by
      rw [hη, Real.rpow_add two_pos, Real.rpow_neg two_pos.le, div_inv_eq_mul]; norm_num
    rw [e, div_lt_iff₀ η0] at hq
    rw [div_lt_iff₀ q0]; linarith
  set η₂ := (2/(q:ℝ) + η/2)/2 with hη₂
  obtain ⟨C₀, h2⟩ := two_sets C hFR η₂ (ε/2) (by linarith) (by linarith) (by rw [hη₂]; linarith)
    (by rw [hη₂]; linarith)
  have C0 := h2.1
  have lC : 0 ≤ Real.logb 2 C₀ := Real.logb_nonneg one_lt_two C0
  set A := 1 + 4/ε + Real.logb 2 C₀ with hA
  obtain ⟨s₀, s1, hs₀⟩ := eventually_scale 1 ((10 + A/2 + 1/ε)*16/ε) one_pos
  refine ⟨s₀, fun s hs d hd r Λ₁ Λ₂ r₁ r₂ => ?_⟩
  obtain ⟨b1, b2⟩ := hs₀ s hs
  rw [Real.rpow_one] at b1 b2
  have s1' : 1 ≤ s := s1.trans hs
  have s1R : (1:ℝ) ≤ s := by exact_mod_cast s1'
  have ls0 : 0 ≤ Real.logb 2 s := Real.logb_nonneg one_lt_two s1R
  have ls : Real.logb 2 s ≤ Real.logb 2 (s+2) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  set c := A + Real.logb 2 s with hc
  have c0 : 0 ≤ c := by
    have : 0 < 4/ε := by positivity
    rw [hc, hA]; linarith
  set E := 7/8*ε*(s:ℝ)^2 + 4*s + s/2*c with hE
  have hds : 2*(d:ℝ) ≤ s := by exact_mod_cast hd
  have main := bordered_count (K := ZMod q) Λ₁ Λ₂ r₁ r₂ hd r E (by
    intro A T Δ₂ Δ₁ κ δ hΔ₂ hΔ₁ c2 c1 hT hκ hk U _ P p1 p2
    have hdis : Disjoint T Δ₁ := Finset.disjoint_left.2 fun i hi hi' =>
      (Finset.mem_sdiff.1 (hΔ₁ hi')).2 hi
    have cc : Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) + κ = s + d := by
      have := Finset.card_add_card_compl (T ∪ Δ₁)
      rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at this
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
    set b := Fintype.card (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) with hb
    have cb : (b : ℝ) = s - κ + d := by
      have : (b : ℝ) + κ = s + d := by exact_mod_cast cc
      linarith
    have cT : (T.card : ℝ) = κ - δ := by
      have : (T.card : ℝ) + δ = κ := by exact_mod_cast hT
      linarith
    set g := (kept A T Δ₂ Δ₁).card with hg
    have gs : g ≤ s := by omega
    have Ts : T.card ≤ s := by omega
    have cW : Fintype.card (↥(kept A T Δ₂ Δ₁) → Bool) = 2^g := by simp [hg]
    set l : ℕ := ⌊ε*s/2⌋₊ + 1 with hl
    have l1 : (l:ℝ) ≤ ε*s/2 + 1 := by
      rw [hl]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ ε*(s:ℝ)/2)]
    have l2 : 2*(s:ℝ) ≤ 4/ε*l := by
      have := (Nat.lt_floor_add_one (ε*(s:ℝ)/2)).le
      have h3 : 4/ε*(ε*s/2) ≤ 4/ε*l := by
        rw [hl]; push_cast; gcongr
      have h4 : 4/ε*(ε*s/2) = 2*(s:ℝ) := by field_simp; ring
      linarith
    set Z := C₀ * (2:ℝ)^((1+ε/2)*(b+2)) with hZ
    have Z1 : 1 ≤ Z := by
      have h3 : (1:ℝ) ≤ (2:ℝ)^((1+ε/2)*(b+2)) := Real.one_le_rpow one_le_two (by positivity)
      nlinarith
    have key := family_card s1' T
      (fun a b => Fits (entries (ZMod q) U) Λ₁ Λ₂ A T Δ₂ Δ₁ P a.1 b.1 a.2 b.2) η Z η0 η1 Z1 (by
        intro c c' S S' hS hS' h
        refine fits_pair h2 (by linarith) (entries (ZMod q) U) Λ₁ Λ₂ A T Δ₂ Δ₁ hΔ₂ hΔ₁ P p1 c c' S S' hS hS' ?_
        refine lt_of_lt_of_le ?_ h
        have : (0:ℝ) < S.card * S'.card := by
          have := hS.card_pos; have := hS'.card_pos; positivity
        have h3 : η₂ < η/2 := by rw [hη₂]; linarith
        gcongr) l (by
        rw [cW, hη, ← Real.rpow_natCast ((2:ℝ)^(-(4/ε))), ← Real.rpow_mul two_pos.le]
        push_cast
        have e1 : (s:ℝ) < (2:ℝ)^(s:ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
        have e2 : (2:ℝ)^g ≤ (2:ℝ)^(s:ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ one_le_two gs
        calc (s:ℝ)*2^g*(2:ℝ)^(-(4/ε)*l) < (2:ℝ)^(s:ℝ) * (2:ℝ)^(s:ℝ) * (2:ℝ)^(-(4/ε)*l) :=
              mul_lt_mul_of_pos_right (mul_lt_mul e1 e2 (by positivity) (by positivity)) (by positivity)
          _ = (2:ℝ)^((s:ℝ)+s+(-(4/ε)*l)) := by rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) (by rw [cW]; exact Nat.one_le_two_pow)
    refine key.trans ?_
    rw [cW]
    have cexp : 2*(s:ℝ)/η*Z = (2:ℝ)^(c + (1+ε/2)*(b+2)) := by
      rw [hc, hA, hZ, hη, Real.rpow_add two_pos (1 + 4/ε + Real.logb 2 C₀ + Real.logb 2 s),
        Real.rpow_add two_pos (1 + 4/ε + Real.logb 2 C₀), Real.rpow_add two_pos (1 + 4/ε),
        Real.rpow_add two_pos 1, Real.rpow_logb two_pos (by norm_num) (by linarith),
        Real.rpow_logb two_pos (by norm_num) (by linarith), Real.rpow_neg two_pos.le, Real.rpow_one, div_inv_eq_mul]
      ring
    have eg : (((2^g : ℕ) : ℝ))^l = (2:ℝ)^((g:ℝ)*l) := by
      push_cast; rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
    rw [cexp, eg, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((2:ℝ)^_) T.card,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast 2 T.card, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have ex := family_exponent (ε := ε) (s := s) (T := T.card) (b := b) (g := g) (l := l) (c := c) ε0
      (by positivity) (by exact_mod_cast Ts) (by positivity) (by
        rw [cb]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ
        linarith) (by positivity) (by exact_mod_cast gs) l1 c0 ε1
    rw [cb, cT] at ex ⊢
    refine le_trans (le_of_eq ?_) ex
    ring)
  refine main.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  set τ := Real.logb 2 ((s:ℝ)+2) with hτ
  have h3 : τ/2 ≤ ε/16*s + 1/ε := by
    have h4 : 0 ≤ (ε*τ/4 - 1)^2/ε := by positivity
    have h5 : (ε*τ/4 - 1)^2/ε = ε/16*τ^2 - τ/2 + 1/ε := by field_simp; ring
    have h6 : ε/16*τ^2 ≤ ε/16*s := by gcongr
    linarith
  have h7 : 10 + A/2 + 1/ε ≤ ε/16*s := by
    rw [mul_div_assoc] at b1
    have : (10 + A/2 + 1/ε)*(16/ε)*(ε/16) ≤ s*(ε/16) := by gcongr
    have e : (10 + A/2 + 1/ε)*(16/ε)*(ε/16) = 10 + A/2 + 1/ε := by field_simp
    linarith
  have h8 : 9 + c/2 ≤ ε/8*s := by rw [hc]; linarith
  have h9 : (s:ℝ)*(9 + c/2) ≤ s*(ε/8*s) := by gcongr
  rw [hE]; nlinarith

/-- The columns of `Λ` are a basis of the lattice of integer points of `D`. -/
def LatticeBasis {s d : ℕ} (D : Submodule ℚ (Fin s → ℚ)) (Λ : Matrix (Fin s) (Fin d) ℤ) : Prop :=
  (∀ c : Fin d → ℤ, (fun i => ((Λ *ᵥ c) i : ℚ)) ∈ D) ∧
    ∀ z : Fin s → ℤ, (fun i => (z i : ℚ)) ∈ D → ∃! c : Fin d → ℤ, Λ *ᵥ c = z

/-- A saturated lattice basis keeps its rank modulo every prime. -/
theorem lattice_rank {s d : ℕ} {D : Submodule ℚ (Fin s → ℚ)} {Λ : Matrix (Fin s) (Fin d) ℤ}
    (h : LatticeBasis D Λ) (q : ℕ) [Fact q.Prime] : (Λ.map (Int.cast : ℤ → ZMod q)).rank = d := by
  have q0 : (q:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hinj : Function.Injective (Λ.map (Int.cast : ℤ → ZMod q)).mulVec := by
    intro x y hxy
    have h0 : (Λ.map (Int.cast : ℤ → ZMod q)) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub, sub_eq_zero]; exact hxy
    let c : Fin d → ℤ := fun j => ((x - y) j).val
    have hc : ∀ j, ((c j : ℤ) : ZMod q) = (x-y) j := fun j => by
      simp only [c, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 : ∀ i, ((Λ *ᵥ c) i : ZMod q) = 0 := by
      intro i
      have := congrFun h0 i
      rw [Pi.zero_apply] at this
      rw [← this]
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hc, Matrix.map_apply]
    have h2 : ∀ i, ∃ z : ℤ, (Λ *ᵥ c) i = q * z := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 (h1 i)
    choose z hz using h2
    have zD : (fun i => (z i : ℚ)) ∈ D := by
      have h3 := D.smul_mem ((q:ℚ)⁻¹) (h.1 c)
      convert h3 using 1
      funext i
      have q0' : (q:ℚ) ≠ 0 := by exact_mod_cast q0
      rw [Pi.smul_apply, hz, smul_eq_mul]; push_cast; field_simp
    obtain ⟨c', hc', -⟩ := h.2 z zD
    obtain ⟨_, -, uni⟩ := h.2 (Λ *ᵥ c) (h.1 c)
    have e1 : c = (q:ℤ) • c' := by
      refine (uni c rfl).trans (uni ((q:ℤ) • c') ?_).symm
      change Λ *ᵥ ((q:ℤ) • c') = Λ *ᵥ c
      rw [mulVec_smul, hc']
      funext i; rw [Pi.smul_apply, hz, smul_eq_mul]
    rw [← sub_eq_zero]
    funext j
    rw [← hc, e1, Pi.smul_apply, smul_eq_mul]; simp
  rw [← finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

theorem rational_form (ε : ℝ) (q : ℕ) [Fact q.Prime]
    (s d r : ℕ)
    (hcount : ∀ Λ₁ Λ₂ : Matrix (Fin s) (Fin d) (ZMod q), Λ₁.rank = d → Λ₂.rank = d →
      (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
        (∀ i j, U i j = U j i) ∧ (bordered (entries (ZMod q) U) Λ₁ Λ₂).rank ≤ s + r).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + ε*(s:ℝ)^2))
    (D₁ D₂ : Submodule ℚ (Fin s → ℚ)) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) ℤ)
    (h₁ : LatticeBasis D₁ Λ₁) (h₂ : LatticeBasis D₂ Λ₂) :
    (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
      (∀ i j, U i j = U j i) ∧ IsUnit (entries ℚ U).det ∧
        ((Λ₁.map (Int.cast : ℤ → ℚ))ᵀ * (entries ℚ U)⁻¹ * Λ₂.map (Int.cast : ℤ → ℚ)).rank ≤ r).card : ℝ) ≤
      (2:ℝ)^((s:ℝ)^2/2 - d*s/4 + r*s/2 + ε*(s:ℝ)^2) := by
  refine le_trans (Nat.cast_le.2 (card_le_card fun U hU => ?_))
    (hcount _ _ (lattice_rank h₁ q) (lattice_rank h₂ q))
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hU
  refine mem_filter.2 ⟨mem_univ _, h1, ?_⟩
  let B : Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) ℤ :=
    fromBlocks (Matrix.of fun i j => if U i j then 1 else 0) Λ₂ Λ₁ᵀ 0
  have e : ∀ (F : Type) [Field F], bordered (entries F U) (Λ₁.map (Int.cast : ℤ → F))
      (Λ₂.map (Int.cast : ℤ → F)) = B.map (Int.cast : ℤ → F) := by
    intro F _
    ext (i | i) (j | j)
    · simp only [bordered, entries, B, fromBlocks_apply₁₁, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp
    · rfl
    · rfl
    · simp [bordered, B]
  rw [e]
  refine (rank_reduce B).trans ?_
  rw [← e]
  exact (bordered_rank _ h2 _ _).trans (Nat.add_le_add_left h3 _)

end FiniteMath.SymmFirst
