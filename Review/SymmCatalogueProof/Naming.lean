module

public import Review.SymmCatalogueProof.Names
public import Review.SymmCountLevelsProof.Large

@[expose] public section

/-! # The naming theorem from peeling and the bound for short equations -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmCount
open Finset Matrix Module FiniteMath.SymmNaming
open scoped Classical Pointwise

/-- Theorem 10.1 at one large `s`, before the parameters are estimated. -/
theorem naming_core {p c s : ℕ} [Fact p.Prime] {s₀ : ℕ} (hs : 1 ≤ s) (hs₀ : s₀ ≤ s)
    (hrec : ∀ s : ℕ, s₀ ≤ s → ∀ Y : Finset (Fin s → ℤ),
      (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) → ∀ y₀ : Y, ∀ (K₀ : ℝ), 0 < K₀ → K₀ ≤ 2*logT s^2 →
      UnifSpread p K₀ (anchored Y y₀) → ∀ D : Finset (Fin s → ℤ), D.Nonempty →
      (∀ h ∈ D, ∀ i, |(h i : ℝ)| ≤ (s:ℝ)^((2:ℝ)-1)) → ∀ m : ℕ,
      (Real.logb 2 D.card + 2)/(heavyExp c * Real.logb 2 s) ≤ m → s/logT s^6 ≤ m →
      ∃ ys : Fin m → Y, ∀ h ∈ D, (∀ i, h ⬝ᵥ ((ys i).1 - y₀.1) = 0) ↔
        ∀ v ∈ Submodule.span ℚ ((fun (v : Fin s → ℤ) (i : Fin s) => (v i : ℚ)) ''
          ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))), (fun i => (h i : ℚ)) ⬝ᵥ v = 0)
    {a e : ℝ} (B m : ℕ) (hB : 1 ≤ B) (hBs : B ≤ s + 1)
    (hpeel : ∀ X : Finset (Fin s → ℤ), IsCube X → X.Nonempty → ∃ Y ⊆ X, Y.Nonempty ∧
      (∀ y₀ ∈ Y, LatSpread p (logT s ^ 2) Y y₀) ∧ Real.logb 2 ((X.card : ℝ) / Y.card) ≤ a)
    (hshort : ∀ Y : Finset (Fin s → ℤ), IsCube Y → Y.Nonempty →
      (∀ y₀ ∈ Y, LatSpread p (logT s ^ 2) Y y₀) → (excess B (toRat Y) : ℝ) ≤ e)
    (hm₁ : (Real.logb 2 ((2*B-1)^s : ℕ) + 2)/(heavyExp c * Real.logb 2 s) ≤ m)
    (hm₂ : s/logT s^6 ≤ m) :
    NamingAt s (s*(m+1) + Real.logb 2 (s+1)) a e := by
  have T1 := one_le_logT s
  refine naming_of_family hs (I := Fin (m+1) → Cube s)
    (fun i => sampleName B m (intPt (i 0)) (fun j => intPt (i j.succ))) (fun i => ?_) _ a e
    (le_of_eq ?_) (fun P hP => ?_)
  · refine kernelOf_isName fun w hw i => ?_
    have := mem_words.1 (mem_filter.1 hw).1 i
    have : (B:ℤ) ≤ s + 1 := by exact_mod_cast hBs
    linarith
  · congr 1
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; push_cast; ring
  · obtain ⟨Y, hYP, hY, hsp, hloss⟩ := peel_cube hpeel P hP
    obtain ⟨x₀, hx₀⟩ := hY
    set Z := Y.image intPt with hZ
    have hZc : IsCube Z := fun y hy i => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hy; exact intPt_cube x i
    have h0 : intPt x₀ ∈ Z := mem_image_of_mem _ hx₀
    have hD : (words s B).Nonempty := card_pos.1 (by
      rw [card_words B hB]; exact pow_pos (by omega) _)
    obtain ⟨ys, hys⟩ := hrec s hs₀ Z hZc ⟨_, h0⟩ (logT s ^ 2) (by positivity)
      (by nlinarith [sq_nonneg (logT s)]) (unifSpread_of_lat _ (hsp _ h0)) (words s B) hD
      (fun h hh i => by
        have h1 := mem_words.1 hh i
        have h2 : (B:ℤ) ≤ s + 1 := by exact_mod_cast hBs
        have h3 : |h i| ≤ (s:ℤ) := by linarith
        rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, ← Int.cast_abs]
        exact_mod_cast h3) m (by rw [card_words B hB]; exact hm₁) hm₂
    have pre : ∀ j, ∃ x ∈ Y, intPt x = (ys j).1 := fun j => mem_image.1 (ys j).2
    choose x hx1 hx2 using pre
    have good := sampleName_good (B := B) (m := m) Z (intPt x₀) (fun j => (ys j).1) (by
      rw [diffSpan_toRat]; exact hys)
    have hidx : sampleName B m (intPt x₀) (fun j => (ys j).1) =
        sampleName B m (intPt ((Fin.cons x₀ x : Fin (m+1) → Cube s) 0))
          (fun j => intPt ((Fin.cons x₀ x : Fin (m+1) → Cube s) j.succ)) := by
      simp only [Fin.cons_zero, Fin.cons_succ, hx2]
    refine ⟨Fin.cons x₀ x, Y, hYP, ⟨x₀, hx₀⟩, hloss, ?_, ?_⟩
    · rw [← hidx, diffs_eq]; exact good.1
    · rw [← hidx, diffs_eq]
      have h1 := hshort Z hZc ⟨_, h0⟩ hsp
      have h2 : (finrank ℚ (sampleName B m (intPt x₀) fun j => (ys j).1) : ℝ) ≤
          finrank ℚ (diffSpan (toRat Z)) + excess B (toRat Z) := by exact_mod_cast good.2
      linarith

/-- The trivial catalogue. -/
theorem naming_trivial {s : ℕ} (hs : 1 ≤ s) : NamingAt s (Real.logb 2 (s+1)) 0 s := by
  refine naming_of_family hs (I := Unit) (fun _ => ⊤) (fun _ => ⟨0, 0, fun i => i.elim0, ?_⟩) _ 0 s
    (by simp) (fun P hP => ⟨(), P, subset_rfl, hP, ?_, le_top, ?_⟩)
  · ext v; rw [mem_nameSpace]; simp
  · have : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
    rw [div_self this, Real.logb_one]
  · rw [finrank_top, Module.finrank_fin_fun]
    have : (0:ℝ) ≤ finrank ℚ (diffs P) := Nat.cast_nonneg _
    linarith

set_option maxHeartbeats 1000000 in
/-- Theorem 10.1 before dimension reductions, given the two inputs. -/
theorem naming_of_inputs {p c : ℕ} [Fact p.Prime] (hc : CharBound p c) (hP : PeelingInput p)
    (hS : ShortInput p) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℕ, 1 ≤ s →
      NamingAt s (K*((s:ℝ)^2*omega s)) (K*(s/scaleT s)) (K*(s*omega s)) := by
  obtain ⟨C₁, hC₁, hpeel⟩ := hP
  obtain ⟨C₂, s₁, hC₂, hshort⟩ := hS
  obtain ⟨s₂, hs₂, hrec⟩ := recover_cube hc 2 (by norm_num)
  obtain ⟨C₃, hC₃, hT⟩ := logT_pow_le 1 (1/2) (by norm_num)
  have β0 := heavyExp_pos c
  set β := heavyExp c with hβ
  obtain ⟨s₃, hs₃⟩ := exists_nat_ge ((2*C₃)^2)
  set s₀ := max (max s₁ s₂) (max s₃ 2) with hs₀
  have T0' := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s₀)
  set K := C₁ + C₂ + (20/β + 20) + 4*scaleT s₀ with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨K, K0, fun s hs => ?_⟩
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have s0 : (0:ℝ) < s := by linarith
  have T1 := one_le_scaleT (Nat.cast_nonneg (α := ℝ) s)
  have Tω := inv_le_omega (Nat.cast_nonneg (α := ℝ) s)
  have T2 := scaleT_le hs
  set T := scaleT s with hTd
  set ω := omega s with hω
  have T0 : 0 < T := by linarith
  have ω0 : 0 < ω := lt_of_lt_of_le (by positivity) Tω
  have ωT : 1 ≤ ω*T := by rwa [div_le_iff₀ T0] at Tω
  have sω : 1 ≤ 2*(s*ω) := by nlinarith
  have s2ω : (s:ℝ) ≤ 2*((s:ℝ)^2*ω) := by nlinarith
  have ls1 : Real.logb 2 (s+1) ≤ 4*((s:ℝ)^2*ω) := by
    have : Real.logb 2 (s+1) ≤ T := Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    linarith
  rcases lt_or_ge s s₀ with hlt | hge
  · have h1 : T ≤ scaleT s₀ := by
      refine Real.logb_le_logb_of_le one_lt_two (by linarith) ?_
      have : (s:ℝ) ≤ s₀ := by exact_mod_cast hlt.le
      linarith
    have K1 : 4 ≤ K := by
      have : 0 ≤ 20/β := by positivity
      rw [hK]; linarith
    have K2 : T ≤ K := by
      have : 0 ≤ 20/β := by positivity
      rw [hK]; linarith
    refine (naming_trivial hs).mono (ls1.trans (by gcongr)) (by positivity) ?_
    calc (s:ℝ) = s*1 := (mul_one _).symm
      _ ≤ s*(ω*T) := by gcongr
      _ = T*(s*ω) := by ring
      _ ≤ K*(s*ω) := by gcongr
  · have hg1 : s₁ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hge
    have hg2 : s₂ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hge
    have hg3 : s₃ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hge
    have hg4 : 2 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hge
    have s2 : (2:ℝ) ≤ s := by exact_mod_cast hg4
    have T2s : 2*T ≤ s := by
      have h1 : 2*C₃ ≤ (s:ℝ)^(1/2:ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.le_sqrt_of_sq_le (hs₃.trans (by exact_mod_cast hg3))
      have h2 := hT s hs
      rw [pow_one] at h2
      have h3 : (s:ℝ)^(1/2:ℝ) * (s:ℝ)^(1/2:ℝ) = s := by rw [← Real.rpow_add s0]; norm_num
      calc 2*T ≤ 2*(C₃*(s:ℝ)^(1/2:ℝ)) := by gcongr; exact h2
        _ = 2*C₃*(s:ℝ)^(1/2:ℝ) := by ring
        _ ≤ (s:ℝ)^(1/2:ℝ) * (s:ℝ)^(1/2:ℝ) := by gcongr
        _ = s := h3
    have ω1 : ω ≤ 1 := by
      rw [hω]; unfold omega
      rw [Real.sqrt_le_iff, one_pow, div_le_one T0]
      refine ⟨zero_le_one, ?_⟩
      exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    have lsT : T ≤ 2*Real.logb 2 s := by
      have : Real.logb 2 ((s:ℝ)^2) = 2*Real.logb 2 s := by rw [Real.logb_pow]; norm_num
      rw [← this]; exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
    have l0 : 0 < Real.logb 2 s := by linarith
    set B := ⌈(s:ℝ)^ω⌉₊ with hBdef
    have sω1 : 1 ≤ (s:ℝ)^ω := Real.one_le_rpow s1 ω0.le
    have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
    have hBs : B ≤ s + 1 := by
      refine (Nat.ceil_le.2 ?_).trans (Nat.le_succ s)
      calc (s:ℝ)^ω ≤ (s:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le s1 ω1
        _ = s := Real.rpow_one _
    have hB2 : (B:ℝ) ≤ 2*(s:ℝ)^ω := by
      have := (Nat.ceil_lt_add_one (a := (s:ℝ)^ω) (by linarith)).le
      linarith
    have hl : Real.logb 2 ((2*B-1)^s : ℕ) ≤ s*(2 + ω*Real.logb 2 s) := by
      have h1 : ((2*B-1 : ℕ):ℝ) ≤ 4*(s:ℝ)^ω := by
        have : ((2*B-1 : ℕ):ℝ) ≤ ((2*B : ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
        push_cast at this; linarith
      have h0 : (0:ℝ) < ((2*B-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2*B-1)
      have l4 : Real.logb 2 4 = 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
      rw [Nat.cast_pow, Real.logb_pow]
      gcongr
      calc _ ≤ Real.logb 2 (4*(s:ℝ)^ω) := Real.logb_le_logb_of_le one_lt_two h0 h1
        _ = _ := by rw [Real.logb_mul (by norm_num) (by positivity), l4,
                      Real.logb_rpow_eq_mul_logb_of_pos s0]
    set t := max ((Real.logb 2 ((2*B-1)^s : ℕ) + 2)/(β * Real.logb 2 s)) (s/logT s^6) with ht
    have ht1 : t ≤ (17/β + 1)*(s*ω) := by
      have r0 : 0 < s*ω := by positivity
      refine max_le ?_ ?_
      · rw [div_le_iff₀ (by positivity)]
        have h1 : s*2 ≤ 4*((s*ω)*Real.logb 2 s) := by
          calc (s:ℝ)*2 = s*2*1 := by ring
            _ ≤ s*2*(ω*T) := by gcongr
            _ ≤ s*2*(ω*(2*Real.logb 2 s)) := by gcongr
            _ = _ := by ring
        have h3 : (2:ℝ) ≤ 8*((s*ω)*Real.logb 2 s) := by
          have : (2:ℝ) ≤ s*2 := by linarith
          have : 0 ≤ (s*ω)*Real.logb 2 s := by positivity
          linarith
        have h4 : (17/β + 1)*(s*ω)*(β*Real.logb 2 s) =
            17*((s*ω)*Real.logb 2 s) + β*((s*ω)*Real.logb 2 s) := by field_simp
        have h5 : 0 ≤ β*((s*ω)*Real.logb 2 s) := by positivity
        rw [h4]
        nlinarith
      · have h1 : s/logT s^6 ≤ s*ω := by
          calc _ ≤ s/T := by
                change s/T^6 ≤ s/T
                gcongr; exact le_self_pow₀ T1 (by norm_num)
            _ = s*(1/T) := by ring
            _ ≤ _ := by gcongr
        have : 0 ≤ 17/β*(s*ω) := by positivity
        linarith
    have t0 : 0 ≤ t := (by positivity : 0 ≤ s/logT s^6).trans (le_max_right _ _)
    set m := ⌈t⌉₊ with hm
    have m1 : (m:ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one t0).le
    have main := naming_core (p := p) (c := c) hs hg2 hrec (a := C₁*(s/T)) (e := C₂*(s*ω)) B m hB1 hBs
      (fun X h1 h2 => by
        obtain ⟨Y, a1, a2, a3, a4⟩ := hpeel s (T^2) hs (one_le_pow₀ T1) X h1 h2
        refine ⟨Y, a1, a2, a3, a4.trans (le_of_eq ?_)⟩
        change C₁*(s*T)/T^2 = _
        field_simp) (fun Y h1 h2 h3 => hshort s hg1 Y h1 h2 h3)
      ((le_max_left _ _).trans (Nat.le_ceil _)) ((le_max_right _ _).trans (Nat.le_ceil _))
    have β1 : 0 ≤ 1/β := by positivity
    have e17 : 17/β = 17*(1/β) := by ring
    have e20 : 20/β = 20*(1/β) := by ring
    refine main.mono ?_ ?_ ?_
    · have h1 : (s:ℝ)*(m+1) ≤ s*((17/β + 1)*(s*ω) + 4*(s*ω)) :=
        mul_le_mul_of_nonneg_left (by linarith) s0.le
      calc _ ≤ s*((17/β + 1)*(s*ω) + 4*(s*ω)) + 4*((s:ℝ)^2*ω) := add_le_add h1 ls1
        _ = (17/β + 9)*((s:ℝ)^2*ω) := by ring
        _ ≤ _ := by
          gcongr
          rw [hK, e17, e20]; linarith
    · gcongr
      rw [hK, e20]; linarith
    · gcongr
      rw [hK, e20]; linarith

/-- The input of the pivot count. -/
theorem catalogues_of_naming (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℕ, 1 ≤ s →
      NamingAt s (K*((s:ℝ)^2*omega s)) (K*(s/scaleT s)) (K*(s*omega s))) : Catalogues := by
  obtain ⟨K, K0, h⟩ := h
  refine ⟨K, K0, fun s hs => ?_⟩
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have T1 := one_le_scaleT s0
  have ω0 : 0 ≤ omega s := Real.sqrt_nonneg _
  obtain ⟨M, h1, h2⟩ := (h s hs).catalogueAt (E := ⌊K*(s*omega s)⌋₊) (Nat.lt_floor_add_one _)
  refine ⟨M, _, _, h1, by positivity, h2, Nat.floor_le (by positivity), ?_⟩
  have := inv_le_omega s0
  gcongr
  calc (s:ℝ)/scaleT s = s*(1/scaleT s) := by ring
    _ ≤ _ := by gcongr

end FiniteMath.SymmCount
