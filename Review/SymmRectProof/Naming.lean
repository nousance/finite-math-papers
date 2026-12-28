module

public import Review.SymmRectProof.Names

@[expose] public section

/-! # Naming at an adaptive prime -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmAdapt
open FiniteMath.SymmPrime FiniteMath.SymmCount FiniteMath.SymmNaming Finset Module Filter Matrix
open scoped Classical

/-- A set of points of the cube has at most `2^d` members. -/
theorem cube_bits {q : ℕ} [Fact q.Prime] {t : ℕ} (X : Finset (Fin t → ℤ)) (hX : X.Nonempty)
    (h01 : ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) :
    Real.logb 2 X.card ≤ finrank (ZMod q) (direction q (red q t) X) := by
  let f : (Fin t → ℤ) → Fin t → Fin 2 := fun x i => if x i = 1 then 1 else 0
  have hf : ∀ x ∈ X, ∀ i, ((f x i : ℕ) : ZMod q) = red q t x i := by
    intro x hx i
    rcases h01 x hx i with e | e <;> simp [f, e, red]
  have inj : Set.InjOn f X := by
    intro x hx y hy h
    ext i
    have := congrFun h i
    rcases h01 x hx i with e | e <;> rcases h01 y hy i with e' | e' <;> simp_all [f]
  have h := box_le (q := q) (B := 2) (Fact.out : q.Prime).two_le (direction q (red q t) X) (X.image f)
    (by
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      refine Submodule.subset_span ⟨x, hx, y, hy, ?_⟩
      ext i; rw [hf x hx, hf y hy]; rfl)
  rw [card_image_of_injOn inj] at h
  have x0 : (0:ℝ) < X.card := by exact_mod_cast hX.card_pos
  rw [Real.logb_le_iff_le_rpow (by norm_num) x0, Real.rpow_natCast]
  exact_mod_cast h

theorem direction_mono {q t : ℕ} {X' X : Finset (Fin t → ℤ)} (h : X' ⊆ X) :
    direction q (red q t) X' ≤ direction q (red q t) X :=
  Submodule.span_mono fun _ ⟨x, hx, y, hy, e⟩ => ⟨x, h hx, y, h hy, e⟩

theorem bits_sub {t : ℕ} {τ : ℝ} {X X' : Finset (Fin t → ℤ)} (hX : X.Nonempty)
    (h : (2:ℝ)^(-(τ*t)) * X.card ≤ X'.card) : Real.logb 2 X.card - τ*t ≤ Real.logb 2 X'.card := by
  have x0 : (0:ℝ) < X.card := by exact_mod_cast hX.card_pos
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
  rw [Real.logb_mul (by positivity) x0.ne', Real.logb_rpow (by norm_num) (by norm_num)] at this
  linarith

/-- Inner naming at an adaptive prime, an earlier variant of the conclusion of Theorem 10.7. -/
theorem naming (hFR : ∀ p : ℕ, p.Prime → ∃ C, FiniteMath.SymmCount.FreimanRuzsa p C) (ε : ℝ)
    (ε0 : 0 < ε) :
    ∃ P : Finset ℕ, (∀ q ∈ P, q.Prime) ∧
      ∃ (𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q))) (t₁ : ℕ), ∀ t : ℕ, t₁ ≤ t →
        (∀ q ∈ P, ((𝒮 q t).card : ℝ) ≤ (2:ℝ)^(ε*t^2)) ∧
        ∀ X Y : Finset (Fin t → ℤ), X.Nonempty → Y.Nonempty →
          (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) → (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
          ∃ q ∈ P, ∃ S ∈ 𝒮 q t, ∃ S' ∈ 𝒮 q t,
            (Real.logb 2 X.card - ε*t ≤ finrank (ZMod q) S ∧
              (finrank (ZMod q) S : ℝ) - finrank (ZMod q)
                (S ⊓ direction q (red q t) X : Submodule (ZMod q) _) ≤ ε*t) ∧
            (Real.logb 2 Y.card - ε*t ≤ finrank (ZMod q) S' ∧
              (finrank (ZMod q) S' : ℝ) - finrank (ZMod q)
                (S' ⊓ direction q (red q t) Y : Submodule (ZMod q) _) ≤ ε*t) := by
  have τ0 : 0 < min ε (1/20) := lt_min ε0 (by norm_num)
  have τε := min_le_left ε (1/20)
  obtain ⟨P, hP, 𝒮, t₁, H⟩ := adaptive hFR (min ε (1/20)) 3 τ0
    ((min_le_right _ _).trans_lt (by norm_num)) le_rfl
  refine ⟨P, fun q hq => (hP q hq).1, 𝒮, t₁, fun t ht => ⟨fun q hq => ((H t ht).1 q hq).trans ?_, ?_⟩⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  intro X Y hX hY h1 h2
  obtain ⟨q, hq, X', x1, Y', y1, S, s1, S', s1', x2, y2, x3, y3, s2, s2', s3, s3'⟩ :=
    (H t ht).2 X Y hX hY h1 h2
  have : Fact q.Prime := ⟨(hP q hq).1⟩
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have le1 : min ε (1/20) * t ≤ ε*t := by gcongr
  have le2 : min ε (1/20) * t/2 ≤ ε*t := by linarith [mul_nonneg τ0.le t0]
  have one : ∀ (Z Z' : Finset (Fin t → ℤ)) (S : Submodule (ZMod q) (Fin t → ZMod q)), Z.Nonempty →
      Z'.Nonempty → Z' ⊆ Z → (∀ x ∈ Z, ∀ i, x i = 0 ∨ x i = 1) →
      (2:ℝ)^(-(min ε (1/20)*t)) * Z.card ≤ Z'.card → direction q (red q t) Z' ≤ S →
      (finrank (ZMod q) S : ℝ) - finrank (ZMod q) (direction q (red q t) Z') ≤ min ε (1/20)*t/2 →
      Real.logb 2 Z.card - ε*t ≤ finrank (ZMod q) S ∧ (finrank (ZMod q) S : ℝ) - finrank (ZMod q)
        (S ⊓ direction q (red q t) Z : Submodule (ZMod q) _) ≤ ε*t := by
    intro Z Z' S hZ hZ' hs h01 hc hd he
    have a1 := bits_sub hZ hc
    have a2 := cube_bits (q := q) Z' hZ' (fun x hx => h01 x (hs hx))
    have a3 : (finrank (ZMod q) (direction q (red q t) Z') : ℝ) ≤ finrank (ZMod q) S := by
      exact_mod_cast Submodule.finrank_mono hd
    have a4 : (finrank (ZMod q) (direction q (red q t) Z') : ℝ) ≤
        finrank (ZMod q) (S ⊓ direction q (red q t) Z : Submodule (ZMod q) _) := by
      exact_mod_cast Submodule.finrank_mono (le_inf hd (direction_mono hs))
    exact ⟨by linarith, by linarith⟩
  exact ⟨q, hq, S, s1, S', s1', one X X' S hX x2 x1 h1 x3 s2 s3, one Y Y' S' hY y2 y1 h2 y3 s2' s3'⟩

end FiniteMath.SymmAdapt
