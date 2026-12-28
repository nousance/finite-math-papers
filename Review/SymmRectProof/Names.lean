module

public import Review.SymmRectProof.Choose

@[expose] public section

/-! # The catalogue of names at an adaptive prime -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmAdapt
open FiniteMath.SymmPrime FiniteMath.SymmCount FiniteMath.SymmNaming Finset Module Filter Matrix
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {t : ℕ}

/-- The short words. -/
def words (q t B : ℕ) : Finset (Fin t → ZMod q) :=
  (Fintype.piFinset fun _ : Fin t => Ioo (-(B:ℤ)) B).image (red q t)

theorem mem_words {B : ℕ} {a : Fin t → ZMod q} :
    a ∈ words q t B ↔ ∃ h : Fin t → ℤ, (∀ i, |h i| < B) ∧ red q t h = a := by
  unfold words
  simp only [mem_image, Fintype.mem_piFinset, mem_Ioo, abs_lt]

theorem words_nonempty {B : ℕ} (hB : 1 ≤ B) : (words q t B).Nonempty :=
  ⟨red q t 0, mem_words.2 ⟨0, fun i => by simp; omega, rfl⟩⟩

theorem words_card {B : ℕ} (hB : 1 ≤ B) : (words q t B).card ≤ (2*B-1)^t := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset_const, Int.card_Ioo]
  congr 1; omega

/-- The name given by an anchor and a sample. -/
def name (B : ℕ) {m : ℕ} (y₀ : Fin t → ZMod q) (y : Fin m → Fin t → ZMod q) :
    Submodule (ZMod q) (Fin t → ZMod q) :=
  perp (Submodule.span (ZMod q) {h | h ∈ words q t B ∧ ∀ i, h ⬝ᵥ (y i - y₀) = 0})

/-- A point of the cube modulo `q`. -/
def pt (q : ℕ) (b : Fin t → Bool) : Fin t → ZMod q := fun i => if b i then 1 else 0

/-- All names from anchors and samples in the cube. -/
def catalogue (q t B m : ℕ) [Fact q.Prime] : Finset (Submodule (ZMod q) (Fin t → ZMod q)) :=
  univ.image fun w : (Fin t → Bool) × (Fin m → Fin t → Bool) =>
    name B (pt q w.1) fun i => pt q (w.2 i)

theorem catalogue_card (B m : ℕ) : (catalogue q t B m).card ≤ 2^(t*(m+1)) := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  ring

theorem exists_pt (y : Fin t → ℤ) (h : ∀ i, y i = 0 ∨ y i = 1) : ∃ b, pt q b = red q t y := by
  refine ⟨fun i => decide (y i = 1), ?_⟩
  ext i
  rcases h i with e | e <;> simp [pt, red, e]

/-- The name found from a sample which recovers the short relations of `Y`. -/
theorem name_spec {B m : ℕ} (Y : Finset (Fin t → ℤ)) (h01 : ∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1)
    (y₀ : Fin t → ℤ) (hy₀ : y₀ ∈ Y) (y : Fin m → Fin t → ℤ) (hy : ∀ i, y i ∈ Y)
    (hs : ∀ h ∈ words q t B, (∀ i, h ⬝ᵥ (red q t (y i) - red q t y₀) = 0) ↔
      ∀ x ∈ direction q (red q t) Y, h ⬝ᵥ x = 0) :
    ∃ S ∈ catalogue q t B m, direction q (red q t) Y ≤ S ∧
      finrank (ZMod q) S + finrank (ZMod q) (shortWords B (direction q (red q t) Y)) ≤ t := by
  obtain ⟨b₀, hb₀⟩ := exists_pt (q := q) y₀ (h01 y₀ hy₀)
  choose b hb using fun i => exists_pt (q := q) (y i) (h01 _ (hy i))
  have hmem : name B (red q t y₀) (fun i => red q t (y i)) ∈ catalogue q t B m :=
    mem_image.2 ⟨(b₀, b), mem_univ _, by simp only [hb₀, hb]⟩
  refine ⟨_, hmem, ?_⟩
  have e : name B (red q t y₀) (fun i => red q t (y i)) =
      perp (shortWords B (direction q (red q t) Y)) := by
    unfold name shortWords
    congr 2
    ext h; constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨g, hg, rfl⟩ := mem_words.1 h1
      exact ⟨g, hg, (hs _ h1).1 h2, rfl⟩
    · rintro ⟨g, hg, h2, rfl⟩
      have h1 : red q t g ∈ words q t B := mem_words.2 ⟨g, hg, rfl⟩
      exact ⟨h1, (hs _ h1).2 h2⟩
  rw [e]
  refine ⟨fun x hx a ha => ?_, by
    rw [add_comm]; exact perp_dim (q := q) (shortWords B (direction q (red q t) Y))⟩
  rw [dotProduct_comm]
  exact short_le (q := q) B (direction q (red q t) Y) ha x hx

/-- Adaptive variant of Proposition D.3 with explicit sample sizes. -/
theorem adaptive (hFR : ∀ p : ℕ, p.Prime → ∃ C, FiniteMath.SymmCount.FreimanRuzsa p C) (τ Q₀ : ℝ)
    (τ0 : 0 < τ) (τ1 : τ < 1/10) (hQ : 3 ≤ Q₀) :
    ∃ P : Finset ℕ, (∀ q ∈ P, q.Prime ∧ Q₀ < q) ∧
      ∃ (𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q))) (t₁ : ℕ), ∀ t : ℕ, t₁ ≤ t →
        (∀ q ∈ P, ((𝒮 q t).card : ℝ) ≤ (2:ℝ)^(τ*t^2)) ∧
        ∀ X Y : Finset (Fin t → ℤ), X.Nonempty → Y.Nonempty →
          (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) → (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
          ∃ q ∈ P, ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ S ∈ 𝒮 q t, ∃ S' ∈ 𝒮 q t, X'.Nonempty ∧ Y'.Nonempty ∧
            (2:ℝ)^(-(τ*t)) * X.card ≤ X'.card ∧ (2:ℝ)^(-(τ*t)) * Y.card ≤ Y'.card ∧
            direction q (red q t) X' ≤ S ∧ direction q (red q t) Y' ≤ S' ∧
            (finrank (ZMod q) S : ℝ) - finrank (ZMod q) (direction q (red q t) X') ≤ τ*t/2 ∧
            (finrank (ZMod q) S' : ℝ) - finrank (ZMod q) (direction q (red q t) Y') ≤ τ*t/2 := by
  set α := τ/40 with hα
  have α0 : 0 < α := by positivity
  set η := α*τ/64 with hη
  have η0 : 0 < η := by positivity
  set J := (⌈1/η⌉₊+1)^2 + 1 with hJ
  have J1 : (1:ℝ) ≤ J := by exact_mod_cast Nat.le_add_left 1 _
  set K := 4*(J:ℝ)/τ with hK
  have K1 : 1 ≤ K := by rw [hK, le_div_iff₀ τ0]; linarith
  -- thresholds of radix lifting
  have hM : ∀ p : ℕ, ∃ M : ℕ, p.Prime → RadixAt p K η M := by
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨C, hC⟩ := hFR p hp
      obtain ⟨M, -, h⟩ := radix hC K η K1 η0
      exact ⟨M, fun _ t Y hY _ hs m hm => h t Y hY hs m hm⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose M hM using hM
  obtain ⟨P, cP, hP, hlist⟩ := prime_list α η Q₀ α0 (by linarith) M J
  -- the samples
  have hS : ∀ q : ℕ, ∃ (g : ℕ → ℝ) (m : ℕ → ℕ → ℕ), q ∈ P →
      Tendsto (fun t : ℕ => g t / t) atTop (nhds 0) ∧
      (∀ t N : ℕ, 1 ≤ N → (m t N : ℝ) ≤ Real.logb 2 N / Real.logb 2 ((q:ℝ)/2) + g t) ∧
      ∀ (t : ℕ) (𝒟 : Finset (Fin t → ZMod q)), 𝒟.Nonempty →
        ∀ Y : Finset (Fin t → ℤ), SpreadOn q K (red q t) Y → ∀ y₀ ∈ Y,
        ∃ y : Fin (m t 𝒟.card) → Fin t → ℤ, (∀ i, y i ∈ Y) ∧ ∀ h ∈ 𝒟,
          (∀ i, h ⬝ᵥ (red q t (y i) - red q t y₀) = 0) ↔
            ∀ x ∈ direction q (red q t) Y, h ⬝ᵥ x = 0 := by
    intro q
    by_cases hq : q ∈ P
    · have : Fact q.Prime := ⟨(hP q hq).1⟩
      obtain ⟨C, hC⟩ := hFR q (hP q hq).1
      have h2 : q ≠ 2 := by
        rintro rfl
        have := (hP 2 hq).2.1
        push_cast at this; linarith
      obtain ⟨g, m, h⟩ := sampling hC h2 K K1
      exact ⟨g, m, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hq⟩
  choose g m hgm using hS
  let B : ℕ → ℕ := fun q => ⌊(q:ℝ)^α⌋₊
  let 𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q)) := fun q t =>
    if h : q.Prime then @catalogue q t (B q) (m q t (words q t (B q)).card) ⟨h⟩ else ∅
  have ev : ∀ q ∈ P, ∀ᶠ t : ℕ in atTop, ((𝒮 q t).card : ℝ) ≤ (2:ℝ)^(τ*t^2) := by
    intro q hq
    have hqp := (hP q hq).1
    have : Fact q.Prime := ⟨hqp⟩
    obtain ⟨g1, g2, -⟩ := hgm q hq
    have sz := (hP q hq).2.2
    have h3 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [g1.eventually_le_const (by positivity : 0 < τ/4),
      h3.eventually_le_const (by positivity : 0 < τ/4), eventually_ge_atTop 1] with t a1 a2 a3
    have t0 : (0:ℝ) < t := by exact_mod_cast a3
    have B1 : 1 ≤ B q := le_trans (by norm_num) sz.B2
    have q3 : (3:ℝ) < q := lt_of_le_of_lt hQ (hP q hq).2.1
    have lam0 : 0 < Real.logb 2 ((q:ℝ)/2) := Real.logb_pos one_lt_two (by linarith)
    set N := (words q t (B q)).card with hN
    have N1 : 1 ≤ N := card_pos.2 (words_nonempty B1)
    have hN2 : Real.logb 2 N ≤ t * (3*α*Real.logb 2 ((q:ℝ)/2)) := by
      have h1 : (N:ℝ) ≤ (2*(B q:ℝ)-1)^t := by
        have := words_card (q := q) (t := t) B1
        have e : ((2*B q - 1 : ℕ):ℝ) = 2*(B q:ℝ)-1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [← e]; exact_mod_cast this
      have B2 : (2:ℝ) ≤ B q := by exact_mod_cast sz.B2
      have N0 : (0:ℝ) < N := by exact_mod_cast N1
      calc Real.logb 2 N ≤ Real.logb 2 ((2*(B q:ℝ)-1)^t) :=
            Real.logb_le_logb_of_le (by norm_num) N0 h1
        _ = t * Real.logb 2 (2*(B q:ℝ)-1) := Real.logb_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left sz.words t0.le
    have hm : (m q t N : ℝ) ≤ 3*α*t + g q t := by
      refine (g2 t N N1).trans (add_le_add_left ?_ _)
      rw [div_le_iff₀ lam0]; linarith
    have hg : g q t ≤ τ/4*t := by rwa [div_le_iff₀ t0] at a1
    have h1t : 1 ≤ τ/4*t := by
      have : (t:ℝ)⁻¹ ≤ τ/4 := a2
      rwa [inv_le_iff_one_le_mul₀ t0] at this
    have hc : ((𝒮 q t).card : ℝ) ≤ (2:ℝ)^((t*(m q t N+1) : ℕ):ℝ) := by
      rw [Real.rpow_natCast]
      have e : 𝒮 q t = catalogue q t (B q) (m q t N) := dite_eq_left hqp
      rw [e]
      exact_mod_cast catalogue_card (q := q) (t := t) (B q) (m q t N)
    refine hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    push_cast
    have : (m q t N : ℝ) + 1 ≤ τ*t := by nlinarith
    nlinarith
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 ((eventually_all_finset P).2 ev)
  refine ⟨P, fun q hq => ⟨(hP q hq).1, (hP q hq).2.1⟩, 𝒮, t₁, fun t ht => ⟨ht₁ t ht, ?_⟩⟩
  intro X Y hX hY hX1 hY1
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  -- spreading
  have peel : ∀ X : Finset (Fin t → ℤ), X.Nonempty → ∃ X' ⊆ X, X'.Nonempty ∧
      (∀ p ∈ P, SpreadOn p K (red p t) X') ∧ (2:ℝ)^(-(τ*t)) * X.card ≤ X'.card := by
    intro X hX
    obtain ⟨X', h1, h2, h3, h4, h5⟩ := peeling X hX P (fun p hp => (hP p hp).1) (fun _ => t)
      (fun p => red p t) K K1
    refine ⟨X', h1, h2, h3, ?_⟩
    have x0 : (0:ℝ) < X.card := by exact_mod_cast hX.card_pos
    have x1 : (0:ℝ) < X'.card := by exact_mod_cast h2.card_pos
    have h6 := h4.trans h5
    rw [sum_const, cP, nsmul_eq_mul, Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      div_le_iff₀ x1] at h6
    have h7 : (J:ℝ)*(t/K) ≤ τ*t := by
      have : (J:ℝ)*(t/K) = τ*t/4 := by rw [hK]; field_simp
      rw [this]; linarith [mul_nonneg τ0.le t0]
    calc (2:ℝ)^(-(τ*t)) * X.card ≤ (2:ℝ)^(-(τ*t)) * ((2:ℝ)^((J:ℝ)*(t/K)) * X'.card) := by gcongr
      _ ≤ (2:ℝ)^(-(τ*t)) * ((2:ℝ)^(τ*t) * X'.card) := by gcongr; norm_num
      _ = X'.card := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
  obtain ⟨X', x1, x2, x3, x4⟩ := peel X hX
  obtain ⟨Y', y1, y2, y3, y4⟩ := peel Y hY
  let d : Finset (Fin t → ℤ) → ℕ → ℕ := fun Z p => finrank (ZMod p) (direction p (red p t) Z)
  have dl : ∀ Z, ∀ p ∈ P, d Z p ≤ t := by
    intro Z p hp
    have : Fact p.Prime := ⟨(hP p hp).1⟩
    exact (Submodule.finrank_le _).trans (le_of_eq (by simp))
  obtain ⟨p, hp, q, hq, hpq, c1, c2⟩ := close_pair P η η0 t (d X') (d Y') (dl X') (dl Y') (by
    rw [cP, hJ]; exact Nat.lt_succ_self _)
  have : Fact p.Prime := ⟨(hP p hp).1⟩
  have : Fact q.Prime := ⟨(hP q hq).1⟩
  have sz := (hP q hq).2.2
  have B1 : 1 ≤ B q := le_trans (by norm_num) sz.B2
  have eS : 𝒮 q t = catalogue q t (B q) (m q t (words q t (B q)).card) := dite_eq_left (hP q hq).1
  have find : ∀ Z : Finset (Fin t → ℤ), Z.Nonempty → (∀ x ∈ Z, ∀ i, x i = 0 ∨ x i = 1) →
      (∀ p ∈ P, SpreadOn p K (red p t) Z) → |(d Z q : ℝ) - d Z p| ≤ η*t →
      ∃ S ∈ 𝒮 q t, direction q (red q t) Z ≤ S ∧
        (finrank (ZMod q) S : ℝ) - finrank (ZMod q) (direction q (red q t) Z) ≤ τ*t/2 := by
    intro Z hZ hZ1 hZs hc
    obtain ⟨-, hu⟩ := close α0 η0 (hM p (hP p hp).1) sz.B2 sz.m2 sz.logB sz.logq
      (hlist p hp q hq hpq) Z hZ hZ1 (hZs p hp) hc
    obtain ⟨y₀, hy₀⟩ := hZ
    obtain ⟨y, hy, hs⟩ := (hgm q hq).2.2 t (words q t (B q)) (words_nonempty B1) Z (hZs q hq) y₀ hy₀
    obtain ⟨S, s1, s2, s3⟩ := name_spec Z hZ1 y₀ hy₀ y hy hs
    refine ⟨S, by rw [eS]; exact s1, s2, ?_⟩
    have s3' : (finrank (ZMod q) S : ℝ) +
        finrank (ZMod q) (shortWords (B q) (direction q (red q t) Z)) ≤ t := by exact_mod_cast s3
    have : 6*η/α*t ≤ τ*t/2 := by
      have : 6*η/α = 6*τ/64 := by rw [hη]; field_simp
      rw [this]; linarith [mul_nonneg τ0.le t0]
    linarith
  obtain ⟨S, s1, s2, s3⟩ := find X' x2 (fun x hx => hX1 x (x1 hx)) x3 c1
  obtain ⟨S', s1', s2', s3'⟩ := find Y' y2 (fun x hx => hY1 x (y1 hx)) y3 c2
  exact ⟨q, hq, X', x1, Y', y1, S, s1, S', s1', x2, y2, x4, y4, s2, s2', s3, s3'⟩

end FiniteMath.SymmAdapt
