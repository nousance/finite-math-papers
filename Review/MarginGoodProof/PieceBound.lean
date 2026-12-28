module

public import Review.MarginGoodProof.Piece

@[expose] public section

/-! # The bound for one choice of short relations and coordinates -/

noncomputable section
namespace MarginGood
open Finset MarginCost MarginLowRank
open scoped Classical

lemma weight_exp {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {n a : ℕ} (ha : (a : ℝ) = p * n) :
    MarginLower.rowWeight p n a = Real.exp (-(n * Real.binEntropy p)) := by
  have q0 : 0 < 1 - p := by linarith
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) p1.le
    exact_mod_cast this
  unfold MarginLower.rowWeight
  rw [entropy_eq]
  have e : -((n : ℝ) * (-(p * Real.log p) - (1 - p) * Real.log (1 - p))) =
      (a : ℕ) * Real.log p + (n - a : ℕ) * Real.log (1 - p) := by
    rw [Nat.cast_sub an, ha]; ring
  rw [e, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log p0, Real.exp_log q0]

/-- x log(1/x) is small. -/
lemma small_entropy {ε : ℝ} (hε : 0 < ε) : ∃ x > (0 : ℝ), x ≤ 1 ∧ ∃ ν > (0 : ℝ), ∀ m W : ℕ, (W : ℝ) ≤ ν * m →
    (#{s : Finset (Fin m) | #s ≤ W} : ℝ) ≤ Real.exp (ε * m) := by
  obtain ⟨x, hx⟩ : ∃ x, x = min (ε / 2) 1 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x ≤ 1 := by rw [hx]; exact min_le_right _ _
  have x2 : x ≤ ε / 2 := by rw [hx]; exact min_le_left _ _
  have l0 : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by rw [le_div_iff₀ x0]; linarith)
  refine ⟨x, x0, x1, ε / (2 * (Real.log (1 / x) + 1)), by positivity, fun m W hW => ?_⟩
  refine (few_sets m W x0 x1).trans (Real.exp_le_exp.2 ?_)
  have h1 : W * (Real.log (1 / x) + 1) ≤ ε / 2 * m := by
    calc _ ≤ ε / (2 * (Real.log (1 / x) + 1)) * m * (Real.log (1 / x) + 1) := by gcongr
      _ = _ := by field_simp
  have h2 : x * m ≤ ε / 2 * m := by gcongr
  have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  linarith

set_option maxHeartbeats 1600000 in
/-- The bound for one piece. -/
theorem piece_bound {η δ ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∃ C₁ > (0 : ℝ), ∃ θ > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ M s n k k₁ r : ℕ, m₀ ≤ M + s → M + s ≤ n → 1 ≤ k → (k : ℝ) ≤ θ * (M + s : ℕ) → k₁ + r = k →
      (s : ℝ) ≤ θ * (M + s : ℕ) → k₁ ≤ s →
      ∀ (U : Finset (Fin (M + s))) (P : Fin k₁ ↪ Fin (M + s)), (∀ b, P b ∈ U) → #U = s →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ (a c : ℕ), (a : ℝ) = p * n → (c : ℝ) = p * (M + s : ℕ) →
      ∀ (i₀ : Fin (M + s)) (ι : Fin r ↪ Fin (M + s)), i₀ ∉ U → (∀ l, ι l ∉ U ∧ ι l ≠ i₀) →
      ∀ (w : Fin k₁ → Fin (M + s) → ZMod 2), (∀ b b', w b (P b') = if b = b' then 1 else 0) →
      ∀ (q : Fin k₁ → ZMod 2) (W : ℕ), C₁ * rho k (M + s) ≤ W → (W : ℝ) ≤ (M + s : ℕ) / 2 →
      ∀ Λ : ℕ, (∀ (σ : Fin M ≃ {i // i ∉ U}) (t : Fin r → ℕ) (v : Fin (M + s) → Grp t) (d : Grp t),
        ∃ L : (Exposed U P → Fin n → Bool) → Finset (Fin n → ℕ), (∀ A, #(L A) ≤ Λ) ∧
          ∀ X ∈ oneSystem (n := n) a c w q v d, (fun j => ∑ i, (X (σ i) j).toNat) ∈ L fun i => X i) →
      Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s * Λ ≤ Real.exp (ε * n * k) →
      (#(piece n a c k W U P i₀ ι w q) : ℝ) ≤ (#{X : Table (M + s) n | Reg a c X} : ℝ) *
        Real.exp (-((1 - 2 * δ) * n * k * Real.binEntropy p) + 7 * ε * n * k) := by
  obtain ⟨ξ₀, ξ00, H⟩ := datum_final hη hη1 hδ hδ1
  obtain ⟨-, -, -, ν, ν0, few⟩ := small_entropy hε
  obtain ⟨ξ, hξ⟩ : ∃ x, x = min ξ₀ (min (ν / 2) (1 / 16)) := ⟨_, rfl⟩
  have ξ0 : 0 < ξ := by rw [hξ]; positivity
  have ξν : ξ ≤ ν / 2 := by rw [hξ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ξ1 : ξ ≤ 1 / 16 := by rw [hξ]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Q, Cw, Q1, Cw0, θ₁, θ10, m₁, H⟩ := H ξ ξ0 (by rw [hξ]; exact min_le_left _ _)
  obtain ⟨M₁, sys⟩ := system_count hη hε
  obtain ⟨m₂, hm₂⟩ := log_small (show 0 < ε / 8 by positivity)
  obtain ⟨C₂, hC₂⟩ : ∃ x, x = 2 * Cw + 8 := ⟨_, rfl⟩
  refine ⟨16 * C₂ / ξ + 16, by rw [hC₂]; positivity, min θ₁ (min (1 / 4) (ξ / 4)), by positivity,
    max (max m₁ m₂) (max (2 * M₁) (max ⌈16 / ξ⌉₊ (max 3 ⌈1 / ε⌉₊))), ?_⟩
  intro M s n k k₁ r hm mn k1 kθ kr sθ k₁s U P hP cU p p1 p2 a c ha hc i₀ ι hi₀ hι w hw q W hW hWm Λ lists err
  obtain ⟨m, hmdef⟩ : ∃ x, x = M + s := ⟨_, rfl⟩
  have mr : ((M + s : ℕ) : ℝ) = m := by rw [hmdef]
  rw [mr] at kθ sθ
  have mr' : (M : ℝ) + s = m := by rw [hmdef]; push_cast; rfl
  have a1 : (m : ℝ) ≥ 3 := by exact_mod_cast (by omega : 3 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have a2 : 16 ≤ ξ * m := by
    have : (⌈16 / ξ⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈16 / ξ⌉₊ ≤ m)
    have := (Nat.le_ceil (16 / ξ)).trans this
    rw [div_le_iff₀ ξ0] at this; linarith
  have nr : (m : ℝ) ≤ n := by rw [hmdef]; exact_mod_cast mn
  have hle : ∀ x : ℝ, x ≤ min θ₁ (min (1 / 4) (ξ / 4)) * m → x ≤ θ₁ * m ∧ x ≤ m / 4 ∧ x ≤ ξ * m / 4 := by
    intro x hx
    have b1 : min θ₁ (min (1 / 4) (ξ / 4)) * m ≤ θ₁ * m := by gcongr; exact min_le_left _ _
    have b2 : min θ₁ (min (1 / 4) (ξ / 4)) * m ≤ 1 / 4 * m := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
    have b3 : min θ₁ (min (1 / 4) (ξ / 4)) * m ≤ ξ / 4 * m := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨k2, k3, k4⟩ := hle _ kθ
  obtain ⟨s2, s3, s4⟩ := hle _ sθ
  have k1r : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have rk : (r : ℝ) ≤ k := by exact_mod_cast (by omega : r ≤ k)
  obtain ⟨ρ, hρ⟩ : ∃ x, x = rho k m := ⟨_, rfl⟩
  have lg1 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have kρ : (k : ℝ) ≤ ρ := by rw [hρ, rho]; linarith
  have lρ : Real.log m ≤ ρ := by rw [hρ, rho]; linarith
  have hx : M ≤ m := by omega
  have MM : (M : ℝ) ≤ m := by exact_mod_cast hx
  have M3 : 3 * m / 4 ≤ (M : ℝ) := by linarith
  have M0 : (0 : ℝ) < M := by linarith
  have hM2 : m ≤ 2 * M := by
    have : (m : ℝ) ≤ 2 * M := by linarith
    exact_mod_cast this
  -- the block size
  obtain ⟨h, hh⟩ : ∃ x, x = ⌊ξ * m⌋₊ := ⟨_, rfl⟩
  have h1 : (h : ℝ) ≤ ξ * m := by rw [hh]; exact Nat.floor_le (by positivity)
  have h2 : ξ * m / 2 ≤ h := by rw [hh]; linarith [Nat.lt_floor_add_one (ξ * m)]
  have h16 : ξ * m ≤ m / 16 := by
    have : ξ * m ≤ 1 / 16 * m := by gcongr
    linarith
  rw [← hmdef, ← hρ] at hW
  rw [mr] at hWm
  -- weights
  have C20 : 0 < C₂ := by rw [hC₂]; positivity
  have ρ1 : 1 ≤ ρ := k1r.trans kρ
  have W1 : 16 * C₂ / ξ * ρ + 16 * ρ ≤ W := by linarith
  have hWk : 16 * (k : ℝ) ≤ W := by
    have : 0 ≤ 16 * C₂ / ξ * ρ := by positivity
    linarith
  have hWk' : 16 * k ≤ W := by exact_mod_cast hWk
  obtain ⟨f, hf⟩ : ∃ x, x = W / 2 := ⟨_, rfl⟩
  have f1 : (f : ℝ) ≤ m / 4 := by
    have : 2 * f ≤ W := by omega
    have : (2 * f : ℝ) ≤ W := by exact_mod_cast this
    linarith
  have f2 : (W : ℝ) / 4 ≤ f := by
    have : W ≤ 4 * f := by omega
    have : (W : ℝ) ≤ 4 * f := by exact_mod_cast this
    linarith
  have hb1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ h := by linarith
    exact_mod_cast this
  have hb2 : r + 1 + 2 * h ≤ M := by
    have : (r : ℝ) + 1 + 2 * h ≤ M := by linarith
    exact_mod_cast this
  have hb3 : f + r + 1 ≤ M := by
    have : (f : ℝ) + r + 1 ≤ M := by linarith
    exact_mod_cast this
  have Mn : 0 < M := by exact_mod_cast M0
  obtain ⟨W', hW'⟩ : ∃ x, x = h * f / (4 * M) := ⟨_, rfl⟩
  have big : (Cw + 4) * ρ ≤ (h * f / M : ℝ) / 4 := by
    have y1 : ξ * m / 2 * (W / 4) / m ≤ (h * f / M : ℝ) := by gcongr
    have y2 : ξ * m / 2 * (W / 4) / m = ξ * W / 8 := by field_simp; ring
    have y3 : 16 * C₂ * ρ ≤ ξ * W := by
      have : ξ * (16 * C₂ / ξ * ρ + 16 * ρ) ≤ ξ * W := by gcongr
      have e : ξ * (16 * C₂ / ξ * ρ + 16 * ρ) = 16 * C₂ * ρ + ξ * (16 * ρ) := by field_simp
      have : 0 ≤ ξ * (16 * ρ) := by positivity
      linarith
    rw [y2] at y1
    have : 16 * C₂ * ρ = 32 * ((Cw + 4) * ρ) := by rw [hC₂]; ring
    linarith
  have W'1 : Cw * ρ ≤ W' := by
    have h4 : (h * f / M : ℝ) / 4 < W' + 1 := by
      have : h * f < 4 * M * (W' + 1) := by rw [hW']; exact Nat.lt_mul_div_succ _ (by omega)
      have : (h * f : ℝ) < 4 * M * (W' + 1) := by exact_mod_cast this
      rw [div_div, div_lt_iff₀ (by positivity)]; linarith
    nlinarith
  have W'2 : 4 * W' * M ≤ h * f := by
    have := Nat.div_mul_le_self (h * f) (4 * M)
    rw [← hW'] at this; linarith
  have fewc : (2 : ℝ) ^ (r + 1) * Real.exp (-((h * f / M : ℝ) / 4)) < 1 := by
    calc _ ≤ Real.exp ((r + 1 : ℕ) : ℝ) * Real.exp (-((Cw + 4) * ρ)) := by gcongr; exact pow_two_exp _
      _ = Real.exp ((r + 1 : ℕ) - (Cw + 4) * ρ) := by rw [← Real.exp_add]; congr 1
      _ < 1 := by
          rw [Real.exp_lt_one_iff]; push_cast
          have : 0 < Cw * ρ := by positivity
          linarith
  have cσ : Fintype.card {i : Fin (M + s) // i ∉ U} = M := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, cU]; omega
  let σ : Fin M ≃ {i // i ∉ U} := (Fintype.equivFinOfCardEq cσ).symm
  let R : Finset (Fin M) := univ.image (fun l => σ.symm ⟨ι l, (hι l).1⟩) ∪ {σ.symm ⟨i₀, hi₀⟩}
  let S : Finset (Finset (Fin M)) := {I | #I ≤ h}
  let pat : Fin M → Fin r → ℕ := fun i l => if (σ i : Fin (M + s)) = ι l then 1 else 0
  let I₁ : Finset (Fin M) → Finset (Fin M) → Finset (Fin M) := fun I₂ I₃ => (R ∪ I₂ ∪ I₃)ᶜ
  let G : Finset (Fin M) × Finset (Fin M) → Finset (Fin (M + s) → Fin n → Bool) := fun J =>
    if Disjoint (I₁ J.1 J.2) J.1 ∧ Disjoint (I₁ J.1 J.2) J.2 ∧ Disjoint J.1 J.2 ∧ #J.1 = h ∧ #J.2 = h ∧
      #(I₁ J.1 J.2) + #J.1 + #J.2 + (r + 1) = M then
      datum (r := r) (I₁ J.1 J.2 ∪ J.1 ∪ J.2)ᶜ J.1 pat n a c P σ w q W' else ∅
  have sub : piece n a c k W U P i₀ ι w q ⊆ (S ×ˢ S).biUnion G := by
    intro X hX
    obtain ⟨J₁, I₂, I₃, d1, d2, d3, c2, c3, cc, e, mem⟩ := piece_layout (W' := W') (h := h) (f := f) σ hi₀ hι
      (by omega) W'2 hb1 hb2 hb3 fewc hX
    subst e
    refine mem_biUnion.2 ⟨(I₂, I₃), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, c2.le⟩, mem_filter.2 ⟨mem_univ _, c3.le⟩⟩, ?_⟩
    simp only [G]
    rw [ite_eq_left ⟨d1, d2, d3, c2, c3, cc⟩]
    exact mem
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table (M + s) n | Reg a c X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  have ωe := weight_exp p0 p1' ha
  rw [← hω] at ωe
  have ω0 : 0 < ω := by rw [ωe]; positivity
  obtain ⟨Z, hZ⟩ : ∃ x, x = Tt * (Λ * ω ^ k₁ * (Real.exp (ε * n) * (Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s))) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  obtain ⟨H', hH'⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  rw [← hT, ← hH']
  rw [← hH'] at ωe
  have H0 : 0 ≤ H' := by rw [hH']; linarith [entropy_lower hη p1 p2]
  have hρ' : rho k (M + s) = ρ := by rw [hρ, hmdef]
  have Q00 : 0 ≤ Q := le_trans (by positivity) Q1
  have lMρ : 11 / η * Real.log M ≤ Q * ρ := by
    have : Real.log M ≤ ρ := (Real.log_le_log M0 MM).trans lρ
    have : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast Mn)
    have : 0 < 11 / η := by positivity
    gcongr
  have each : ∀ J ∈ S ×ˢ S, (#(G J) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ r * ((r + 2) * (Z * n ^ r * Real.exp (-((1 - 2 * δ) * n * r * H')))) := by
    rintro ⟨I₂, I₃⟩ -
    simp only [G]
    split_ifs with hc'
    · obtain ⟨d1, d2, d3, c2, c3, cc⟩ := hc'
      have HH := H (M + s) n k k₁ r M (by omega) mn k1 (by rw [mr]; exact k2) kr U P hP (by rw [cU]) (by omega)
        (by rw [mr]; linarith) p p1 p2 a c σ w q (I₁ I₂ I₃) I₂ I₃ d1 d2 d3 (by rw [mr, ← hh]; exact c2) (by rw [mr, ← hh]; exact c3) cc
        W' (by rw [hρ']; exact W'1) Z Z0 (by
          intro t v d vP sep good
          rw [hρ'] at sep
          rw [mr] at good
          obtain ⟨Ls, cL, hL⟩ := lists σ t v d
          have ss := sys M s n (by omega) mn p p1 p2 a c ha hc U P cU k₁s hP σ w hw q v vP d I₂ (Q * ρ) _ lMρ sep good
            (by
              intro X hX j
              obtain ⟨-, ⟨-, h5⟩, -⟩ := mem_filter.1 hX
              refine window_regular (c := c) (m := M + s) p0.le p1'.le hc σ (I₁ I₂ I₃) ?_ (fun i => X i j) (h5 j)
              rw [mr]
              have : (#(I₁ I₂ I₃) : ℝ) + h + h + (r + 1) = M := by rw [c2, c3] at cc; exact_mod_cast cc
              linarith) Λ Ls cL hL
          refine ss.trans (le_of_eq ?_)
          rw [hZ, hω, hT]; ring) pat
      have e2 : ((2 * (M + s) + 1 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by rw [hmdef]
      rw [e2, ← hH'] at HH
      exact HH
    · rw [card_empty, Nat.cast_zero]; positivity
  have cS : (#S : ℝ) ≤ Real.exp (ε * m) := by
    refine (few M h ?_).trans (by gcongr)
    calc (h : ℝ) ≤ ν / 2 * m := h1.trans (by gcongr)
      _ ≤ ν / 2 * (2 * M) := by gcongr; linarith
      _ = _ := by ring
  have n3 : (3 : ℝ) ≤ n := by linarith
  have en : (1 : ℝ) ≤ ε * n := by
    have : (⌈1 / ε⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ m)
    have := (Nat.le_ceil (1 / ε)).trans this
    rw [div_le_iff₀ hε] at this
    have : m * ε ≤ n * ε := by gcongr
    linarith
  have poly : ((2 * m + 1 : ℕ) : ℝ) ^ r * ((r : ℝ) + 2) * (n : ℝ) ^ r ≤ Real.exp (3 * ε * n * k) := by
    have l1 := hm₂ n (by omega)
    have en1 : (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log (by linarith)).symm
    have z1 : ((2 * m + 1 : ℕ) : ℝ) ≤ n ^ 2 := by push_cast; nlinarith
    have z2 : ((r : ℝ) + 2) ≤ Real.exp (r + 1) := by linarith [Real.add_one_le_exp ((r : ℝ) + 1)]
    have ln0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    calc _ ≤ ((n : ℝ) ^ 2) ^ r * Real.exp (r + 1) * n ^ r := by gcongr
      _ = Real.exp (r + 1) * (n : ℝ) ^ (3 * r) := by rw [← pow_mul]; ring
      _ = Real.exp (r + 1 + (3 * r : ℕ) * Real.log n) := by
          rw [Real.exp_add ((r : ℝ) + 1), Real.exp_natCast_mul, ← en1]
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          push_cast
          have w1 : (r : ℝ) * Real.log n ≤ k * (ε / 8 * n) := by gcongr; linarith
          have w2 : (k : ℝ) * 1 ≤ k * (ε * n) := by gcongr
          have : 0 ≤ (k : ℝ) * (ε * n) := by positivity
          linarith
  have ωk : ω ^ k₁ ≤ Real.exp (-((1 - 2 * δ) * n * k₁ * H')) := by
    rw [ωe, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    have : (1 - 2 * δ) * (n * k₁ * H') ≤ 1 * (n * k₁ * H') := by gcongr; linarith
    linarith
  have Zb : Z ≤ Tt * (Real.exp (-((1 - 2 * δ) * n * k₁ * H')) * (Real.exp (ε * n) * Real.exp (ε * n * k))) := by
    rw [hZ]
    calc _ = Tt * (ω ^ k₁ * (Real.exp (ε * n) * (Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s * Λ))) := by ring
      _ ≤ _ := by gcongr
  have krr : (k₁ : ℝ) + r = k := by exact_mod_cast kr
  calc (#(piece n a c k W U P i₀ ι w q) : ℝ) ≤ ∑ J ∈ S ×ˢ S, (#(G J) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _J ∈ S ×ˢ S, ((2 * m + 1 : ℕ) : ℝ) ^ r * ((r + 2) * (Z * n ^ r * Real.exp (-((1 - 2 * δ) * n * r * H')))) := sum_le_sum each
    _ = (#S * #S : ℝ) * ((((2 * m + 1 : ℕ) : ℝ) ^ r * ((r : ℝ) + 2) * (n : ℝ) ^ r) * Z * Real.exp (-((1 - 2 * δ) * n * r * H'))) := by
        rw [sum_const, nsmul_eq_mul, card_product]; push_cast; ring
    _ ≤ (Real.exp (ε * m) * Real.exp (ε * m)) * (Real.exp (3 * ε * n * k) *
          (Tt * (Real.exp (-((1 - 2 * δ) * n * k₁ * H')) * (Real.exp (ε * n) * Real.exp (ε * n * k)))) *
          Real.exp (-((1 - 2 * δ) * n * r * H'))) := by gcongr
    _ = Tt * Real.exp (ε * m + ε * m + 3 * ε * n * k + (-((1 - 2 * δ) * n * k₁ * H')) + (ε * n + ε * n * k) +
          (-((1 - 2 * δ) * n * r * H'))) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) Tt0
        have e : (1 - 2 * δ) * n * k * H' = (1 - 2 * δ) * n * k₁ * H' + (1 - 2 * δ) * n * r * H' := by rw [← krr]; ring
        have w1 : ε * m ≤ ε * n := by gcongr
        have w2 : ε * n * 1 ≤ ε * n * k := by gcongr
        rw [e]; linarith

end MarginGood
