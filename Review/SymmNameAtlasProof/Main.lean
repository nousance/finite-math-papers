module

public import Review.SymmNameFlatsProof.Main
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # The Atlas lemma -/

noncomputable section
namespace FiniteMath.SymmName
open Module

variable {K : Type} [Field K] {t : ℕ}

theorem atlas (𝒲 : Finset (AffineSubspace K (Fin t → K))) :
    ∃ 𝒮 : Finset (Submodule K (Fin t → K)), 𝒮.card ≤ 𝒲.card ∧
      ∀ W₀ ∈ 𝒲, (affineSpan K (cubeSet W₀)).direction ∈ 𝒮 ∧
        cost (affineSpan K (cubeSet W₀)).direction (affineSpan K (cubeSet W₀)) = 0 := by
  classical
  refine ⟨𝒲.image fun W₀ => (affineSpan K (cubeSet W₀)).direction, Finset.card_image_le,
    fun W₀ h => ⟨Finset.mem_image_of_mem _ h, ?_⟩⟩
  unfold cost loss excess dim
  rw [inf_idem]; ring

/-- A matrix with few nonzero entries of bounded size, from a list of positions and values. -/
def decode (A n : ℕ) (f : Fin n → (Fin t × Fin t) × Fin (2*A+1)) (i j : Fin t) : ℤ :=
  ∑ k, if (f k).1 = (i, j) then ((f k).2 : ℤ) - A else 0

theorem decode_exists (A n : ℕ) (ht : 0 < t) (M : Fin t → Fin t → ℤ) (hA : ∀ i j, |M i j| ≤ A)
    (hs : (Finset.univ.filter fun p : Fin t × Fin t => M p.1 p.2 ≠ 0).card ≤ n) :
    ∃ f : Fin n → (Fin t × Fin t) × Fin (2*A+1), decode A n f = M := by
  classical
  set s := Finset.univ.filter fun p : Fin t × Fin t => M p.1 p.2 ≠ 0 with hsdef
  let val : Fin t × Fin t → Fin (2*A+1) := fun p =>
    ⟨(M p.1 p.2 + A).toNat, by have := abs_le.1 (hA p.1 p.2); omega⟩
  have hval : ∀ p, ((val p : ℕ) : ℤ) - A = M p.1 p.2 := by
    intro p
    have := abs_le.1 (hA p.1 p.2)
    simp only [val]; omega
  obtain ⟨e⟩ : Nonempty (s ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let f : Fin n → (Fin t × Fin t) × Fin (2*A+1) := fun k =>
    if h : ∃ p, e p = k then (h.choose.1, val h.choose.1)
    else ((⟨0, ht⟩, ⟨0, ht⟩), ⟨A, by omega⟩)
  have hf1 : ∀ p : s, f (e p) = (p.1, val p.1) := by
    intro p
    have h : ∃ p', e p' = e p := ⟨p, rfl⟩
    simp only [f, dif_pos h, e.injective h.choose_spec]
  have hf2 : ∀ k, (¬ ∃ p, e p = k) → ((f k).2 : ℤ) - A = 0 := by
    intro k h
    simp only [f, dif_neg h]; simp
  refine ⟨f, ?_⟩
  funext i j
  unfold decode
  by_cases hp : (i, j) ∈ s
  · rw [Finset.sum_eq_single (e ⟨(i, j), hp⟩)]
    · rw [hf1]; simp only [if_true]; exact hval (i, j)
    · intro k _ hk
      by_cases h : ∃ p, e p = k
      · obtain ⟨p, rfl⟩ := h
        rw [hf1, if_neg]
        rintro he
        exact hk (congrArg e (Subtype.ext he))
      · rw [hf2 k h, ite_self]
    · simp
  · have hM : M i j = 0 := by simpa [hsdef] using hp
    rw [hM]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : ∃ p, e p = k
    · obtain ⟨p, rfl⟩ := h
      rw [hf1, if_neg]
      rintro he
      exact hp (he ▸ p.2)
    · rw [hf2 k h, ite_self]

/-- The rational flat of an integer system with `t` rows. -/
def sysFlat (M : Fin t → Fin t → ℤ) (b : Fin t → ℤ) : Set (Fin t → ℚ) :=
  {x | ∀ i, ∑ j, (M i j : ℚ) * x j = b i}

/-- The code of a sparse system with bounded right side. -/
abbrev SysCode (t A n : ℕ) : Type :=
  (Fin n → (Fin t × Fin t) × Fin (2*A+1)) × (Fin t → Fin (2*(A*t)+1))

def sysOf (A n : ℕ) (c : SysCode t A n) : Set (Fin t → ℚ) :=
  sysFlat (decode A n c.1) fun i => ((c.2 i : ℕ) : ℤ) - (A*t : ℕ)

theorem system_code (A n : ℕ) (ht : 0 < t) {R : ℕ} (M : Matrix (Fin R) (Fin t) ℤ) (b : Fin R → ℚ)
    (hA : ∀ i j, |M i j| ≤ A)
    (hs : (Finset.univ.filter fun p : Fin R × Fin t => M p.1 p.2 ≠ 0).card ≤ n)
    (x₀ : Fin t → ℚ) (hx₀ : ∀ i, x₀ i = 0 ∨ x₀ i = 1)
    (hb : (M.map (Int.cast : ℤ → ℚ)).mulVec x₀ = b) :
    ∃ c : SysCode t A n, sysOf A n c = {x | (M.map (Int.cast : ℤ → ℚ)).mulVec x = b} := by
  classical
  let r : Fin R → Fin t → ℚ := fun i j => (M i j : ℚ)
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℚ r
  have : Finite κ := hli.finite
  let := Fintype.ofFinite κ
  have hc : Fintype.card κ ≤ t := by simpa using hli.fintype_card_le_finrank
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin t) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let M' : Fin t → Fin t → ℤ := fun i j => if h : ∃ k, e k = i then M (a h.choose) j else 0
  have hM1 : ∀ k j, M' (e k) j = M (a k) j := by
    intro k j
    have h : ∃ k', e k' = e k := ⟨k, rfl⟩
    simp only [M', dif_pos h, e.injective h.choose_spec]
  have hM2 : ∀ i, (¬ ∃ k, e k = i) → ∀ j, M' i j = 0 := by
    intro i h j; simp only [M', dif_neg h]
  have hA' : ∀ i j, |M' i j| ≤ A := by
    intro i j
    by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h; rw [hM1]; exact hA _ _
    · rw [hM2 i h]; simp
  have hs' : (Finset.univ.filter fun p : Fin t × Fin t => M' p.1 p.2 ≠ 0).card ≤ n := by
    let S := Finset.univ.filter fun q : κ × Fin t => M (a q.1) q.2 ≠ 0
    have h1 : (Finset.univ.filter fun p : Fin t × Fin t => M' p.1 p.2 ≠ 0) ⊆
        S.image fun q => (e q.1, q.2) := by
      rintro ⟨i, j⟩ hij
      have hij := (Finset.mem_filter.1 hij).2
      by_cases h : ∃ k, e k = i
      · obtain ⟨k, rfl⟩ := h
        refine Finset.mem_image.2 ⟨(k, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [← hM1]; exact hij
      · exact absurd (hM2 i h j) hij
    refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_trans ?_ hs))
    refine Finset.card_le_card_of_injOn (fun q => (a q.1, q.2)) (fun q hq => ?_) ?_
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2⟩)
    · rintro ⟨k, j⟩ _ ⟨k', j'⟩ _ h
      simp only [Prod.mk.injEq] at h
      rw [ha h.1, h.2]
  obtain ⟨f, hf⟩ := decode_exists A n ht M' hA' hs'
  let y : Fin t → ℤ := fun j => if x₀ j = 1 then 1 else 0
  have hy : ∀ j, (y j : ℚ) = x₀ j := by
    intro j
    simp only [y]
    rcases hx₀ j with h | h <;> simp [h]
  let c : Fin t → ℤ := fun i => ∑ j, M' i j * y j
  have hcb : ∀ i, |c i| ≤ (A*t : ℕ) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |M' i j * y j| ≤ ∑ _j : Fin t, (A:ℤ) := Finset.sum_le_sum fun j _ => by
          have h1 := hA' i j
          simp only [y]
          split_ifs
          · simpa using h1
          · simp
      _ = (A*t : ℕ) := by simp [mul_comm]
  have hrow : ∀ (x : Fin t → ℚ), (∀ i, ∑ j, (M' i j : ℚ) * x j = c i) ↔
      (M.map (Int.cast : ℤ → ℚ)).mulVec x = b := by
    intro x
    have hc' : ∀ i, (c i : ℚ) = ∑ j, (M' i j : ℚ) * x₀ j := by
      intro i; simp only [c]; push_cast; simp only [hy]
    have e1 : (M.map (Int.cast : ℤ → ℚ)).mulVec x = b ↔ ∀ i, r i ⬝ᵥ (x - x₀) = 0 := by
      rw [← hb, funext_iff]
      refine forall_congr' fun i => ?_
      rw [dotProduct_sub, sub_eq_zero]; rfl
    have e2 : (∀ i, ∑ j, (M' i j : ℚ) * x j = c i) ↔ ∀ k, r (a k) ⬝ᵥ (x - x₀) = 0 := by
      constructor
      · intro h k
        have := h (e k)
        rw [hc'] at this
        simp only [hM1] at this
        rw [dotProduct_sub, sub_eq_zero]; exact this
      · intro h i
        rw [hc']
        by_cases hi : ∃ k, e k = i
        · obtain ⟨k, rfl⟩ := hi
          have := h k
          simp only [hM1]
          rw [dotProduct_sub, sub_eq_zero] at this; exact this
        · simp [hM2 i hi]
    rw [e1, e2]
    refine ⟨fun h i => ?_, fun h k => h (a k)⟩
    have hi : r i ∈ Submodule.span ℚ (Set.range (r ∘ a)) := by
      rw [hsp]; exact Submodule.subset_span ⟨i, rfl⟩
    generalize r i = w at hi ⊢
    induction hi using Submodule.span_induction with
    | mem v hv => obtain ⟨k, rfl⟩ := hv; exact h k
    | zero => simp
    | add v w _ _ hv hw => rw [add_dotProduct, hv, hw, add_zero]
    | smul q v _ hv => rw [smul_dotProduct, hv, smul_zero]
  refine ⟨(f, fun i => ⟨(c i + (A*t : ℕ)).toNat, by have := abs_le.1 (hcb i); omega⟩), ?_⟩
  ext x
  refine Iff.trans ?_ (hrow x)
  change (∀ i, ∑ j, (decode A n f i j : ℚ) * x j =
    ((((c i + (A*t : ℕ)).toNat : ℤ) - (A*t : ℕ) : ℤ) : ℚ)) ↔ _
  rw [hf]
  refine forall_congr' fun i => ?_
  have h1 : ((c i + (A*t : ℕ)).toNat : ℤ) - (A*t : ℕ) = c i := by
    have := abs_le.1 (hcb i); omega
  rw [h1]

theorem card_sysCode (t A n : ℕ) :
    Fintype.card (SysCode t A n) = (t*t*(2*A+1))^n * (2*(A*t)+1)^t := by
  simp [SysCode, Fintype.card_prod]

theorem log_small (δ : ℝ) (hδ : 0 < δ) : ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → Real.logb 2 t ≤ δ * t := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
    (show 0 < δ * Real.log 2 by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity)
  obtain ⟨t₀, h₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max t₀ 1, fun t ht => ?_⟩
  have h1 := h₀ t ((le_max_left _ _).trans ht)
  have h2 : (1:ℝ) ≤ t := by exact_mod_cast (le_max_right _ _).trans ht
  simp only [Function.comp, id, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h2),
    abs_of_nonneg (show (0:ℝ) ≤ t by linarith)] at h1
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold Real.logb
  rw [div_le_iff₀ hl]; linarith

theorem atlas_sparse (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ 𝒮 : Finset (Submodule ℚ (Fin t → ℚ)),
      Real.logb 2 𝒮.card ≤ ε * (t:ℝ)^2 ∧
      ∀ (R : ℕ) (M : Matrix (Fin R) (Fin t) ℤ) (b : Fin R → ℚ) (W₀ : AffineSubspace ℚ (Fin t → ℚ)),
        (∀ i j, |M i j| ≤ A) →
        ((Finset.univ.filter fun p : Fin R × Fin t => M p.1 p.2 ≠ 0).card : ℝ) ≤
          δ * (t:ℝ)^2 / Real.logb 2 t →
        (∀ x, x ∈ W₀ ↔ (M.map (Int.cast : ℤ → ℚ)).mulVec x = b) →
        (cubeSet W₀).Nonempty →
          (affineSpan ℚ (cubeSet W₀)).direction ∈ 𝒮 ∧
          cost (affineSpan ℚ (cubeSet W₀)).direction (affineSpan ℚ (cubeSet W₀)) = 0 := by
  classical
  obtain ⟨t₁, h₁⟩ := log_small (ε/4) (by positivity)
  refine ⟨ε/6, by positivity, max t₁ (2*A+2), fun t ht => ?_⟩
  have ht1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have ht2 : 2*A+2 ≤ t := (le_max_right _ _).trans ht
  have hl2 : 1 ≤ Real.logb 2 t := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < t)), Real.rpow_one]
    exact_mod_cast (by omega : 2 ≤ t)
  set n := ⌊ε/6 * (t:ℝ)^2 / Real.logb 2 t⌋₊ with hn
  have hn' : (n:ℝ) * Real.logb 2 t ≤ ε/6 * (t:ℝ)^2 := by
    rw [← le_div_iff₀ (by linarith)]
    exact Nat.floor_le (by positivity)
  let 𝒲 : Finset (Submodule ℚ (Fin t → ℚ)) := Finset.univ.image fun c : SysCode t A n =>
    vectorSpan ℚ ({x | x ∈ sysOf A n c ∧ ∀ i, x i = 0 ∨ x i = 1})
  refine ⟨𝒲, ?_, ?_⟩
  · have c1 : 𝒲.card ≤ (t^3)^n * (t^2)^t := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, card_sysCode]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (Nat.pow_le_pow_left ?_ _)
      · rw [pow_succ, pow_two]; exact Nat.mul_le_mul_left _ (by omega)
      · obtain ⟨u, rfl⟩ : ∃ u, t = u + (2*A+2) := ⟨t - (2*A+2), by omega⟩
        nlinarith
    have tp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have c2 : (𝒲.card : ℝ) ≤ (t:ℝ)^(3*n+2*t) := by
      have : 𝒲.card ≤ t^(3*n+2*t) := by rw [pow_add, pow_mul, pow_mul]; exact c1
      exact_mod_cast this
    have c3 : (0:ℝ) < 𝒲.card := by
      have : Nonempty (SysCode t A n) := ⟨(fun _ => ((⟨0, by omega⟩, ⟨0, by omega⟩), 0), fun _ => 0)⟩
      exact_mod_cast Finset.card_pos.2 (Finset.univ_nonempty.image _)
    have c4 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) c3 c2
    rw [Real.logb_pow] at c4
    have c5 := h₁ t ht1
    push_cast at c4
    nlinarith
  · intro R M b W₀ hA hs hW hne
    have hsn := Nat.le_floor hs
    obtain ⟨x₀, hx₀, hx₀c⟩ := hne
    obtain ⟨c, hc⟩ := system_code A n (by omega) M b hA hsn x₀ hx₀c ((hW x₀).1 hx₀)
    have hset : ({x | x ∈ sysOf A n c ∧ ∀ i, x i = 0 ∨ x i = 1} : Set (Fin t → ℚ)) = cubeSet W₀ := by
      ext x
      simp only [cubeSet, Set.mem_setOf_eq, hW, hc]
    refine ⟨?_, ?_⟩
    · rw [direction_affineSpan, ← hset]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
    · unfold cost loss excess dim
      rw [inf_idem]; ring

end FiniteMath.SymmName
