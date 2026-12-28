module

public import Review.MarginEntropyProof.Thin

@[expose] public section

/-! # Counting over all classes

Paper 8, Section 11.3: orders, ranks on the grid and flags of the bad groups. -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped Classical

/-- The error of one step in terms of a bound for the number of bad lines. -/
def errorBound (c ζ δ w β : ℝ) (m n b u v : ℕ) : ℝ :=
  (m + n) + (u * b) * (v * b) + 2 * (c * δ) + β * n + m * β + (v * b) * ((2 * c + 1) * ζ * n) + w

theorem all_classes {ℓ : ℕ} [Fact ℓ.Prime] {m n b J u v : ℕ} {p ζ δ β : ℝ}
    {η w : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η) (b0 : 0 < b) (ζ0 : 0 ≤ ζ)
    (δ0 : 0 ≤ δ) (w0 : 0 ≤ w) (β0 : 0 ≤ β)
    (uv : u ≤ v) (hm : J * (u * b) ≤ m) (hn : J * (v * b) ≤ n) (mn : m ≤ n)
    (HL : ∀ R ≤ n, ∀ V : Matrix (Fin R) (Fin R) (ZMod ℓ), IsUnit V → ∀ u' v' : ℕ, u' * b ≤ n → v' * b ≤ n →
      (#{L : (Fin u' → Fin b → Fin R → Bool) × (Fin v' → Fin R → Fin b → Bool) |
          (∀ i, Balanced p ζ n (L.1 i)) ∧ (∀ j, Balanced p ζ n fun i k => L.2 j k i) ∧
            ∀ i j, Compatible V (L.2 j) (L.1 i)} : ℝ) ≤
        Real.exp (b * max u' v' * (R * Real.binEntropy p + (2 * Real.log (1 / η) + 1) * ζ * n) + w))
    {r₀ : ℕ} {D : ℕ} (D0 : 0 < D) (DJ : D ≤ J)
    (F : Finset (Fin m → Fin n → Bool)) (hr : ∀ A ∈ F, (realMat A).rank ≤ r₀)
    (ord : ∀ A ∈ F, ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      (∀ l ≤ J, ∑ i, |(#{j ∈ pre (l * (v * b)) | A (σ i) (τ j) = true} : ℝ) - p * #(pre (m := n) (l * (v * b)))| ≤ δ) ∧
      (∀ k ≤ J, ∑ j, |(#{i ∈ pre (k * (u * b)) | A (σ i) (τ j) = true} : ℝ) - p * #(pre (m := m) (k * (u * b)))| ≤ δ) ∧
      (#(badLines b (J * u) p (ζ * n) fun i j => A (σ i) (τ j)) : ℝ) ≤ β ∧
      (#(badLines b (J * v) p (ζ * n) fun j i => A (σ i) (τ j)) : ℝ) ≤ β) :
    (#F : ℝ) ≤ (n : ℝ) ^ n * n ^ n * (m + 1) ^ ((J + 1) * (J + 1)) * 2 ^ m * 2 ^ n *
      Real.exp (n * r₀ * Real.binEntropy p + n * (m / D) + J * errorBound (Real.log (1 / η)) ζ δ w β m n b u v +
      (m - (J - D) * (u * b)) * n + m * (n - J * (v * b))) := by
  have cle : (0 : ℝ) ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have ex : ∀ A : Fin m → Fin n → Bool, ∃ στ : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), A ∈ F →
      (∀ l ≤ J, ∑ i, |(#{j ∈ pre (l * (v * b)) | A (στ.1 i) (στ.2 j) = true} : ℝ) - p * #(pre (m := n) (l * (v * b)))| ≤ δ) ∧
      (∀ k ≤ J, ∑ j, |(#{i ∈ pre (k * (u * b)) | A (στ.1 i) (στ.2 j) = true} : ℝ) - p * #(pre (m := m) (k * (u * b)))| ≤ δ) ∧
      (#(badLines b (J * u) p (ζ * n) fun i j => A (στ.1 i) (στ.2 j)) : ℝ) ≤ β ∧
      (#(badLines b (J * v) p (ζ * n) fun j i => A (στ.1 i) (στ.2 j)) : ℝ) ≤ β := by
    intro A
    by_cases hA : A ∈ F
    · obtain ⟨σ, τ, h⟩ := ord A hA; exact ⟨(σ, τ), fun _ => h⟩
    · exact ⟨1, fun h => absurd h hA⟩
  choose s hs using ex
  let P : (Fin m → Fin n → Bool) → Fin m → Fin n → Bool := fun A i j => A ((s A).1 i) ((s A).2 j)
  have rkm : ∀ A (k l : ℕ), (rect (pre (k * (u * b))) (pre (l * (v * b))) (toMat ℓ (P A))).rank < m + 1 := by
    intro A k l; exact Nat.lt_succ_of_le ((rank_le_card_height _).trans (by simp))
  let Φ : (Fin m → Fin n → Bool) → (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) × (Fin (J + 1) → Fin (J + 1) → Fin (m + 1)) ×
      Finset (Fin m) × Finset (Fin n) := fun A =>
    (s A, fun k l => ⟨_, rkm A k l⟩, badLines b (J * u) p (ζ * n) (P A), badLines b (J * v) p (ζ * n) fun j i => P A i j)
  set E : ℝ := Real.exp (n * r₀ * Real.binEntropy p + n * (m / D) + J * errorBound (Real.log (1 / η)) ζ δ w β m n b u v +
      (m - (J - D) * (u * b)) * n + m * (n - J * (v * b))) with hE
  have fib : ∀ T, (#{A ∈ F | Φ A = T} : ℝ) ≤ E := by
    rintro ⟨στ, r, br, bc⟩
    rcases ({A ∈ F | Φ A = (στ, r, br, bc)} : Finset _).eq_empty_or_nonempty with h0 | ⟨A₁, hA₁⟩
    · rw [h0]; simp only [card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le
    set 𝒯 := ({A ∈ F | Φ A = (στ, r, br, bc)} : Finset _) with h𝒯
    have get : ∀ A ∈ 𝒯, A ∈ F ∧ s A = στ ∧ (∀ k l : Fin (J + 1), (rect (pre (k * (u * b))) (pre (l * (v * b))) (toMat ℓ (P A))).rank = r k l) ∧
        badLines b (J * u) p (ζ * n) (P A) = br ∧ (badLines b (J * v) p (ζ * n) fun j i => P A i j) = bc := by
      intro A hA
      obtain ⟨a1, a2⟩ := mem_filter.1 hA
      simp only [Φ, Prod.mk.injEq] at a2
      obtain ⟨c1, c2, c3, c4⟩ := a2
      exact ⟨a1, c1, fun k l => congrArg Fin.val (congrFun (congrFun c2 k) l), c3, c4⟩
    have inj : Set.InjOn P 𝒯 := by
      intro A hA B hB hAB
      have sA := (get A hA).2.1
      have sB := (get B hB).2.1
      funext i j
      have := congrFun (congrFun hAB (στ.1.symm i)) (στ.2.symm j)
      simpa [P, sA, sB] using this
    rw [← card_image_of_injOn inj]
    have cb := class_bound (ρ := fun k l => if h : k < J + 1 ∧ l < J + 1 then (r ⟨k, h.1⟩ ⟨l, h.2⟩ : ℕ) else 0)
      (badr := br) (badc := bc) hη hη1 h1 h2 b0 ζ0 δ0 w0 uv hm hn mn HL (𝒯.image P) (by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
        obtain ⟨a1, a2, a3, a4, a5⟩ := get A hA
        obtain ⟨d1, d2, -, -⟩ := hs A a1
        refine ⟨d1, d2, ?_, ?_, ?_⟩
        · intro a ha
          by_cases h : ∑ j, |(#{i ∈ grp b a | P A i j = true} : ℝ) / b - p| ≤ ζ * n
          · exact Or.inr h
          · left; rw [← a4]; intro i hi
            have e := (mem_filter.1 hi).2
            refine mem_filter.2 ⟨mem_univ _, by rw [e]; exact ha, by rw [e]; exact h⟩
        · intro a ha
          by_cases h : ∑ i, |(#{j ∈ grp b a | P A i j = true} : ℝ) / b - p| ≤ ζ * n
          · exact Or.inr h
          · left; rw [← a5]; intro i hi
            have e := (mem_filter.1 hi).2
            refine mem_filter.2 ⟨mem_univ _, by rw [e]; exact ha, by rw [e]; exact h⟩
        · intro k hk l hl
          rw [dite_eq_left ⟨Nat.lt_succ_of_le hk, Nat.lt_succ_of_le hl⟩]
          exact a3 ⟨k, Nat.lt_succ_of_le hk⟩ ⟨l, Nat.lt_succ_of_le hl⟩) (r₀ := r₀) (by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
        have a1 : toMat ℓ (P A) = (toMat ℓ A).submatrix (s A).1 (s A).2 := by ext i j; rfl
        rw [a1]
        exact (rank_submatrix_le _ _ _).trans ((rank_reduce A).trans (hr A (get A hA).1))) D0 DJ
    refine cb.trans (Real.exp_le_exp.2 ?_)
    have b1 : (#br : ℝ) ≤ β := by
      have := (hs A₁ (get A₁ hA₁).1).2.2.1
      rw [← (get A₁ hA₁).2.2.2.1]; exact this
    have b2 : (#bc : ℝ) ≤ β := by
      have := (hs A₁ (get A₁ hA₁).1).2.2.2
      rw [← (get A₁ hA₁).2.2.2.2]; exact this
    have : stepError η ζ δ w m n b u v #br #bc ≤ errorBound (Real.log (1 / η)) ζ δ w β m n b u v := by
      unfold stepError errorBound; gcongr
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    linarith
  rw [card_eq_sum_card_fiberwise (f := Φ) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  refine (sum_le_sum fun T _ => fib T).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_finset]
  have f1 : m.factorial ≤ n ^ n := (Nat.factorial_le mn).trans (Nat.factorial_le_pow n)
  have f2 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have f3 : m.factorial * n.factorial * (((m + 1) ^ (J + 1)) ^ (J + 1) * (2 ^ m * 2 ^ n)) ≤
      n ^ n * n ^ n * (m + 1) ^ ((J + 1) * (J + 1)) * 2 ^ m * 2 ^ n := by
    rw [← pow_mul]
    calc _ ≤ n ^ n * n ^ n * ((m + 1) ^ ((J + 1) * (J + 1)) * (2 ^ m * 2 ^ n)) := by gcongr
      _ = _ := by ring
  exact_mod_cast f3

end MarginEntropy
