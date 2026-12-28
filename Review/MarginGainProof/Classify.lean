module

public import Review.MarginGainProof.Links

@[expose] public section

/-! # Classification of the local relations

Lemma 14.2, third step: outside a set of tables with an extra factor exp(-cn), k independent
relations on few rows come from a forest of k links. -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood Module
open scoped Classical

/-- Dual relations read off from a small table. -/
def Choice {ι : Type} [Fintype ι] {e : ℕ} (k : ℕ) (B : ι → Fin (e + 1) → Bool) (P : Fin k ↪ ι) (l : Fin k → ι → ℚ) : Prop :=
  (∀ b, l b ∈ rel B) ∧ ∀ b b', l b (P b') = if b = b' then 1 else 0

/-- The constants of the relations. -/
def konst {ι : Type} [Fintype ι] {e k : ℕ} (B : ι → Fin (e + 1) → Bool) (l : Fin k → ι → ℚ) (b : Fin k) : ℚ :=
  ∑ i, if B i 0 then l b i else 0

/-- Some relation has two free inputs. -/
def Two {ι : Type} {k : ℕ} (P : Fin k ↪ ι) (l : Fin k → ι → ℚ) : Prop :=
  ∃ b, ∃ i₁ i₂, i₁ ≠ i₂ ∧ (∀ b', i₁ ≠ P b') ∧ (∀ b', i₂ ≠ P b') ∧ l b i₁ ≠ 0 ∧ l b i₂ ≠ 0

/-- For fixed U and fixed values on a few columns the rows of U satisfy known relations. -/
lemma small_event {ι : Type} [Fintype ι] {η p : ℝ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (n a k e : ℕ) (B : ι → Fin (e + 1) → Bool) :
    ∃ Ev : Finset (ι → Fin n → Bool),
      (#Ev : ℝ) * MarginLower.rowWeight p n a ^ Fintype.card ι ≤ (1 - η ^ 2) ^ n * MarginLower.rowWeight p n a ^ k ∧
      ∀ (A : ι → Fin n → Bool) (g : Fin (e + 1) → Fin n), (∀ i, ∑ j, (A i j).toNat = a) → k ≤ finrank ℚ (rel A) →
        (∀ i j, B i j = A i (g j)) →
        (∀ l : ι → ℚ, ∀ q, (∀ j, ∑ i, (if A i (g j) then l i else 0) = q) → ∀ j, ∑ i, (if A i j then l i else 0) = q) →
          A ∈ Ev ∨ ∃ (P : Fin k ↪ ι) (l : Fin k → ι → ℚ) (q : Fin k → ℚ), (∀ b b', l b (P b') = if b = b' then 1 else 0) ∧
            (∀ b j, ∑ i, (if A i j then l b i else 0) = q b) ∧ ¬ Two P l := by
  have ω0 : 0 ≤ MarginLower.rowWeight p n a := by
    have : 0 ≤ p := by linarith
    have : 0 ≤ 1 - p := by linarith
    unfold MarginLower.rowWeight; positivity
  have η1 : 0 ≤ 1 - η ^ 2 := by nlinarith
  have sat : ∀ (P : Fin k ↪ ι) (l : Fin k → ι → ℚ), Choice k B P l → ∀ (A : ι → Fin n → Bool) (g : Fin (e + 1) → Fin n),
      (∀ i j, B i j = A i (g j)) →
      (∀ l : ι → ℚ, ∀ q, (∀ j, ∑ i, (if A i (g j) then l i else 0) = q) → ∀ j, ∑ i, (if A i j then l i else 0) = q) →
        ∀ b j, ∑ i, (if A i j then l b i else 0) = konst B l b := by
    intro P l ch A g hB hg b
    obtain ⟨q', hq'⟩ := ch.1 b
    have : q' = konst B l b := (hq' 0).symm
    apply hg
    intro j
    rw [← this, ← hq' j]
    simp only [hB]
  have big : ∀ (A : ι → Fin n → Bool) (g : Fin (e + 1) → Fin n), k ≤ finrank ℚ (rel A) → (∀ i j, B i j = A i (g j)) →
      k ≤ finrank ℚ (rel B) := by
    intro A g h hB
    refine h.trans (Submodule.finrank_mono ?_)
    rintro l ⟨q, hq⟩
    refine ⟨q, fun j => ?_⟩
    simp only [hB]; exact hq _
  by_cases hB : k ≤ finrank ℚ (rel B)
  · obtain ⟨P, l, ch1, ch2⟩ := dual_family k (rel B) hB
    by_cases two : Two P l
    · obtain ⟨b, i₁, i₂, h, f1, f2, h1, h2⟩ := two
      refine ⟨_, relation_count hη p1 p2 n a k P l ch2 (konst B l) b h f1 f2 h1 h2, ?_⟩
      intro A g r hk hA hg
      exact Or.inl (mem_filter.2 ⟨mem_univ _, r, sat P l ⟨ch1, ch2⟩ A g hA hg⟩)
    · refine ⟨∅, by rw [card_empty, Nat.cast_zero, zero_mul]; positivity, ?_⟩
      intro A g r hk hA hg
      exact Or.inr ⟨P, l, konst B l, ch2, sat P l ⟨ch1, ch2⟩ A g hA hg, two⟩
  · refine ⟨∅, by rw [card_empty, Nat.cast_zero, zero_mul]; positivity, ?_⟩
    intro A g _ hk hA _
    exact absurd (big A g hk hA) hB

theorem classify {η : ℝ} (hη : 0 < η) {k : ℕ} (k1 : 1 ≤ k) :
    ∃ c₀ > (0 : ℝ), ∃ α > (0 : ℝ), ∃ m₀ : ℕ, ∀ m n W : ℕ, m₀ ≤ m → m ≤ n →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ((k * W + 1 : ℕ) : ℝ) ^ 2 ≤ α * m → (W : ℝ) ≤ α * m / Real.log m →
          (#{X : Table m n | Reg a c X ∧ LocalRel k W X ∧ ¬ Forest p k X} : ℝ) ≤
            (#{X : Table m n | Reg a c X} : ℝ) * Real.exp (-(k * n * Real.binEntropy p) - c₀ * n) := by
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨ε, hε'⟩ : ∃ x, x = η ^ 2 / (10 * (k + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε']; positivity
  have εk : 10 * (ε * (k + 1)) = η ^ 2 := by rw [hε']; field_simp
  obtain ⟨M₁, EX⟩ := expose hη hε
  obtain ⟨M₂, RA⟩ := rest_any hη hε
  obtain ⟨-, -, -, ν₀, ν00, few⟩ := small_entropy hε
  obtain ⟨α₂, α20, m₃, S1⟩ := scale_first hε (show 0 < min ν₀ (1 / 2) by positivity) one_pos k
  refine ⟨η ^ 2 / 2, by positivity, min ε α₂, by positivity, max (max (2 * M₁) (2 * M₂)) (max m₃ 3), ?_⟩
  intro m n W hm mn p p1 p2 a c ha hc W1 W2
  have m1 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have nr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have n0 : (0 : ℝ) < n := by linarith
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  have a0 : 0 < a := by
    have : (0 : ℝ) < a := by rw [ha]; positivity
    exact_mod_cast this
  have an : a < n := by
    have : (a : ℝ) < n := by rw [ha]; exact mul_lt_of_lt_one_left n0 p1'
    exact_mod_cast this
  have lg0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have W2b : (W : ℝ) ≤ α₂ * m / Real.log m := W2.trans (by gcongr; exact min_le_right _ _)
  have WW := Nat.le_floor W2b
  have W1b : ((k * W + 1 : ℕ) : ℝ) ^ 2 ≤ ε * n := W1.trans (by gcongr; exact min_le_left _ _)
  obtain ⟨-, -, -, w4, -⟩ := S1 m n k k 0 m _ (by omega) mn k1 le_rfl le_rfl rfl (Nat.zero_le _) (by omega)
  have w5 : ((k * W : ℕ) : ℝ) ≤ min ν₀ (1 / 2) * m := le_trans (by exact_mod_cast Nat.mul_le_mul_left _ WW) w4
  have fewu : (#{s : Finset (Fin m) | #s ≤ k * W} : ℝ) ≤ Real.exp (ε * m) :=
    few m (k * W) (w5.trans (by gcongr; exact min_le_left _ _))
  have half : 2 * (k * W) ≤ m := by
    have : ((k * W : ℕ) : ℝ) ≤ 1 / 2 * m := w5.trans (by gcongr; exact min_le_right _ _)
    have : (2 * (k * W : ℕ) : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨Tt, hT⟩ : ∃ x, x = (#{X : Table m n | Reg a c X} : ℝ) := ⟨_, rfl⟩
  have Tt0 : 0 ≤ Tt := by rw [hT]; positivity
  obtain ⟨H, hH⟩ : ∃ x, x = Real.binEntropy p := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ x, x = MarginLower.rowWeight p n a := ⟨_, rfl⟩
  have ωe : ω = Real.exp (-(n * H)) := by rw [hω, hH]; exact weight_exp p0 p1' ha
  have ω0 : 0 < ω := by rw [ωe]; positivity
  have x2 : ω ^ k = Real.exp (-(k * n * H)) := by rw [ωe, ← Real.exp_natCast_mul]; congr 1; ring
  obtain ⟨B₀, hB₀⟩ : ∃ x, x = Tt * Real.exp (-(k * n * H) - η ^ 2 * n + (2 * (ε * n) + ε * n * k)) := ⟨_, rfl⟩
  have B0 : 0 ≤ B₀ := by rw [hB₀]; positivity
  choose Ev cEv mEv using fun (U : Finset (Fin m)) (B : {i // i ∈ U} → Fin (#U + 1) → Bool) =>
    small_event (ι := {i // i ∈ U}) hη p1 p2 n a k #U B
  let G : (U : Finset (Fin m)) → ({i // i ∈ U} → Fin (#U + 1) → Bool) → Finset (Table m n) := fun U B =>
    univ.filter fun X => Reg a c X ∧ inner U X ∈ Ev U B
  have each : ∀ U : Finset (Fin m), #U ≤ k * W → ∀ B, (#(G U B) : ℝ) ≤ B₀ := by
    intro U cU B
    obtain ⟨M, hM⟩ : ∃ x, x = m - #U := ⟨_, rfl⟩
    have Me : M + #U = m := by omega
    have cσ : Fintype.card {i : Fin m // i ∉ U} = M := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; omega
    let σ : Fin M ≃ {i // i ∉ U} := (Fintype.equivFinOfCardEq cσ).symm
    have g := EX m M #U n Me (by omega) mn p p1 p2 a c ha hc U σ (Ev U B) (fun _ => Always) (Real.exp (ε * n)) (Real.exp_pos _).le
      (fun A _ _ => RA M n (by omega) (by omega) p p1 p2 a _ Always)
    obtain ⟨-, -, -, -, g5⟩ := S1 m n k k #U M _ (by omega) mn k1 le_rfl le_rfl rfl (cU.trans (Nat.mul_le_mul_left _ WW)) Me
    have cE := cEv U B
    rw [Fintype.card_coe, ← hω, x2] at cE
    rw [← hT, ← hω] at g
    have sub : (#(G U B) : ℝ) ≤ #{X : Table m n | Reg a c X ∧ inner U X ∈ Ev U B ∧ Always (outer σ X)} := by
      refine Nat.cast_le.2 (card_le_card fun X hX => ?_)
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨mem_univ _, h1, h2, trivial⟩
    refine sub.trans (g.trans ?_)
    rw [hB₀]
    refine mul_le_mul_of_nonneg_left ?_ Tt0
    have e1 : (1 - η ^ 2) ^ n ≤ Real.exp (-(η ^ 2 * n)) := by
      have h1 : 1 - η ^ 2 ≤ Real.exp (-η ^ 2) := by linarith [Real.add_one_le_exp (-η ^ 2)]
      have h0 : 0 ≤ 1 - η ^ 2 := by nlinarith
      calc _ ≤ Real.exp (-η ^ 2) ^ n := by gcongr
        _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
    calc _ ≤ (Real.exp (-(η ^ 2 * n)) * Real.exp (-(k * n * H))) * Real.exp (ε * n) * (Real.exp (ε * n) * Real.exp (ε * n * k)) := by
          have cE' := cE.trans (mul_le_mul_of_nonneg_right e1 (Real.exp_pos (-(k * n * H))).le)
          exact mul_le_mul (mul_le_mul_of_nonneg_right cE' (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left g5 (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have sub : ({X : Table m n | Reg a c X ∧ LocalRel k W X ∧ ¬ Forest p k X} : Finset _) ⊆
      ({s : Finset (Fin m) | #s ≤ k * W} : Finset _).biUnion fun U => univ.biUnion fun B => G U B := by
    intro X hX
    obtain ⟨-, reg, ⟨U, cU, hU⟩, nf⟩ := mem_filter.1 hX
    obtain ⟨g, hg⟩ := few_columns (by omega : 0 < n) (inner U X)
    let g' : Fin (#U + 1) → Fin n := fun i => g (Fin.cast (by rw [Fintype.card_coe]) i)
    have hg' : ∀ l : {i // i ∈ U} → ℚ, ∀ q, (∀ j, ∑ i, (if inner U X i (g' j) then l i else 0) = q) →
        ∀ j, ∑ i, (if inner U X i j then l i else 0) = q := by
      intro l q h
      apply hg
      intro j
      exact h (Fin.cast (by rw [Fintype.card_coe]) j)
    refine mem_biUnion.2 ⟨U, mem_filter.2 ⟨mem_univ _, cU⟩, mem_biUnion.2 ⟨fun i j => inner U X i (g' j), mem_univ _, ?_⟩⟩
    refine mem_filter.2 ⟨mem_univ _, reg, ?_⟩
    refine (mEv U _ (inner U X) g' (fun i => reg.1 i) hU (fun _ _ => rfl) hg').resolve_right ?_
    rintro ⟨P, l, q, h1, h2, h3⟩
    apply nf
    choose f f1 f2 using fun b => link_of_one ha a0 an (inner U X) (fun i => reg.1 i) P l h1 q h2 b (by
      intro i i' n1 n2 l1 l2
      by_contra h
      exact h3 ⟨b, i, i', h, n1, n2, l1, l2⟩)
    refine star_forest p X ⟨fun b => (P b : Fin m), fun b b' h => P.injective (Subtype.ext h)⟩ (fun b => f b)
      (fun b b' h => f1 b b' (Subtype.ext h)) f2
  have cB : ∀ U : Finset (Fin m), #U ≤ k * W → (Fintype.card ({i // i ∈ U} → Fin (#U + 1) → Bool) : ℝ) ≤ Real.exp (ε * n) := by
    intro U cU
    have : Fintype.card ({i // i ∈ U} → Fin (#U + 1) → Bool) = 2 ^ ((#U + 1) * #U) := by
      simp [pow_mul]
    rw [this]; push_cast
    refine (pow_two_exp _).trans (Real.exp_le_exp.2 (le_trans ?_ W1b))
    have : (#U + 1) * #U ≤ (k * W + 1) ^ 2 := by nlinarith
    exact_mod_cast this
  have inner' : ∀ U ∈ ({s : Finset (Fin m) | #s ≤ k * W} : Finset _), (#(univ.biUnion fun B => G U B) : ℝ) ≤ Real.exp (ε * n) * B₀ := by
    intro U hU
    have cU := (mem_filter.1 hU).2
    calc _ ≤ ∑ B, (#(G U B) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _B : {i // i ∈ U} → Fin (#U + 1) → Bool, B₀ := sum_le_sum fun B _ => each U cU B
      _ = Fintype.card ({i // i ∈ U} → Fin (#U + 1) → Bool) * B₀ := by rw [sum_const, nsmul_eq_mul, card_univ]
      _ ≤ _ := by have := cB U cU; gcongr
  calc _ ≤ ∑ U ∈ ({s : Finset (Fin m) | #s ≤ k * W} : Finset _), (#(univ.biUnion fun B => G U B) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _U ∈ ({s : Finset (Fin m) | #s ≤ k * W} : Finset _), Real.exp (ε * n) * B₀ := sum_le_sum inner'
    _ = #{s : Finset (Fin m) | #s ≤ k * W} * (Real.exp (ε * n) * B₀) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (ε * m) * (Real.exp (ε * n) * B₀) := by gcongr
    _ = Tt * Real.exp (ε * m + ε * n + (-(k * n * H) - η ^ 2 * n + (2 * (ε * n) + ε * n * k))) := by
        rw [hB₀]; simp only [Real.exp_add]; ring
    _ ≤ _ := by
        rw [← hT, ← hH]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) Tt0
        have e1 : 10 * (ε * (k + 1)) * n = η ^ 2 * n := by rw [εk]
        have e2 : ε * m ≤ ε * n := by gcongr
        have e3 : 0 ≤ ε * n := by positivity
        have e4 : ε * n ≤ ε * n * k := le_mul_of_one_le_right e3 k0
        linarith

end MarginGain
