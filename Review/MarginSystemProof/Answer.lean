module

public import Review.MarginSystemProof.Initial
public import Review.MarginSystemProof.Room
public import Review.MarginLowRankProof.Answer

@[expose] public section

/-! # Lemma 5.1 -/

noncomputable section
namespace MarginSystem
open Finset MarginCost MarginSystem.Answer
open MarginGood hiding rho
open scoped Classical

lemma card_same {α : Type*} [Fintype α] {A B : α → Prop} {dA : DecidablePred A} {dB : DecidablePred B}
    (h : ∀ x, A x ↔ B x) : #{x | A x} = #{x | B x} := by
  congr 1; ext x; rw [mem_filter, mem_filter, h]

lemma card_filter_eq {α : Type*} [Fintype α] {A : α → Prop} {dA : DecidablePred A} {s : Finset α}
    (h : ∀ x, A x ↔ x ∈ s) : #{x | A x} = #s := by
  congr 1; ext x; rw [mem_filter, h]; simp

lemma row_entropy {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {n a : ℕ} (ha : (a : ℝ) = p * n) (k₁ : ℕ) :
    MarginLower.rowWeight p n a ^ k₁ = Real.exp (-(k₁ * n * Real.binEntropy p)) := by
  have q0 := sub_pos.2 p1
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) p1.le
    exact_mod_cast this
  have : MarginLower.rowWeight p n a = Real.exp (-(n * Real.binEntropy p)) := by
    unfold MarginLower.rowWeight
    rw [entropy_eq]
    have e1 : p ^ a = Real.exp (a * Real.log p) := by rw [Real.exp_natCast_mul, Real.exp_log p0]
    have e2 : (1 - p) ^ (n - a) = Real.exp ((n - a : ℕ) * Real.log (1 - p)) := by
      rw [Real.exp_natCast_mul, Real.exp_log q0]
    rw [e1, e2, ← Real.exp_add, Nat.cast_sub an, ha]
    congr 1; ring
  rw [this, ← Real.exp_natCast_mul]; congr 1; ring

lemma block_size {m r : ℕ} {ξ : ℝ} (hξ : 0 < ξ) {U : Finset (Fin m)} {i₀ : Fin m} {ι : Fin r ↪ Fin m}
    {I₁ I₂ I₃ : Finset (Rows U)} (h : Layout ξ U i₀ ι I₁ I₂ I₃) :
    (m : ℝ) - #I₁ ≤ #U + (r + 1) + 2 * (ξ * m) := by
  obtain ⟨-, -, -, h2, h3, h4⟩ := h
  have cov : (univ : Finset (Fin m)) ⊆ U ∪ (insert i₀ (univ.map ι) ∪ (I₁ ∪ I₂ ∪ I₃).map (Function.Embedding.subtype _)) := by
    intro i _
    by_cases hU : i ∈ U
    · exact mem_union_left _ hU
    · apply mem_union_right
      by_cases hi : i ≠ i₀ ∧ ∀ l, i ≠ ι l
      · exact mem_union_right _ (mem_map.2 ⟨⟨i, hU⟩, (h4 ⟨i, hU⟩).2 hi, rfl⟩)
      · apply mem_union_left
        rw [mem_insert]
        by_contra hn
        push Not at hn
        exact hi ⟨hn.1, fun l e => hn.2 (mem_map.2 ⟨l, mem_univ _, e.symm⟩)⟩
  have c := (card_le_card cov).trans (card_union_le _ _)
  have c1 := card_union_le (insert i₀ (univ.map ι)) ((I₁ ∪ I₂ ∪ I₃).map (Function.Embedding.subtype _))
  have c2 := card_insert_le i₀ (univ.map ι)
  have c3 := card_union_le (I₁ ∪ I₂) I₃
  have c4 := card_union_le I₁ I₂
  simp only [card_map, card_univ, Fintype.card_fin] at c c1 c2
  have f := Nat.floor_le (show 0 ≤ ξ * m by positivity)
  rw [← h2] at f
  have e : #I₃ = #I₂ := by rw [h2, h3]
  have : (m : ℝ) ≤ #U + (r + 1) + (#I₁ + 2 * #I₂) := by
    have : m ≤ #U + (r + 1) + (#I₁ + 2 * #I₂) := by omega
    exact_mod_cast this
  linarith

theorem Answer.system {η : ℝ} (hη : 0 < η) (_ : η ≤ 1 / 2) : ∃ Q₀ : ℝ, ∀ ξ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ θ > (0 : ℝ),
    ∀ m n k k₁ r a c : ℕ, m ≤ n → 1 ≤ k → (k : ℝ) ≤ θ * m → k₁ + r = k →
      ∀ p, η ≤ p → p ≤ 1 - η → (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) (w : Fin k₁ → Fin m → ZMod 2), Short k U P w →
          ∀ (i₀ : Fin m) (ι : Fin r ↪ Fin m), i₀ ∉ U → (∀ l, ι l ∉ U ∧ ι l ≠ i₀) →
            ∀ I₁ I₂ I₃ : Finset (Rows U), Layout ξ U i₀ ι I₁ I₂ I₃ →
              ∀ (t : Fin r → ℕ) (v : Fin m → Group t), IsArray P i₀ ι v →
                ∀ Q ≥ Q₀, Answer.Separated I₂ (Q * Answer.rho k m) (fun i : Rows U => v i) →
                  Answer.Good p (Answer.Window p (4 * ξ * m) I₁) (fun i : Rows U => v i) →
                    ∀ (q : Fin k₁ → ZMod 2) (d : Group t),
                      Answer.pr m n a c (fun X => (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) ∧
                        ∀ j, ∑ i, (if X i j then v i else 0) = d) ≤
                      Answer.order t ^ (1 - n : ℤ) *
                        Real.exp (-(k₁ * n * Real.binEntropy p) + ε * (n * k)) := by
  refine ⟨11 / η, fun ξ hξ ε hε => ?_⟩
  obtain ⟨M₀, main⟩ := system_count hη (show 0 < ε / 4 by positivity)
  obtain ⟨θ, θ0, hθ⟩ := system_scales hξ hε (M₀ + 1)
  refine ⟨θ, θ0, ?_⟩
  intro m n k k₁ r a c mn hk hm kk p p1 p2 ha hc U P w sh i₀ ι hi₀ hι I₁ I₂ I₃ lay t v ar Q hQ sep good q d
  obtain ⟨hP, hw, r1, r2⟩ := sh
  have p0 : 0 < p := by linarith
  have p1' : p < 1 := by linarith
  have cU2 : Real.log m < k → #U = k₁ := fun h => by rw [r2 h]; simp
  obtain ⟨n0, s1, s2, s3, s4, s5⟩ := hθ m n k k₁ #U mn hk hm (by omega) (fun h => (r1 h).2) cU2
  have wide := block_size hξ lay
  have cS : Fintype.card (Rows U) = m - #U := by simp [Rows, Fintype.card_subtype_compl]
  have LG : Real.log (m - #U : ℕ) ≤ Answer.rho k m := by
    have : Real.log (m - #U : ℕ) ≤ Real.log m := by
      apply Real.log_le_log
      · have : 0 < m - #U := by omega
        exact_mod_cast this
      · exact_mod_cast Nat.sub_le _ _
    unfold Answer.rho
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have ks : k₁ ≤ #U := by
    have := card_le_card (show univ.map P ⊆ U from fun i hi => by
      obtain ⟨b, -, rfl⟩ := mem_map.1 hi; exact hP b)
    simpa using this
  obtain ⟨s, hs⟩ : ∃ s, #U = s := ⟨_, rfl⟩
  rw [hs] at s1 s2 s3 s5 wide cS LG ks cU2 r1
  obtain ⟨M, hM⟩ : ∃ M, m = M + s := ⟨m - s, by omega⟩
  have hM' : m - s = M := by omega
  have hMr : (m : ℝ) - s = M := by rw [hM]; push_cast; ring
  rw [hM'] at LG cS
  rw [hMr] at s2
  let σ : Fin M ≃ Rows U := (Fintype.equivFinOfCardEq cS).symm
  -- the lists of the remaining column sums
  obtain ⟨Λ, L, cL, hL, hΛ⟩ : ∃ (Λ : ℕ) (L : (Exposed U P → Fin n → Bool) → Finset (Fin n → ℕ)),
      (∀ A, #(L A) ≤ Λ) ∧ (∀ X ∈ oneSystem (n := n) a c w q v d, (fun j => ∑ i, (X (σ i) j).toNat) ∈ L fun i => X i) ∧
      (Λ : ℝ) ≤ Real.exp (ε / 4 * (n * k)) := by
    by_cases h : (k : ℝ) ≤ Real.log m
    · obtain ⟨L, h1, h2⟩ := lists_first (n := n) (a := a) (c := c) P hP σ hw (r1 h).1 q v d
      exact ⟨1, L, h1, h2, by push_cast; exact Real.one_le_exp (by positivity)⟩
    · obtain ⟨L, h1, h2⟩ := lists_second (n := n) (a := a) (c := c) P (hs.trans (cU2 (not_le.1 h))) σ w q v d
      exact ⟨(k₁ + 1) ^ n, L, h1, h2, by push_cast; exact s4 (not_le.1 h)⟩
  rw [sep_move σ] at sep
  rw [good_move σ, window_move σ] at good
  have hS : 11 / η * Real.log M ≤ Q * Answer.rho k m := by
    have l0 : 0 ≤ Real.log M := Real.log_natCast_nonneg _
    have e0 : 0 < 11 / η := by positivity
    exact mul_le_mul hQ LG l0 (e0.le.trans hQ)
  have hE : ∀ X ∈ oneSystem (n := n) a c w q v d, ∀ j, window p (4 * ξ * m) (back σ I₁) fun i => X (σ i) j := by
    intro X hX j
    obtain ⟨-, ⟨-, c1⟩, -⟩ := mem_filter.1 hX
    refine window_regular p0.le p1'.le hc σ (back σ I₁) ?_ (fun i => X i j) (c1 j)
    rw [back_card]
    have : (r : ℝ) + 1 ≤ 2 * k := by
      have : r + 1 ≤ 2 * k := by omega
      exact_mod_cast this
    linarith
  have reg : ∀ X : Fin m → Fin n → Bool, Answer.Regular a c X ↔ MarginLowRank.Reg a c X := fun X =>
    MarginLowRank.Answer.reg_same a c X
  have bound : gr t ^ n * (#(oneSystem (n := n) a c w q v d) : ℝ) ≤
        #{X : Fin m → Fin n → Bool | MarginLowRank.Reg a c X} * (gr t * Λ * MarginLower.rowWeight p n a ^ k₁ *
          (Real.exp (ε / 4 * n) * (Real.exp (n * (s / M : ℝ)) * (n : ℝ) ^ s))) := by
    have bM : M₀ ≤ M := by omega
    clear_value σ
    clear s1 s2 s3 s4 s5 wide cS LG cU2 r1 r2 hMr hM' lay hΛ hm reg hι hi₀
    have vP := ar.1
    clear ar
    subst hM
    exact main M s n bM mn p p1 p2 a c ha hc U P hs ks hP σ w hw q v vP d _ _ _ hS sep good hE Λ L cL hL
  have g0 := gr_pos (t := t)
  have num : ∀ X : Fin m → Fin n → Bool, (Answer.Regular a c X ∧ (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) ∧
      ∀ j, ∑ i, (if X i j then v i else 0) = d) ↔ X ∈ oneSystem (n := n) a c w q v d := by
    intro X
    simp only [reg, oneSystem, mem_filter, mem_univ, true_and]
    rfl
  have quot : Answer.pr m n a c (fun X => (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) ∧
      ∀ j, ∑ i, (if X i j then v i else 0) = d) = (#(oneSystem (n := n) a c w q v d) : ℝ) /
        #{X : Fin m → Fin n → Bool | MarginLowRank.Reg a c X} := by
    unfold Answer.pr
    congr 1
    · exact congrArg _ (card_filter_eq fun X => num X)
    · exact congrArg _ (card_same fun X => reg X)
  rw [quot]
  rw [row_entropy p0 p1' ha k₁] at bound
  generalize (#(oneSystem (n := n) a c w q v d) : ℝ) = A at bound ⊢
  have T0 : (0 : ℝ) ≤ #{X : Fin m → Fin n → Bool | MarginLowRank.Reg a c X} := Nat.cast_nonneg _
  generalize (#{X : Fin m → Fin n → Bool | MarginLowRank.Reg a c X} : ℝ) = B at bound T0 ⊢
  change _ ≤ gr t ^ (1 - n : ℤ) * _
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ge : gr t ^ (1 - n : ℤ) = gr t / gr t ^ n := by rw [zpow_sub₀ g0.ne', zpow_one, zpow_natCast]
  refine div_le_of_le_mul₀ T0 (by positivity) ?_
  rw [ge, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm A]
  refine bound.trans ?_
  have f1 : Real.exp (ε / 4 * n) ≤ Real.exp (ε / 4 * (n * k)) := by
    gcongr; exact le_mul_of_one_le_right (Nat.cast_nonneg _) kr
  calc _ ≤ B * (gr t * Real.exp (ε / 4 * (n * k)) * Real.exp (-(k₁ * n * Real.binEntropy p)) *
        (Real.exp (ε / 4 * (n * k)) * (Real.exp (ε / 4 * (n * k)) * Real.exp (ε / 4 * (n * k))))) := by
        gcongr
    _ = B * (gr t * (Real.exp (ε / 4 * (n * k)) * Real.exp (-(k₁ * n * Real.binEntropy p)) *
        (Real.exp (ε / 4 * (n * k)) * (Real.exp (ε / 4 * (n * k)) * Real.exp (ε / 4 * (n * k)))))) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, mul_comm B]
        congr 3; ring

end MarginSystem
