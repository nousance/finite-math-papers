module

public import Review.SymmGridProof.Encode
public import Review.SymmWeightProof.Named

@[expose] public section

/-! # The weight of the pivots of bounded bordered rank, over a finite pool -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset FiniteMath.SymmCount FiniteMath.SymmWeight
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ} {κ : ℝ} {Γ : Pool K}

/-- The size of the pool, in bits. -/
def Pool.bits (Γ : Pool K) : ℝ := Real.logb 2 Γ.size

theorem Pool.bits_nonneg (Γ : Pool K) : 0 ≤ Γ.bits :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast Γ.size_pos)

theorem Pool.size_pow (Γ : Pool K) (n : ℕ) : (Γ.size:ℝ)^n = (2:ℝ)^(Γ.bits*n) := by
  have : (0:ℝ) < Γ.size := by exact_mod_cast Γ.size_pos
  rw [Real.rpow_mul two_pos.le, Pool.bits, Real.rpow_logb two_pos (by norm_num) this, Real.rpow_natCast]

theorem exists_label (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d)
    (U : Fin s → Fin s → Γ.Sym) (hU : ∀ i j, U i j = Γ.opp (U j i)) (κ : ℕ)
    (hκ : (bordered (entries Γ U) Λ₁ Λ₂).rank + κ = s + d) :
    ∃ (A T Δ₂ Δ₁ : Finset (Fin s)) (δ : ℕ), Δ₂ ⊆ A \ T ∧ Δ₁ ⊆ Aᶜ \ T ∧
      Δ₂.card = δ ∧ Δ₁.card = δ ∧ T.card + δ = κ ∧ (kept A T Δ₂ Δ₁).card + κ + δ = s ∧
      Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U := by
  let F := (univ : Finset (Finset (Fin s))).filter fun X =>
    Independent (ColumnKernel (entries Γ U) Λ₁ Λ₂) X ∧ Independent (RowKernel (entries Γ U) Λ₁ Λ₂) X
  have hF : F.Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _,
    fun c => ⟨0, ⟨by simp, 0, by simp⟩, by simp⟩, fun c => ⟨0, ⟨by simp, 0, by simp⟩, by simp⟩⟩⟩
  obtain ⟨X, hX, hm⟩ := exists_max_image F card hF
  have hX' := (mem_filter.1 hX).2
  have hXκ : X.card ≤ κ := by
    have := (free_iff (rowSpace (entries Γ U) Λ₁ Λ₂) X).1 hX'.2
    rw [← this, ← finrank_rowSpace (entries Γ U) Λ₁ Λ₂ h₁ κ hκ, ← lrank_univ]
    exact (rankFn _).mono _ _ (subset_univ _)
  obtain ⟨A, T, Δ₂, Δ₁, a1, a2, a3, a4, a5, -, -, a6, -, -, a7, a8, a9⟩ :=
    structure_lemma (entries Γ U) Λ₁ Λ₂ h₁ h₂ κ (κ - X.card) hκ (Nat.sub_le _ _)
      (by
        rw [Nat.sub_sub_self hXκ]
        refine ⟨⟨X, rfl, hX'⟩, ?_⟩
        rintro k ⟨Y, rfl, hY⟩
        exact hm Y (mem_filter.2 ⟨mem_univ _, hY⟩))
  exact ⟨A, T, Δ₂, Δ₁, _, a1, a2, a5, a4, by omega, a6, hU, a7, a8, a9⟩

/-- The weighted bordered count of Appendix B.3. -/
theorem bordered_mass (hs : 1 ≤ s) (κ0 : 0 ≤ κ) {σ : Fin s → Fin s → Γ.Sym → ℝ}
    (hσ : IsSym Γ ((2:ℝ)^κ) σ)
    (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d)
    (hd : 2*d ≤ s) (r : ℕ) (E : ℝ)
    (hE : ∀ (A T Δ₂ Δ₁ : Finset (Fin s)) (k δ : ℕ), Δ₂ ⊆ A \ T → Δ₁ ⊆ Aᶜ \ T →
      Δ₂.card = δ → Δ₁.card = δ → T.card + δ = k → k + d ≤ s →
      (kept A T Δ₂ Δ₁).card + k + δ = s →
      ∀ U, Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁ U →
      ∀ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
      core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 → P * core (entries Γ U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 →
      (∑ x ∈ (univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Γ.Sym)).filter (fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 →
          Fits Γ (entries Γ U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')),
        ∏ c : ↥T, wgt (rowGrid σ (kept A T Δ₂ Δ₁) c.1) (x c)) ≤
        (2:ℝ) ^ (κ*(((k:ℝ)-δ) * (s-k+d) / 2) + E)) :
    (∑ U ∈ (univ : Finset (Fin s → Fin s → Γ.Sym)).filter (fun U =>
      (∀ i j, U i j = Γ.opp (U j i)) ∧ (bordered (entries Γ U) Λ₁ Λ₂).rank ≤ s + r), bwt σ U) ≤
      (2:ℝ) ^ (κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + E + (κ+Γ.bits+4)*s) := by
  have a1 : (1:ℝ) ≤ (2:ℝ)^κ := Real.one_le_rpow one_le_two κ0
  set F := (univ : Finset (Fin s → Fin s → Γ.Sym)).filter (fun U =>
      (∀ i j, U i j = Γ.opp (U j i)) ∧ (bordered (entries Γ U) Λ₁ Λ₂).rank ≤ s + r) with hF
  let I := (Finset (Fin s) × Finset (Fin s)) × Finset (Fin s) × Finset (Fin s)
  let L : I → Finset (Fin s → Fin s → Γ.Sym) := fun l => F.filter fun U =>
    ∃ κ δ : ℕ, (bordered (entries Γ U) Λ₁ Λ₂).rank + κ = s + d ∧ l.2.1 ⊆ l.1.1 \ l.1.2 ∧
      l.2.2 ⊆ l.1.1ᶜ \ l.1.2 ∧ l.2.1.card = δ ∧ l.2.2.card = δ ∧ l.1.2.card + δ = κ ∧
      (kept l.1.1 l.1.2 l.2.1 l.2.2).card + κ + δ = s ∧ Labelled Γ Λ₁ Λ₂ l.1.1 l.1.2 l.2.1 l.2.2 U
  have b0 := hσ.bwt_nonneg
  have cover : ∀ U ∈ F, ∃ l, U ∈ L l := by
    intro U hU
    have hU' := (mem_filter.1 hU).2
    have hle : (bordered (entries Γ U) Λ₁ Λ₂).rank ≤ s + d := by
      have := Matrix.rank_le_card_width (bordered (entries Γ U) Λ₁ Λ₂)
      simpa using this
    obtain ⟨κ, hκ⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨A, T, Δ₂, Δ₁, δ, h⟩ := exists_label Λ₁ Λ₂ h₁ h₂ U hU'.1 κ hκ.symm
    exact ⟨((A, T), Δ₂, Δ₁), mem_filter.2 ⟨hU, κ, δ, hκ.symm, h⟩⟩
  have each : ∀ l, ∑ U ∈ L l, bwt σ U ≤ (2:ℝ) ^ (κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + E + (κ+Γ.bits)*s) := by
    rintro ⟨⟨A, T⟩, Δ₂, Δ₁⟩
    rcases (L ((A, T), Δ₂, Δ₁)).eq_empty_or_nonempty with h0 | ⟨U₀, h0⟩
    · rw [h0, sum_empty]; positivity
    obtain ⟨hU₀, k, δ, hκ, a1', a2, a3, a4, a5, a6, -⟩ := mem_filter.1 h0
    have hr := (mem_filter.1 hU₀).2.2
    have hκs := kernel_le (entries Γ U₀) Λ₁ Λ₂ h₁ h₂ k hκ
    let x : ℝ := κ*(((k:ℝ)-δ) * (s-k+d) / 2) + E
    have hM := encoding_mass a1 hσ Λ₁ Λ₂ A T Δ₂ Δ₁ a1' a2 δ a3 a4 _ _ ((2:ℝ)^x) (by positivity) rfl rfl
      (fun U hU P p1 p2 => hE A T Δ₂ Δ₁ k δ a1' a2 a3 a4 a5 hκs a6 U hU P p1 p2)
    have hsub : ∑ U ∈ L ((A, T), Δ₂, Δ₁), bwt σ U ≤
        ∑ U ∈ (univ : Finset (Fin s → Fin s → Γ.Sym)).filter (Labelled Γ Λ₁ Λ₂ A T Δ₂ Δ₁), bwt σ U := by
      refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => b0 U
      obtain ⟨-, _, _, -, -, -, -, -, -, -, h⟩ := mem_filter.1 hU
      exact mem_filter.2 ⟨mem_univ _, h⟩
    set g := (kept A T Δ₂ Δ₁).card with hg
    set e := rowsRank Λ₁ (A \ (T ∪ Δ₂)) + rowsRank Λ₂ (Aᶜ \ (T ∪ Δ₁)) with he
    have e1 : e ≤ 2*d := by
      have := rowsRank_le Λ₁ (A \ (T ∪ Δ₂)); have := rowsRank_le Λ₂ (Aᶜ \ (T ∪ Δ₁)); omega
    have e2 : e ≤ g := by
      have := rowsRank_le_card Λ₁ (A \ (T ∪ Δ₂)); have := rowsRank_le_card Λ₂ (Aᶜ \ (T ∪ Δ₁))
      have : g = (A \ (T ∪ Δ₂)).card + (Aᶜ \ (T ∪ Δ₁)).card := by
        rw [hg, kept, card_union_of_disjoint]
        exact disjoint_left.2 fun x hx hx' => mem_compl.1 (mem_sdiff.1 hx').1 (mem_sdiff.1 hx).1
      omega
    have ch : ∀ n : ℕ, ((n.choose 2 : ℕ):ℝ) ≤ (n:ℝ)*(n+1)/2 := fun n => by
      rw [Nat.choose_two_right]
      refine Nat.cast_div_le.trans ?_
      have : ((n*(n-1) : ℕ):ℝ) ≤ (n:ℝ)*(n+1) := by exact_mod_cast Nat.mul_le_mul_left n (by omega : n-1 ≤ n+1)
      push_cast at this ⊢
      linarith
    have ex := exponent s d k δ g e r 0 (by positivity) (by exact_mod_cast hd) (by positivity)
      (by exact_mod_cast hκs) (by positivity) (by exact_mod_cast (by omega : δ ≤ k))
      (by exact_mod_cast a6) (by positivity) (by positivity) (by exact_mod_cast e1)
      (by exact_mod_cast e2) (by positivity) (by exact_mod_cast (by omega : d ≤ k + r))
    calc ∑ U ∈ L ((A, T), Δ₂, Δ₁), bwt σ U
        ≤ ((2:ℝ)^κ) ^ (g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2)) * (Γ.size:ℝ) ^ (g+δ+δ) * (2:ℝ)^x := hsub.trans hM
      _ = (2:ℝ)^(κ*((g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2) : ℕ):ℝ) + Γ.bits*((g+δ+δ : ℕ):ℝ) + x) := by
          rw [pow_two, Γ.size_pow, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have c1 := ch g
          have c2 := ch δ
          have c3 : ((g.choose 2 + δ*(g+e) + (δ.choose 2 + δ.choose 2) : ℕ):ℝ) ≤
              (g:ℝ)*(g+1)/2 + δ*(g+e) + δ*(δ+1) := by push_cast; linarith
          have c4 : ((g+δ+δ : ℕ):ℝ) ≤ s := by exact_mod_cast (by omega : g+δ+δ ≤ s)
          have c5 := mul_le_mul_of_nonneg_left (add_le_add_left c3 (((k:ℝ)-δ) * (s-k+d) / 2)) κ0
          have c6 := mul_le_mul_of_nonneg_left ex κ0
          have c7 := mul_le_mul_of_nonneg_left c4 Γ.bits_nonneg
          simp only [x]
          linarith
  have w0 : ∀ l U, 0 ≤ if U ∈ L l then bwt σ U else 0 := fun l U => by
    split
    · exact b0 U
    · exact le_rfl
  calc ∑ U ∈ F, bwt σ U ≤ ∑ U ∈ F, ∑ l : I, if U ∈ L l then bwt σ U else 0 := by
        refine sum_le_sum fun U hU => ?_
        obtain ⟨l, hl⟩ := cover U hU
        refine le_trans ?_ (single_le_sum (fun l _ => w0 l U) (mem_univ l))
        rw [ite_eq_left hl]
    _ = ∑ l : I, ∑ U ∈ L l, bwt σ U := by
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext U
        rw [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
    _ ≤ ∑ _l : I, (2:ℝ) ^ (κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + E + (κ+Γ.bits)*s) := sum_le_sum fun l _ => each l
    _ = (2:ℝ) ^ (4*(s:ℝ)) * (2:ℝ) ^ (κ*((s:ℝ)^2/2 - d*s/4 + r*s/2) + E + (κ+Γ.bits)*s) := by
        have : Fintype.card I = 2 ^ (4*s) := by
          simp only [I, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]; ring
        rw [sum_const, card_univ, this, nsmul_eq_mul]
        congr 1
        push_cast
        rw [← Real.rpow_natCast]; push_cast; rfl
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring


end FiniteMath.SymmGrid
