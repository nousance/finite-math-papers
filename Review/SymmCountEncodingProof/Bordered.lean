module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SymmCountEncodingProof.Encode
public import Review.SymmCountStructureProof.Scalar

@[expose] public section

/-! # Counting pivots by the rank of the bordered matrix -/

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ}

theorem kernel_le (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d) (κ : ℕ)
    (hκ : (bordered U Λ₁ Λ₂).rank + κ = s + d) : κ + d ≤ s := by
  have a := annih_finrank Λ₂ univ
  have b : rowsRank Λ₂ univ = d := by
    rw [rowsRank_eq, lrank_univ, Matrix.finrank_range_mulVecLin, h₂]
  have c : Module.finrank K (rowSpace U Λ₁ Λ₂) ≤ Module.finrank K (annih Λ₂ univ) :=
    Submodule.finrank_mono fun v hv => ⟨by simp, hv.1⟩
  rw [finrank_rowSpace U Λ₁ Λ₂ h₁ κ hκ] at c
  rw [b, card_univ, Fintype.card_fin] at a
  omega

theorem exists_label (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d)
    (U : Fin s → Fin s → Bool) (hU : ∀ i j, U i j = U j i) (κ : ℕ)
    (hκ : (bordered (entries K U) Λ₁ Λ₂).rank + κ = s + d) :
    ∃ (A T Δ₂ Δ₁ : Finset (Fin s)) (δ : ℕ), Δ₂ ⊆ A \ T ∧ Δ₁ ⊆ Aᶜ \ T ∧
      Δ₂.card = δ ∧ Δ₁.card = δ ∧ T.card + δ = κ ∧ (kept A T Δ₂ Δ₁).card + κ + δ = s ∧
      Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U := by
  let F := (univ : Finset (Finset (Fin s))).filter fun X =>
    Independent (ColumnKernel (entries K U) Λ₁ Λ₂) X ∧ Independent (RowKernel (entries K U) Λ₁ Λ₂) X
  have hF : F.Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _,
    fun c => ⟨0, ⟨by simp, 0, by simp⟩, by simp⟩, fun c => ⟨0, ⟨by simp, 0, by simp⟩, by simp⟩⟩⟩
  obtain ⟨X, hX, hm⟩ := exists_max_image F card hF
  have hX' := (mem_filter.1 hX).2
  have hXκ : X.card ≤ κ := by
    have := (free_iff (rowSpace (entries K U) Λ₁ Λ₂) X).1 hX'.2
    rw [← this, ← finrank_rowSpace (entries K U) Λ₁ Λ₂ h₁ κ hκ, ← lrank_univ]
    exact (rankFn _).mono _ _ (subset_univ _)
  obtain ⟨A, T, Δ₂, Δ₁, a1, a2, a3, a4, a5, -, -, a6, -, -, a7, a8, a9⟩ :=
    structure_lemma (entries K U) Λ₁ Λ₂ h₁ h₂ κ (κ - X.card) hκ (Nat.sub_le _ _)
      (by
        rw [Nat.sub_sub_self hXκ]
        refine ⟨⟨X, rfl, hX'⟩, ?_⟩
        rintro k ⟨Y, rfl, hY⟩
        exact hm Y (mem_filter.2 ⟨mem_univ _, hY⟩))
  exact ⟨A, T, Δ₂, Δ₁, _, a1, a2, a5, a4, by omega, a6, hU, a7, a8, a9⟩

/-- The exponents of the encoding, against the scalar inequality. -/
theorem exponent (s d κ δ g e r E : ℝ) (hd : 0 ≤ d) (hds : 2*d ≤ s) (hκ : 0 ≤ κ) (hκs : κ + d ≤ s)
    (hδ : 0 ≤ δ) (hδκ : δ ≤ κ) (hg : g + κ + δ = s) (hg0 : 0 ≤ g) (he : 0 ≤ e) (he1 : e ≤ 2*d)
    (he2 : e ≤ g) (hr : 0 ≤ r) (hκr : d ≤ κ + r) :
    g*(g+1)/2 + δ*(g+e) + δ*(δ+1) + ((κ-δ)*(s-κ+d)/2 + E) ≤ s^2/2 - d*s/4 + r*s/2 + E + s := by
  have h := scalar s d κ δ e hd (by linarith) hκ (by linarith) hδ
    (le_min hδκ (by linarith)) he (le_min he1 (by linarith))
  have h1 : s * max (d-κ) 0 ≤ s * r :=
    mul_le_mul_of_nonneg_left (max_le (by linarith) hr) (by linarith)
  obtain rfl : g = s - κ - δ := by linarith
  nlinarith

/-- A bordered bound from Theorem 4.2 and Lemma 4.3, with list costs left open. If they
cost at most half of `|T| (s-κ+d)` bits, up to `E`, then bordered rank at
most `s+r` leaves `s²/2 - ds/4 + rs/2` bits, up to `E + 5s`. -/
theorem bordered_count (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d)
    (hd : 2*d ≤ s) (r : ℕ) (E : ℝ)
    (hE : ∀ (A T Δ₂ Δ₁ : Finset (Fin s)) (κ δ : ℕ), Δ₂ ⊆ A \ T → Δ₁ ⊆ Aᶜ \ T →
      Δ₂.card = δ → Δ₁.card = δ → T.card + δ = κ → κ + d ≤ s →
      (kept A T Δ₂ Δ₁).card + κ + δ = s →
      ∀ U, Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U →
      ∀ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
      core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 → P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 →
      (((univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Bool)).filter fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 →
          Fits (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')).card : ℝ) ≤
        (2:ℝ) ^ (((κ:ℝ)-δ) * (s-κ+d) / 2 + E)) :
    (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
      (∀ i j, U i j = U j i) ∧ (bordered (entries K U) Λ₁ Λ₂).rank ≤ s + r).card : ℝ) ≤
      (2:ℝ) ^ ((s:ℝ)^2/2 - d*s/4 + r*s/2 + E + 5*s) := by
  set F := (univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
      (∀ i j, U i j = U j i) ∧ (bordered (entries K U) Λ₁ Λ₂).rank ≤ s + r with hF
  let I := (Finset (Fin s) × Finset (Fin s)) × Finset (Fin s) × Finset (Fin s)
  let L : I → Finset (Fin s → Fin s → Bool) := fun l => F.filter fun U =>
    ∃ κ δ : ℕ, (bordered (entries K U) Λ₁ Λ₂).rank + κ = s + d ∧ l.2.1 ⊆ l.1.1 \ l.1.2 ∧
      l.2.2 ⊆ l.1.1ᶜ \ l.1.2 ∧ l.2.1.card = δ ∧ l.2.2.card = δ ∧ l.1.2.card + δ = κ ∧
      (kept l.1.1 l.1.2 l.2.1 l.2.2).card + κ + δ = s ∧ Labelled Λ₁ Λ₂ l.1.1 l.1.2 l.2.1 l.2.2 U
  have cover : F ⊆ (univ : Finset I).biUnion L := by
    intro U hU
    have hU' := (mem_filter.1 hU).2
    have hle : (bordered (entries K U) Λ₁ Λ₂).rank ≤ s + d := by
      have := Matrix.rank_le_card_width (bordered (entries K U) Λ₁ Λ₂)
      simpa using this
    obtain ⟨κ, hκ⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨A, T, Δ₂, Δ₁, δ, h⟩ := exists_label Λ₁ Λ₂ h₁ h₂ U hU'.1 κ hκ.symm
    exact mem_biUnion.2 ⟨((A, T), Δ₂, Δ₁), mem_univ _, mem_filter.2 ⟨hU, κ, δ, hκ.symm, h⟩⟩
  have each : ∀ l, ((L l).card : ℝ) ≤ (2:ℝ) ^ ((s:ℝ)^2/2 - d*s/4 + r*s/2 + E + s) := by
    rintro ⟨⟨A, T⟩, Δ₂, Δ₁⟩
    rcases (L ((A, T), Δ₂, Δ₁)).eq_empty_or_nonempty with h0 | ⟨U₀, h0⟩
    · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
    obtain ⟨hU₀, κ, δ, hκ, a1, a2, a3, a4, a5, a6, -⟩ := mem_filter.1 h0
    have hr := (mem_filter.1 hU₀).2.2
    have hκs := kernel_le (entries K U₀) Λ₁ Λ₂ h₁ h₂ κ hκ
    let x : ℝ := ((κ:ℝ)-δ) * (s-κ+d) / 2 + E
    have hM := encoding Λ₁ Λ₂ A T Δ₂ Δ₁ a1 a2 δ a3 a4 _ _ ⌊(2:ℝ)^x⌋₊ rfl rfl
      (fun U hU P p1 p2 => Nat.le_floor (hE A T Δ₂ Δ₁ κ δ a1 a2 a3 a4 a5 hκs a6 U hU P p1 p2))
    have hsub : (L ((A, T), Δ₂, Δ₁)).card ≤
        ((univ : Finset (Fin s → Fin s → Bool)).filter (Labelled Λ₁ Λ₂ A T Δ₂ Δ₁)).card := by
      refine card_le_card fun U hU => ?_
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
    have hn : ((g*(g+1)/2 + δ*(g+e) + δ*(δ+1) : ℕ) : ℝ) =
        (g:ℝ)*(g+1)/2 + δ*(g+e) + δ*(δ+1) := by
      push_cast [Nat.cast_div (Nat.even_mul_succ_self g).two_dvd (by norm_num : ((2:ℕ):ℝ) ≠ 0)]
      ring
    calc ((L ((A, T), Δ₂, Δ₁)).card : ℝ)
        ≤ ((2 ^ (g*(g+1)/2 + δ*(g+e) + δ*(δ+1)) * ⌊(2:ℝ)^x⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast hsub.trans hM
      _ ≤ (2:ℝ) ^ ((g*(g+1)/2 + δ*(g+e) + δ*(δ+1) : ℕ) : ℝ) * (2:ℝ)^x := by
          rw [Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          gcongr
          exact Nat.floor_le (by positivity)
      _ = (2:ℝ) ^ ((g:ℝ)*(g+1)/2 + δ*(g+e) + δ*(δ+1) + x) := by
          rw [hn, ← Real.rpow_add (by norm_num)]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          exact exponent s d κ δ g e r E (by positivity) (by exact_mod_cast hd) (by positivity)
            (by exact_mod_cast hκs) (by positivity) (by exact_mod_cast (by omega : δ ≤ κ))
            (by exact_mod_cast a6) (by positivity) (by positivity) (by exact_mod_cast e1)
            (by exact_mod_cast e2) (by positivity) (by exact_mod_cast (by omega : d ≤ κ + r))
  calc (F.card : ℝ) ≤ ((∑ l : I, (L l).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _l : I, (2:ℝ) ^ ((s:ℝ)^2/2 - d*s/4 + r*s/2 + E + s) := by
        push_cast; exact sum_le_sum fun l _ => each l
    _ = (2:ℝ) ^ (4*(s:ℝ)) * (2:ℝ) ^ ((s:ℝ)^2/2 - d*s/4 + r*s/2 + E + s) := by
        have : Fintype.card I = 2 ^ (4*s) := by
          simp only [I, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]; ring
        rw [sum_const, card_univ, this, nsmul_eq_mul]
        congr 1
        push_cast
        rw [← Real.rpow_natCast]; push_cast; rfl
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

end FiniteMath.SymmCount
