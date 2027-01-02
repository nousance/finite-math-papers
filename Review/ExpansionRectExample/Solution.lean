module

public import Review.ExpansionRectProof.ExampleBridge

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionRectExample

open Filter Module Finset Topology
open scoped Classical
open FiniteMath.Boundary FiniteMath.Boundary.Expansion FiniteMath.Boundary.RectExample

/-- First line of the table. The terms of Theorem A of the supplement are
the spaces of codimension two with fair mass above 1/8, each once. The
remainder has upper base at most 1/8 for both rank events. -/
theorem supplement_line :
    ∀ T c : ℝ, 1/8 < c → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ t : ℕ in atTop, ∃ L : Finset (Space (t+2)),
        (∀ V, V ∈ L ↔ finrank ℝ V + 2 = t+2 ∧ 1/8 < fairMass V) ∧
        ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ε → ((t+4:ℕ):ℝ)*δ^2 ≤ T →
          |rankProbability (t+2) (t+4) ρ δ (fun r => r ≤ t) -
            ∑ V ∈ L, mass ρ δ V ^ (t+4)| ≤ c^(t+4) ∧
          |rankProbability (t+2) (t+4) ρ δ (fun r => r = t) -
            ∑ V ∈ L, mass ρ δ V ^ (t+4)| ≤ c^(t+4) := by
  intro T c hc
  obtain ⟨S, hS⟩ := fair_gap 3
  have h3 : (1/2:ℝ)^3 = 1/8 := by norm_num
  rw [h3] at hS
  have hp : (0:ℝ) < (1/2)^S := by positivity
  let θ := min ((1/8:ℝ) + (1/2)^S) c
  have hθ : 1/8 < θ := lt_min (by linarith) hc
  have hθ' (m : ℕ) (V : Core.Space m) (hV : 1/8 < fair V) : θ ≤ fair V :=
    (min_le_left _ _).trans (hS m V hV)
  obtain ⟨γ, ε, hγ, hγθ, hε, _, h⟩ := OneSide.uniform_rows true T (show 0 < θ by linarith)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 4).eventually h] with t ht
  obtain ⟨L, hL, hZ⟩ := Z_exact (m := t+2) (d := 2) (θ := θ) (by rw [h3]; exact hθ)
    (by rw [h3]; exact hθ' _) true
  rw [h3] at hL
  refine ⟨L, hL, fun ρ δ hρ hρε hδ => ?_⟩
  have hcut : (1/2:ℝ)^(t+4-t) < θ := by
    rw [Nat.add_sub_cancel_left]
    exact lt_trans (by norm_num) hθ
  have hle : γ^(t+4) ≤ c^(t+4) :=
    pow_le_pow_left₀ hγ.le (hγθ.le.trans (min_le_right _ _)) _
  have hx := ht ρ δ hρ hρε hδ (Or.inl rfl) _ hle (t+2) t (by omega) (by omega) hcut
  unfold OneSide.rowFormulas at hx
  dsimp only at hx
  rw [Nat.add_sub_cancel_left, OneSide.Z_above_pivot (k := 2+1) (by rw [h3]; exact hθ), sub_zero,
    hZ] at hx
  rw [Bridge.probability_eq, Bridge.probability_eq]
  simp only [Bridge.mass_eq]
  exact hx

#print axioms supplement_line

/-- Second line. The row sums alone suffice at every cutoff above 1/16,
with an error of strictly smaller base than the cutoff. -/
theorem row_line :
    ∀ θ : ℝ, 1/16 < θ → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ T : ℝ, ∃ c ε : ℝ, 0 < c ∧ c < θ ∧ 0 < ε ∧
          ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
            0 ≤ ρ → ρ ≤ ε → ((t+4:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
              |rankProbability (t+2) (t+4) ρ δ (fun r => r ≤ t) - Z (t+2) 2 (t+4) ρ δ| ≤ c^(t+4) ∧
              |rankProbability (t+2) (t+4) ρ δ (fun r => r = t) -
                (Z (t+2) 2 (t+4) ρ δ - Z (t+2) 3 (t+4) ρ δ)| ≤ c^(t+4) := by
  intro θ hθ D
  refine ⟨_, Bridge.represents_Z D θ, fun T => ?_⟩
  obtain ⟨γ, ε, hγ, hγθ, hε, _, h⟩ := OneSide.uniform_rows D T (show 0 < θ by linarith)
  refine ⟨γ, ε, hγ, hγθ, hε, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 4).eventually h] with t ht ρ δ hρ hρε hδ hD
  have hcut : (1/2:ℝ)^(t+4-t) < θ := by
    rw [Nat.add_sub_cancel_left]
    exact lt_of_eq_of_lt (by norm_num) hθ
  have hx := ht ρ δ hρ hρε hδ hD _ le_rfl (t+2) t (by omega) (by omega) hcut
  unfold OneSide.rowFormulas at hx
  dsimp only at hx
  rw [Nat.add_sub_cancel_left] at hx
  rw [Bridge.probability_eq, Bridge.probability_eq]
  exact hx

#print axioms row_line

/-- At θ = 1/8 the list of the second line contains spaces whose mass is
exactly 1/8, which the first line leaves in the remainder. -/
theorem equality_included :
    ∀ (D : Bool) (t : ℕ), 2 ≤ t → ∃ V : Space (t+2), Admissible D (1/8) 2 V ∧ fairMass V = 1/8 := by
  intro D t ht
  obtain ⟨V, hV⟩ := family_nonempty (n := t+2) (d := 3) (by omega)
  have h3 : (1/2:ℝ)^3 = 1/8 := by norm_num
  exact ⟨V, (Bridge.admissible_iff V).mpr (listed_of_family hV (by omega) h3.ge D),
    (Links.fair_family hV).trans h3⟩

#print axioms equality_included

/-- Third line. At the cutoff 1/16 both signed row errors are eventually
positive and have root limit 1/16. -/
theorem boundary_line :
    ∀ D : Bool, ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D (1/16) Z ∧
      ∀ (T : ℝ) (ρ δ : ℕ → ℝ), Tendsto ρ atTop (𝓝 0) →
        (∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ ((t+4:ℕ):ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0)) →
          let X := fun t => rankProbability (t+2) (t+4) (ρ t) (δ t) (fun r => r ≤ t) -
            Z (t+2) 2 (t+4) (ρ t) (δ t)
          let Y := fun t => rankProbability (t+2) (t+4) (ρ t) (δ t) (fun r => r = t) -
            (Z (t+2) 2 (t+4) (ρ t) (δ t) - Z (t+2) 3 (t+4) (ρ t) (δ t))
          (∀ᶠ t : ℕ in atTop, 0 < X t ∧ 0 < Y t) ∧
          Tendsto (fun t : ℕ => (X t) ^ (((t+4:ℕ):ℝ)⁻¹)) atTop (𝓝 (1/16)) ∧
          Tendsto (fun t : ℕ => (Y t) ^ (((t+4:ℕ):ℝ)⁻¹)) atTop (𝓝 (1/16)) := by
  intro D
  refine ⟨_, Bridge.represents_Z D _, fun T ρ δ hr hl => ?_⟩
  have h4 : (1/2:ℝ)^4 = 1/16 := by norm_num
  have hw : ∀ᶠ t : ℕ in atTop, 0 ≤ ρ t ∧ (t:ℝ)*(δ t)^2 ≤ T ∧ (D = true ∨ ρ t = 0) := by
    filter_upwards [hl] with t ht
    exact ⟨ht.1, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right t 4))
      (sq_nonneg _)).trans ht.2.1, ht.2.2⟩
  have h := OneSide.sharp (a := 2) (b := 4) (θ := 1/16) (by omega) (by omega) (by norm_num) h4.ge hr hw
  have hx (t : ℕ) := (OneSide.residual_eq D (1/16) 2 4 t (ρ t) (δ t)).1
  have hy (t : ℕ) := (OneSide.residual_eq D (1/16) 2 4 t (ρ t) (δ t)).2
  simp only [OneSide.positiveRate, hx, hy, h4] at h
  simp only [Bridge.probability_eq]
  exact ⟨h.1.1.and h.2.1.1, h.1.2, h.2.1.2⟩

#print axioms boundary_line

/-- Fourth line. With the column sums the error has a base strictly below
the cutoff, for every cutoff from 1/32 on and including 1/32 itself. -/
theorem both_line :
    ∀ θ : ℝ, 1/32 ≤ θ → ∀ D : Bool,
      ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D θ Z ∧
        ∀ T : ℝ, ∃ c ε : ℝ, 0 < c ∧ c < θ ∧ 0 < ε ∧
          ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
            0 ≤ ρ → ρ ≤ ε → ((t+4:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
              |rankProbability (t+2) (t+4) ρ δ (fun r => r ≤ t) -
                (Z (t+2) 2 (t+4) ρ δ + Z (t+4) 4 (t+2) ρ δ)| ≤ c^(t+4) ∧
              |rankProbability (t+2) (t+4) ρ δ (fun r => r = t) -
                ((Z (t+2) 2 (t+4) ρ δ - Z (t+2) 3 (t+4) ρ δ) +
                  (Z (t+4) 4 (t+2) ρ δ - Z (t+4) 5 (t+2) ρ δ))| ≤ c^(t+4) := by
  intro θ hθ D
  refine ⟨_, Bridge.represents_Z D θ, fun T => ?_⟩
  obtain ⟨γ, ε, hγ, hγθ, hε, _, h⟩ :=
    OneSide.uniform_shapes true (fun _ => square_gap) D T (show 0 < θ by linarith)
  refine ⟨γ, ε, hγ, hγθ, hε, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 4).eventually h] with t ht ρ δ hρ hρε hδ hD
  have hcut : OneSide.rangeOK true θ (t+2-t) (t+4-t) := by
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact le_trans (by norm_num) hθ
  have hx := ht ρ δ hρ hρε hδ hD _ le_rfl (t+2) (t+4) t (by omega) (by omega) (by omega) hcut
  unfold OneSide.bothFormulas sides at hx
  dsimp only at hx
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, add_sub_add_comm] at hx
  rw [Bridge.probability_eq, Bridge.probability_eq]
  exact hx

#print axioms both_line

/-- The column list is empty above 1/16. From 1/16 down it is nonempty for
every n ≥ 5. -/
theorem column_terms_enter :
    ∀ (θ : ℝ) (D : Bool),
      (1/16 < θ → ∀ (n : ℕ) (V : Space n), ¬ Admissible D θ 4 V) ∧
      (θ ≤ 1/16 → ∀ n : ℕ, 5 ≤ n → ∃ V : Space n, Admissible D θ 4 V) := by
  intro θ D
  have h4 : (1/2:ℝ)^4 = 1/16 := by norm_num
  refine ⟨fun hθ n V hV => not_listed (by rwa [h4]) V ((Bridge.admissible_iff V).mp hV), ?_⟩
  intro hθ n hn
  obtain ⟨V, hV⟩ := family_nonempty (n := n) (d := 4) (by omega)
  exact ⟨V, (Bridge.admissible_iff V).mpr (listed_of_family hV le_rfl (by rwa [h4]) D)⟩

#print axioms column_terms_enter

/-- At the cutoff 1/16 both signed row errors equal the column sum C₄ up
to a strictly smaller base, and C₅ is zero. -/
theorem row_errors_are_columns :
    ∀ D : Bool, ∃ Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ, Represents D (1/16) Z ∧
      (∀ (n l : ℕ) (ρ δ : ℝ), Z n 5 l ρ δ = 0) ∧
      ∀ T : ℝ, ∃ c ε : ℝ, 0 < c ∧ c < 1/16 ∧ 0 < ε ∧
        ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ,
          0 ≤ ρ → ρ ≤ ε → ((t+4:ℕ):ℝ)*δ^2 ≤ T → (D = true ∨ ρ = 0) →
            |(rankProbability (t+2) (t+4) ρ δ (fun r => r ≤ t) - Z (t+2) 2 (t+4) ρ δ) -
              Z (t+4) 4 (t+2) ρ δ| ≤ c^(t+4) ∧
            |(rankProbability (t+2) (t+4) ρ δ (fun r => r = t) -
                (Z (t+2) 2 (t+4) ρ δ - Z (t+2) 3 (t+4) ρ δ)) -
              Z (t+4) 4 (t+2) ρ δ| ≤ c^(t+4) := by
  intro D
  have h5 (n l : ℕ) (r p b : ℝ) : Z D (1/16) n 5 l r p b = 0 :=
    OneSide.Z_above_pivot (by norm_num) D n l r p b
  refine ⟨_, Bridge.represents_Z D _, fun n l ρ δ => h5 n l _ _ _, fun T => ?_⟩
  obtain ⟨γ, ε, hγ, hγθ, hε, _, h⟩ :=
    OneSide.uniform_shapes (θ := 1/16) false (fun h => by simp at h) D T (by norm_num)
  refine ⟨γ, ε, hγ, hγθ, hε, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 4).eventually h] with t ht ρ δ hρ hρε hδ hD
  have hcut : OneSide.rangeOK false (1/16) (t+2-t) (t+4-t) := by
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    change (1/2:ℝ)^(2+4-1) < 1/16
    norm_num
  have hx := ht ρ δ hρ hρε hδ hD _ le_rfl (t+2) (t+4) t (by omega) (by omega) (by omega) hcut
  unfold OneSide.bothFormulas sides at hx
  dsimp only at hx
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, add_sub_add_comm, h5, sub_zero] at hx
  rw [Bridge.probability_eq, Bridge.probability_eq, sub_sub, sub_sub]
  exact hx

#print axioms row_errors_are_columns

/-- The spaces in C₄ are exactly the signed copies with n−4 nonempty
classes. They have codimension four, mass 1/16 and weight one. -/
theorem column_spaces :
    ∀ (D : Bool) (n : ℕ),
      (∀ V : Space n, Admissible D (1/16) 4 V ↔
        ∃ (k : ℕ) (f : Fin n → Fin k) (e : Fin n → Bool),
          k + 4 = n ∧ Function.Surjective f ∧ copySpace f e = V) ∧
      ∀ (L : Finset (Space n)) (w : Space n → ℝ), WeightedList D (1/16) 4 L w →
        ∀ V ∈ L, finrank ℝ V + 4 = n ∧ fairMass V = 1/16 ∧ w V = 1 := by
  intro D n
  have h4 : (1/16:ℝ) = (1/2)^4 := by norm_num
  have hiff (V : Space n) : Admissible D (1/16) 4 V ↔ V ∈ Partition.family n 4 := by
    rw [Bridge.admissible_iff, h4]
    exact Links.listed_iff_family
  refine ⟨fun V => (hiff V).trans (Bridge.copy_iff V 4), fun L w hL V hV => ?_⟩
  have hF := (hiff V).mp ((hL.1 V).mp hV)
  refine ⟨(mem_filter.mp hF).2.1, (Links.fair_family hF).trans h4.symm, ?_⟩
  rw [h4] at hL
  exact (Bridge.weights hL (OrderDual.toDual ⟨V, Links.listed_iff_family.mpr hF⟩)).trans
    (Links.weight_one _)

#print axioms column_spaces

/-- There are 16 S(n,n−4) of them. Fair signs give the closed form of C₄. -/
theorem column_sum :
    ∀ (D : Bool) (Z : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ), Represents D (1/16) Z → ∀ n : ℕ, 4 ≤ n →
      {V : Space n | Admissible D (1/16) 4 V}.ncard = 16 * Nat.stirlingSecond n (n-4) ∧
      Z n 4 (n-2) 0 0 = 16 * (Nat.stirlingSecond n (n-4) : ℝ) * (1/16)^(n-2) := by
  intro D Z hZ n hn
  have h4 : (1/16:ℝ) = (1/2)^4 := by norm_num
  constructor
  · have he : {V : Space n | Admissible D (1/16) 4 V} = ↑(Partition.family n 4) := by
      ext V
      rw [Set.mem_ofPred_eq, Bridge.admissible_iff, h4]
      exact Links.listed_iff_family
    rw [he, Set.ncard_coe_finset, Partition.card_family, Partition.A, ite_eq_left hn]
    norm_num
  · rw [Bridge.represents_eq hZ, h4, show pos 0 0 = 1/2 by norm_num [pos],
      show neg 0 0 = 1/2 by norm_num [neg], Links.fair_Z_grid D n 4 (n-2) hn, pow_mul]
    norm_num

#print axioms column_sum

end FiniteMath.Verification.ExpansionRectExample
end
