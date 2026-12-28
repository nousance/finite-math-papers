module

public import Review.MarginSystemProof.Pieces

@[expose] public section

/-! # Lemma 5.1 on whole tables

The pivot rows are determined, the other rows of U are free with the right weight,
and the remaining rows satisfy one system of equations. -/

noncomputable section
namespace MarginSystem
open MarginGood Finset MarginCost
open scoped Classical

/-- The rows of U that are no pivots. -/
abbrev Exposed {m k₁ : ℕ} (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) := {i : Fin m // i ∈ U ∧ ∀ a, i ≠ P a}

/-- The regular tables with given short relations and one system of equations. -/
def oneSystem {m n k₁ r : ℕ} {t : Fin r → ℕ} (a c : ℕ) (w : Fin k₁ → Fin m → ZMod 2) (q : Fin k₁ → ZMod 2)
    (v : Fin m → Grp t) (d : Grp t) : Finset (Fin m → Fin n → Bool) :=
  {X | ((∀ i, ∑ j, (X i j).toNat = a) ∧ ∀ j, ∑ i, (X i j).toNat = c) ∧
    (∀ b j, ∑ i, (if X i j then w b i else 0) = q b) ∧ ∀ j, ∑ i, (if X i j then v i else 0) = d}

lemma card_row (n a : ℕ) : #{x : Fin n → Bool | ∑ j, (x j).toNat = a} = n.choose a := by
  have : n.choose a = #(powersetCard a (univ : Finset (Fin n))) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [this]
  apply card_nbij' (fun x => univ.filter fun j => x j = true) (fun s j => decide (j ∈ s))
  · intro x hx
    have := (mem_filter.1 (mem_coe.1 hx)).2
    refine mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, ?_⟩)
    rw [← this, card_filter]
    apply sum_congr rfl; intro j _; cases x j <;> simp
  · intro s hs
    obtain ⟨-, h⟩ := mem_powersetCard.1 (mem_coe.1 hs)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have e : ∀ j, (decide (j ∈ s)).toNat = if j ∈ s then 1 else 0 := by
      intro j; by_cases hj : j ∈ s <;> simp [hj]
    simp only [e]
    rw [← h, sum_boole]
    simp
  · intro x _; funext j; simp
  · intro s _; ext j; simp

theorem one_system_count {m n k₁ r M : ℕ} {t : Fin r → ℕ} {a c Λ : ℕ} (U : Finset (Fin m))
    (P : Fin k₁ ↪ Fin m) (hP : ∀ b, P b ∈ U) (σ : Fin M ≃ {i // i ∉ U}) (w : Fin k₁ → Fin m → ZMod 2)
    (hw : ∀ b b', w b (P b') = if b = b' then 1 else 0) (q : Fin k₁ → ZMod 2) (v : Fin m → Grp t)
    (vP : ∀ b, v (P b) = 0) (d : Grp t) (E : (Fin M → Bool) → Prop)
    (hE : ∀ X ∈ oneSystem (n := n) a c w q v d, ∀ j, E fun i => X (σ i) j)
    (L : (Exposed U P → Fin n → Bool) → Finset (Fin n → ℕ)) (cL : ∀ A, #(L A) ≤ Λ)
    (hL : ∀ X ∈ oneSystem (n := n) a c w q v d, (fun j => ∑ i, (X (σ i) j).toNat) ∈ L fun i => X i)
    {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ (ω : Fin n → Grp t) (col : Fin n → ℕ),
      (#{Z : Fin n → Fin M → Bool | ((∀ i, ∑ j, (Z j i).toNat = a) ∧ ∀ j, ∑ i, (Z j i).toNat = col j) ∧
        ∀ j, E (Z j) ∧ pick (fun i => v (σ i)) (Z j) = ω j} : ℝ) ≤ B) :
    (#(oneSystem (n := n) a c w q v d) : ℝ) ≤ (n.choose a : ℝ) ^ (#U - k₁) * (Λ * B) := by
  let rows : Finset (Exposed U P → Fin n → Bool) := Fintype.piFinset fun _ => {x | ∑ j, (x j).toNat = a}
  let rest : (Exposed U P → Fin n → Bool) → (Fin n → ℕ) → Finset (Fin n → Fin M → Bool) := fun A col =>
    {Z | ((∀ i, ∑ j, (Z j i).toNat = a) ∧ ∀ j, ∑ i, (Z j i).toNat = col j) ∧
        ∀ j, E (Z j) ∧ pick (fun i => v (σ i)) (Z j) = d - ∑ i : Exposed U P, if A i j then v i else 0}
  have cE : Fintype.card (Exposed U P) = #U - k₁ := by
    rw [Fintype.card_subtype]
    have : univ.filter (fun i => i ∈ U ∧ ∀ b, i ≠ P b) = U \ univ.map P := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_map, not_exists, ne_eq, eq_comm]
    rw [this, card_sdiff_of_subset, card_map, card_univ, Fintype.card_fin]
    intro i hi
    obtain ⟨b, -, rfl⟩ := mem_map.1 hi
    exact hP b
  have cR : #rows = n.choose a ^ (#U - k₁) := by
    rw [Fintype.card_piFinset]
    simp only [card_row, prod_const, card_univ, cE]
  -- splitting a sum over all rows
  have split : ∀ (f : Fin m → Grp t), (∀ b, f (P b) = 0) →
      ∑ i, f i = ∑ i : Exposed U P, f i + ∑ i, f (σ i) := by
    intro f hf
    have h1 : ∑ i, f (σ i) = ∑ i ∈ univ.filter (fun i => i ∉ U), f i := by
      rw [σ.sum_comp fun i : {i // i ∉ U} => f i, ← sum_subtype_eq_sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext; simp
    have h2 : ∑ i : Exposed U P, f i = ∑ i ∈ univ.filter (fun i => i ∈ U ∧ ∀ b, i ≠ P b), f i := by
      rw [← sum_subtype_eq_sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext; simp
    rw [h1, h2, ← sum_filter_add_sum_filter_not univ (· ∈ U)]
    congr 1
    symm
    apply sum_subset
    · intro i hi; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩
    · intro i hi hn
      have : ¬ ∀ b, i ≠ P b := fun h => hn (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2, h⟩)
      push Not at this
      obtain ⟨b, rfl⟩ := this
      exact hf b
  have inj : #(oneSystem (n := n) a c w q v d) ≤ #(rows.sigma fun A => (L A).biUnion (rest A)) := by
    apply card_le_card_of_injOn (fun X => ⟨fun i => X i, fun j i => X (σ i) j⟩)
    · intro X hX
      have hX' := mem_coe.1 hX
      obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := mem_filter.1 hX'
      refine mem_coe.2 (mem_sigma.2 ⟨?_, ?_⟩)
      · rw [Fintype.mem_piFinset]; intro i; exact mem_filter.2 ⟨mem_univ _, h1 i⟩
      · refine mem_biUnion.2 ⟨_, hL X hX', mem_filter.2 ⟨mem_univ _, ⟨fun i => h1 _, fun j => rfl⟩, fun j => ⟨hE X hX' j, ?_⟩⟩⟩
        rw [eq_sub_iff_add_eq, add_comm, ← h4 j, split _ fun b => by rw [vP]; simp]
        rfl
    · intro X hX X' hX' e
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      obtain ⟨-, -, h3, -⟩ := mem_filter.1 (mem_coe.1 hX)
      obtain ⟨-, -, h3', -⟩ := mem_filter.1 (mem_coe.1 hX')
      apply pivots_determined P w hw q h3 h3'
      intro i hi
      by_cases hU : i ∈ U
      · exact congrFun e.1 ⟨i, hU, hi⟩
      · funext j
        have := congrFun (congrFun e.2 j) (σ.symm ⟨i, hU⟩)
        simpa using this
  have fib : ∀ A ∈ rows, (#((L A).biUnion (rest A)) : ℝ) ≤ Λ * B := by
    intro A _
    calc (#((L A).biUnion (rest A)) : ℝ) ≤ ∑ col ∈ L A, (#(rest A col) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _col ∈ L A, B := sum_le_sum fun col _ => hB _ col
      _ = #(L A) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by have := cL A; gcongr
  calc _ ≤ (#(rows.sigma fun A => (L A).biUnion (rest A)) : ℝ) := by exact_mod_cast inj
    _ = ∑ A ∈ rows, (#((L A).biUnion (rest A)) : ℝ) := by rw [card_sigma]; push_cast; rfl
    _ ≤ ∑ _A ∈ rows, Λ * B := sum_le_sum fib
    _ = _ := by rw [sum_const, nsmul_eq_mul, cR]; push_cast; rfl

end MarginSystem
