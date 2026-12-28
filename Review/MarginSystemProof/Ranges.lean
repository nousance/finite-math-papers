module

public import Review.MarginSystemProof.SystemCount

@[expose] public section

/-! # The two ranges of the short relations

The column sums left for the rows outside U, and the window on the first block. -/

noncomputable section
namespace MarginSystem
open MarginGood Finset MarginCost
open scoped Classical

variable {m n k₁ r M : ℕ} {t : Fin r → ℕ} {a c : ℕ}

/-- When the short relations live on U, the exposed rows fix all rows of U. -/
lemma rows_fixed {U : Finset (Fin m)} (P : Fin k₁ ↪ Fin m) (hP : ∀ b, P b ∈ U)
    {w : Fin k₁ → Fin m → ZMod 2} (hw : ∀ b b', w b (P b') = if b = b' then 1 else 0)
    (sup : ∀ b, ∀ i ∉ U, w b i = 0) {q : Fin k₁ → ZMod 2} {v : Fin m → Grp t} {d : Grp t}
    {X X' : Fin m → Fin n → Bool} (h : X ∈ oneSystem a c w q v d) (h' : X' ∈ oneSystem a c w q v d)
    (same : ∀ i ∈ U, (∀ b, i ≠ P b) → X i = X' i) : ∀ i ∈ U, X i = X' i := by
  obtain ⟨-, -, h3, -⟩ := mem_filter.1 h
  obtain ⟨-, -, h3', -⟩ := mem_filter.1 h'
  have cut : ∀ (Y : Fin m → Fin n → Bool) b j,
      ∑ i, (if (if i ∈ U then Y i else fun _ => false) j then w b i else 0) = ∑ i, if Y i j then w b i else 0 := by
    intro Y b j
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ U
    · simp [hi]
    · simp [hi, sup b i hi]
  have e := pivots_determined P w hw q (X := fun i => if i ∈ U then X i else fun _ => false)
    (X' := fun i => if i ∈ U then X' i else fun _ => false) (fun b j => (cut X b j).trans (h3 b j))
    (fun b j => (cut X' b j).trans (h3' b j)) (by
      intro i hi
      by_cases hU : i ∈ U
      · simp only [hU, ite_true]; exact same i hU hi
      · simp only [hU, ite_false])
  intro i hi
  have := congrFun e i
  simpa only [hi, ite_true] using this

lemma rest_sum {U : Finset (Fin m)} (σ : Fin M ≃ {i // i ∉ U}) (f : Fin m → ℕ) :
    ∑ i ∈ U, f i + ∑ i, f (σ i) = ∑ i, f i := by
  have h1 : ∑ i, f (σ i) = ∑ i ∈ univ.filter (fun i => i ∉ U), f i := by
    rw [σ.sum_comp fun i : {i // i ∉ U} => f i, ← sum_subtype_eq_sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext; simp
  rw [h1, ← sum_filter_add_sum_filter_not univ (· ∈ U)]
  congr 1
  apply sum_congr _ fun _ _ => rfl
  ext; simp

/-- First range: one list of column sums for given exposed rows. -/
theorem lists_first {U : Finset (Fin m)} (P : Fin k₁ ↪ Fin m) (hP : ∀ b, P b ∈ U) (σ : Fin M ≃ {i // i ∉ U})
    {w : Fin k₁ → Fin m → ZMod 2} (hw : ∀ b b', w b (P b') = if b = b' then 1 else 0)
    (sup : ∀ b, ∀ i ∉ U, w b i = 0) (q : Fin k₁ → ZMod 2) (v : Fin m → Grp t) (d : Grp t) :
    ∃ L : (Exposed U P → Fin n → Bool) → Finset (Fin n → ℕ), (∀ A, #(L A) ≤ 1) ∧
      ∀ X ∈ oneSystem (n := n) a c w q v d, (fun j => ∑ i, (X (σ i) j).toNat) ∈ L fun i => X i := by
  refine ⟨fun A => ((oneSystem (n := n) a c w q v d).filter fun X => (fun i : Exposed U P => X i) = A).image
    fun X j => ∑ i, (X (σ i) j).toNat, ?_, ?_⟩
  · intro A
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hx
    obtain ⟨X', hX', rfl⟩ := mem_image.1 hy
    obtain ⟨g1, g2⟩ := mem_filter.1 hX
    obtain ⟨g1', g2'⟩ := mem_filter.1 hX'
    have fixed := rows_fixed P hP hw sup g1 g1' fun i hi hb =>
      congrFun (g2.trans g2'.symm) ⟨i, hi, hb⟩
    obtain ⟨-, ⟨-, c1⟩, -⟩ := mem_filter.1 g1
    obtain ⟨-, ⟨-, c2⟩, -⟩ := mem_filter.1 g1'
    funext j
    have e1 := rest_sum σ fun i => (X i j).toNat
    have e2 := rest_sum σ fun i => (X' i j).toNat
    have e3 : ∑ i ∈ U, (X i j).toNat = ∑ i ∈ U, (X' i j).toNat := sum_congr rfl fun i hi => by rw [fixed i hi]
    have h1 := c1 j
    have h2 := c2 j

    omega
  · intro X hX
    exact mem_image_of_mem _ (mem_filter.2 ⟨hX, rfl⟩)

/-- Second range: U consists of the pivots, and there are few lists. -/
theorem lists_second {U : Finset (Fin m)} (P : Fin k₁ ↪ Fin m) (cU : #U = k₁) (σ : Fin M ≃ {i // i ∉ U})
    (w : Fin k₁ → Fin m → ZMod 2) (q : Fin k₁ → ZMod 2) (v : Fin m → Grp t) (d : Grp t) :
    ∃ L : (Exposed U P → Fin n → Bool) → Finset (Fin n → ℕ), (∀ A, #(L A) ≤ (k₁ + 1) ^ n) ∧
      ∀ X ∈ oneSystem (n := n) a c w q v d, (fun j => ∑ i, (X (σ i) j).toNat) ∈ L fun i => X i := by
  refine ⟨fun _ => Fintype.piFinset fun _ => Finset.Icc (c - k₁) c, fun _ => few_lists n k₁ c, fun X hX => ?_⟩
  obtain ⟨-, ⟨-, c1⟩, -⟩ := mem_filter.1 hX
  rw [Fintype.mem_piFinset]
  intro j
  have e1 := rest_sum σ fun i => (X i j).toNat
  have h1 := c1 j
  have b : ∑ i ∈ U, (X i j).toNat ≤ k₁ := by
    calc _ ≤ ∑ _i ∈ U, 1 := sum_le_sum fun i _ => Bool.toNat_le _
      _ = k₁ := by simp [cU]

  rw [Finset.mem_Icc]
  omega

/-- A column with the right sum lies in the window of the first block. -/
theorem window_regular {p dd : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hc : (c : ℝ) = p * m) {U : Finset (Fin m)}
    (σ : Fin M ≃ {i // i ∉ U}) (I : Finset (Fin M)) (hI : (m : ℝ) - #I ≤ dd) (x : Fin m → Bool)
    (hx : ∑ i, (x i).toNat = c) : window p dd I fun i => x (σ i) := by
  let J : Finset (Fin m) := I.image fun i => (σ i : Fin m)
  have inj : Set.InjOn (fun i => (σ i : Fin m)) I := fun i _ j _ h => σ.injective (Subtype.ext h)
  have cJ : #J = #I := card_image_of_injOn inj
  have sJ : ∑ i ∈ I, (if x (σ i) then (1 : ℝ) else 0) = ∑ i ∈ J, if x i then (1 : ℝ) else 0 :=
    (sum_image (f := fun i => if x i then (1 : ℝ) else 0) inj).symm
  have tot : ∑ i, (if x i then (1 : ℝ) else 0) = c := by
    rw [← hx]; push_cast
    apply sum_congr rfl; intro i _; cases x i <;> simp
  have split := sum_add_sum_compl J fun i => if x i then (1 : ℝ) else 0
  have cc : (#Jᶜ : ℝ) = m - #I := by
    rw [card_compl, Fintype.card_fin, cJ, Nat.cast_sub]
    rw [← cJ]; simpa using card_le_univ J
  have lo : 0 ≤ ∑ i ∈ Jᶜ, (if x i then (1 : ℝ) else 0) := sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hi : ∑ i ∈ Jᶜ, (if x i then (1 : ℝ) else 0) ≤ m - #I := by
    rw [← cc]
    calc _ ≤ ∑ _i ∈ Jᶜ, (1 : ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = _ := by simp
  have D0 : 0 ≤ (m : ℝ) - #I := lo.trans hi
  unfold window
  rw [sJ, abs_le]
  rw [tot, hc] at split
  have k1 : p * ((m : ℝ) - #I) ≤ 1 * (m - #I) := by gcongr
  have k0 : 0 ≤ p * ((m : ℝ) - #I) := mul_nonneg p0 D0
  constructor <;> linarith

/-- Summing one system over the columns. -/
lemma constant_sum {w : Fin k₁ → Fin m → ZMod 2} {q : Fin k₁ → ZMod 2} {v : Fin m → Grp t} {d : Grp t}
    {X : Fin m → Fin n → Bool} (h : X ∈ oneSystem a c w q v d) : n • d = a • ∑ i, v i := by
  obtain ⟨-, ⟨h1, -⟩, -, h4⟩ := mem_filter.1 h
  calc n • d = ∑ j : Fin n, ∑ i, (if X i j then v i else 0) := by simp only [h4]; simp
    _ = ∑ i, ∑ j, (if X i j then v i else 0) := sum_comm
    _ = ∑ i, a • v i := by
        apply sum_congr rfl
        intro i _
        rw [← h1 i, sum_smul]
        apply sum_congr rfl; intro j _
        cases X i j <;> simp
    _ = _ := by rw [smul_sum]

/-- All constants d together cost a factor n^r. -/
theorem all_constants (hn : 0 < n) (w : Fin k₁ → Fin m → ZMod 2) (q : Fin k₁ → ZMod 2) (v : Fin m → Grp t)
    {B : ℝ} (B0 : 0 ≤ B) (h : ∀ d, (#(oneSystem (n := n) a c w q v d) : ℝ) ≤ B) :
    (#(univ.biUnion fun d => oneSystem (n := n) a c w q v d) : ℝ) ≤ (n : ℝ) ^ r * B := by
  have sub : (univ.biUnion fun d => oneSystem (n := n) a c w q v d) ⊆
      ({d : Grp t | n • d = a • ∑ i, v i} : Finset (Grp t)).biUnion fun d => oneSystem (n := n) a c w q v d := by
    intro X hX
    obtain ⟨d, -, hd⟩ := mem_biUnion.1 hX
    exact mem_biUnion.2 ⟨d, mem_filter.2 ⟨mem_univ _, constant_sum hd⟩, hd⟩
  calc _ ≤ ∑ d ∈ ({d : Grp t | n • d = a • ∑ i, v i} : Finset (Grp t)), (#(oneSystem (n := n) a c w q v d) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _d ∈ ({d : Grp t | n • d = a • ∑ i, v i} : Finset (Grp t)), B := sum_le_sum fun d _ => h d
    _ = #({d : Grp t | n • d = a • ∑ i, v i} : Finset (Grp t)) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact_mod_cast few_constants hn t _

end MarginSystem
