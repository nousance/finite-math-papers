module

public import Review.BinaryProductProof.SpanningObserved

@[expose] public section

/-! # Zero-one matrices with repeated and zero lines -/

noncomputable section
namespace SignProjection.Spanning

open Finset
open scoped Classical Nat

variable {d i j m n q : ℕ}

def Binary (M : Matrix (Fin i) (Fin j) ℝ) : Prop := ∀ x y, M x y = 0 ∨ M x y = 1

theorem cons_sign {γ : Fin j → ℝ} (h : ∀ y, IsSign (γ y)) (y : Fin (j+1)) :
    IsSign ((Fin.cons 1 γ : Fin (j+1) → ℝ) y) := by
  refine Fin.cases ?_ (fun y => ?_) y
  · exact Or.inl rfl
  · exact h y

theorem frame_sign {ρ : Fin (i+1) → ℝ} {γ : Fin j → ℝ} (hρ : ∀ x, IsSign (ρ x))
    (hγ : ∀ y, IsSign (γ y)) {M : Matrix (Fin i) (Fin j) ℝ} (bin : Binary M) (x : Fin (i+1))
    (y : Fin (j+1)) : IsSign (signedFrame (ρ, γ, M) x y) := by
  refine ((hρ x).prod (cons_sign hγ y)).prod ?_
  refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y
  · simp [IsSign]
  · simp [IsSign]
  · simp [IsSign]
  · rcases bin x y with h | h <;> simp only [framed_succ, h] <;> norm_num [IsSign]

theorem exists_frame {X : Fin (i+1) → Fin (j+1) → ℝ} (sg : ∀ x y, IsSign (X x y)) :
    ∃ (ρ : Fin (i+1) → ℝ) (γ : Fin j → ℝ) (M : Matrix (Fin i) (Fin j) ℝ),
      (∀ x, IsSign (ρ x)) ∧ (∀ y, IsSign (γ y)) ∧ Binary M ∧ signedFrame (ρ, γ, M) = X := by
  let ρ : Fin (i+1) → ℝ := fun x => X x 0
  let γ : Fin j → ℝ := fun y => X 0 0 * X 0 y.succ
  let M : Matrix (Fin i) (Fin j) ℝ := fun x y =>
    (1 - X x.succ 0 * X 0 0 * X 0 y.succ * X x.succ y.succ) / 2
  have sq : ∀ x y, X x y * X x y = 1 := by
    intro x y
    rcases sg x y with a | a <;> rw [a] <;> norm_num
  refine ⟨ρ, γ, M, fun x => sg x 0, fun y => (sg 0 0).prod (sg 0 y.succ), fun x y => ?_, ?_⟩
  · have h := (((sg x.succ 0).prod (sg 0 0)).prod (sg 0 y.succ)).prod (sg x.succ y.succ)
    simp only [M]
    rcases h with h | h <;> rw [h] <;> norm_num
  · funext x y
    refine Fin.cases ?_ (fun x => ?_) x <;> refine Fin.cases ?_ (fun y => ?_) y
    · simp [signedFrame, ρ]
    · simp only [signedFrame, ρ, γ, Fin.cons_succ, framed_top, mul_zero, sub_zero, mul_one]
      rw [← mul_assoc, sq, one_mul]
    · simp [signedFrame, ρ]
    · simp only [signedFrame, framed_succ, Fin.cons_succ]
      simp only [ρ, γ, M]
      linear_combination (X 0 0 * X 0 0 * (X 0 y.succ * X 0 y.succ) * X x.succ y.succ) * sq x.succ 0 +
        (X 0 y.succ * X 0 y.succ * X x.succ y.succ) * sq 0 0 + X x.succ y.succ * sq 0 y.succ

/-- Every property of zero-one matrices that the signed frames share is counted
`2^(i+j+1)` times. -/
theorem frame_count (p : (Fin (i+1) → Fin (j+1) → ℝ) → Prop) (p' : Matrix (Fin i) (Fin j) ℝ → Prop)
    (h : ∀ ρ γ M, (∀ x, IsSign (ρ x)) → (∀ y, IsSign (γ y)) → Binary M →
      (p (signedFrame (ρ, γ, M)) ↔ p' M)) :
    {X : Fin (i+1) → Fin (j+1) → ℝ | (∀ x y, IsSign (X x y)) ∧ p X}.ncard =
      2^(i+1+j) * {M : Matrix (Fin i) (Fin j) ℝ | Binary M ∧ p' M}.ncard := by
  have e : {X : Fin (i+1) → Fin (j+1) → ℝ | (∀ x y, IsSign (X x y)) ∧ p X} =
      signedFrame '' ({v | ∀ x, IsSign (v x)} ×ˢ {v | ∀ x, IsSign (v x)} ×ˢ
        {M : Matrix (Fin i) (Fin j) ℝ | Binary M ∧ p' M}) := by
    ext X
    constructor
    · rintro ⟨sg, hp⟩
      obtain ⟨ρ, γ, M, hρ, hγ, bin, rfl⟩ := exists_frame sg
      exact ⟨(ρ, γ, M), ⟨hρ, hγ, bin, (h ρ γ M hρ hγ bin).mp hp⟩, rfl⟩
    · rintro ⟨⟨ρ, γ, M⟩, ⟨hρ, hγ, bin, hp⟩, rfl⟩
      exact ⟨frame_sign hρ hγ bin, (h ρ γ M hρ hγ bin).mpr hp⟩
  have inj : Set.InjOn signedFrame ({v | ∀ x, IsSign (v x)} ×ˢ {v | ∀ x, IsSign (v x)} ×ˢ
      {M : Matrix (Fin i) (Fin j) ℝ | Binary M ∧ p' M}) :=
    signedFrame_injOn.mono (Set.prod_mono subset_rfl (Set.prod_mono subset_rfl (Set.subset_univ _)))
  rw [e, Set.InjOn.ncard_image inj, Set.ncard_prod, Set.ncard_prod, signs_card, signs_card,
    ← mul_assoc, ← pow_add]

/-! ## Partition by numbers of types -/

theorem signs_finite (m n : ℕ) : {X : Fin m → Fin n → ℝ | ∀ x y, IsSign (X x y)}.Finite := by
  refine Set.Finite.subset (finite_toSet (Fintype.piFinset fun _ : Fin m => cube (Fin n))) fun X h => ?_
  exact mem_coe.mpr (Fintype.mem_piFinset.mpr fun x => mem_cube.mpr (h x))

theorem ncard_fibres {α : Type*} {p : α → Prop} {s : Set α} (hs : s.Finite) (sub : ∀ x, p x → x ∈ s)
    (f : α → ℕ) (t : Finset ℕ) (h : ∀ x, p x → f x ∈ t) :
    {x | p x}.ncard = ∑ k ∈ t, {x | p x ∧ f x = k}.ncard := by
  have fin : {x | p x}.Finite := hs.subset sub
  rw [Set.ncard_eq_toFinset_card _ fin, card_eq_sum_card_fiberwise (f := f) (t := t)
    fun x hx => mem_coe.mpr (h x (fin.mem_toFinset.mp (mem_coe.mp hx)))]
  refine sum_congr rfl fun k _ => ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

theorem types_pos (X : Fin (m+1) → Space n) : 1 ≤ types X := by
  have fin : {T : Set (Space n) | ∃ i, T = {X i, -X i}}.Finite :=
    (Set.finite_range fun i => ({X i, -X i} : Set (Space n))).subset fun T ⟨i, h⟩ => ⟨i, h.symm⟩
  exact (Set.ncard_pos fin).mpr ⟨_, 0, rfl⟩

theorem types_le (X : Fin m → Space n) : types X ≤ m := by
  have e : {T : Set (Space n) | ∃ i, T = {X i, -X i}} =
      ((univ.image fun i => ({X i, -X i} : Set (Space n)) : Finset _) : Set (Set (Space n))) := by
    ext T
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  rw [types, e, Set.ncard_coe_finset]
  exact card_image_le.trans (by simp)

theorem by_types (p : (Fin (m+1) → Fin n → ℝ) → Prop) :
    {X : Fin (m+1) → Fin n → ℝ | (∀ x y, IsSign (X x y)) ∧ p X}.ncard =
      ∑ i ∈ range (m+1), {X : Fin (m+1) → Fin n → ℝ |
        (∀ x y, IsSign (X x y)) ∧ types X = i+1 ∧ p X}.ncard := by
  rw [ncard_fibres (signs_finite (m+1) n) (fun X h => h.1) (fun X => types X - 1) (range (m+1))
    fun X _ => mem_range.mpr (by have := types_pos X; have := types_le X; omega)]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ext X
  have := types_pos X
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩

/-- All zero-one matrices, by rank and capacity. -/
theorem labels_refined (d m n q : ℕ) :
    {M : Matrix (Fin m) (Fin n) ℝ | Binary M ∧ M.rank = d ∧ capacity M = q}.ncard =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
        J d (i+1) (j+1) q * Nat.stirlingSecond (m+1) (i+1) * Nat.stirlingSecond (n+1) (j+1) := by
  have h := frame_count (i := m) (j := n)
    (fun X => Module.finrank ℝ (columns X) = d+1 ∧ cap X = 2*q)
    (fun M => M.rank = d ∧ capacity M = q) fun ρ γ M hρ hγ _ => by
      rw [rank_frame hρ hγ, cap_frame hρ hγ]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  apply mul_left_cancel₀ (show (2^(m+1+n) : ℕ) ≠ 0 by positivity)
  rw [← h, by_types, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have turn : {X : Fin (m+1) → Fin (n+1) → ℝ | (∀ x y, IsSign (X x y)) ∧ types X = i+1 ∧
      Module.finrank ℝ (columns X) = d+1 ∧ cap X = 2*q}.ncard =
      {Y : Fin (n+1) → Fin (m+1) → ℝ | (∀ x y, IsSign (Y x y)) ∧ types (turned Y) = i+1 ∧
        Module.finrank ℝ (columns (turned Y)) = d+1 ∧ cap (turned Y) = 2*q}.ncard := by
    rw [turned_ncard]
    congr 1
    ext Y
    exact and_congr ⟨fun h x y => h y x, fun h x y => h y x⟩ Iff.rfl
  rw [turn, by_types, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have k := border (r := d+1) (m := m+1) (n := n+1) (a := i+1) (b := j+1) (q := q)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have back : {Y : Fin (n+1) → Fin (m+1) → ℝ | (∀ x y, IsSign (Y x y)) ∧ types Y = j+1 ∧
      types (turned Y) = i+1 ∧ Module.finrank ℝ (columns (turned Y)) = d+1 ∧
        cap (turned Y) = 2*q}.ncard = (kinds (d+1) (m+1) (n+1) (i+1) (j+1) q).ncard := by
    unfold kinds
    rw [turned_ncard (m := m+1)]
    congr 1
    ext Y
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun x y => h1 y x, h3, h2, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun x y => h1 y x, h3, h2, h4⟩
  rw [back, k, show m+1+(n+1)-1 = m+1+n by omega, Nat.add_sub_cancel]
  ring

/-- Basic matrices of rank `d` with `i` rows and `j` columns. -/
def basics (d i j : ℕ) : ℕ := {M : Matrix (Fin i) (Fin j) ℝ | Basic M ∧ M.rank = d}.ncard

theorem binary_finite (i j : ℕ) : {M : Matrix (Fin i) (Fin j) ℝ | Binary M}.Finite := by
  refine Set.Finite.subset (finite_toSet (Fintype.piFinset fun _ : Fin i =>
    Fintype.piFinset fun _ : Fin j => ({0, 1} : Finset ℝ))) fun M h => ?_
  exact mem_coe.mpr (Fintype.mem_piFinset.mpr fun x => Fintype.mem_piFinset.mpr fun y => by
    simpa using h x y)

theorem vectors_card (i : ℕ) : {v : Fin i → ℝ | ∀ x, v x = 0 ∨ v x = 1}.ncard = 2^i := by
  have e : {v : Fin i → ℝ | ∀ x, v x = 0 ∨ v x = 1} =
      ((Fintype.piFinset fun _ : Fin i => ({0, 1} : Finset ℝ)) : Set (Fin i → ℝ)) := by
    ext v
    rw [mem_coe, Fintype.mem_piFinset]
    exact forall_congr' fun x => by simp
  rw [e, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp

theorem vectors_finite (i : ℕ) : {v : Fin i → ℝ | ∀ x, v x = 0 ∨ v x = 1}.Finite :=
  Set.finite_of_ncard_pos (by rw [vectors_card]; positivity)

theorem capacity_le (M : Matrix (Fin i) (Fin j) ℝ) : capacity M ≤ 2^i := by
  rw [← vectors_card]
  exact Set.ncard_le_ncard (fun v h => h.1) (vectors_finite i)

theorem basics_eq (d : ℕ) {i : ℕ} (j : ℕ) {N : ℕ} (hN : 2^i ≤ N) :
    basics d i j = ∑ q ∈ range (N+1), J d (i+1) (j+1) q := by
  rw [basics, ncard_fibres (binary_finite i j) (fun M h => h.1.1) capacity (range (N+1))
    fun M _ => mem_range.mpr (by have := capacity_le M; omega)]
  refine sum_congr rfl fun q _ => ?_
  unfold J
  congr 1
  ext M
  exact and_assoc

theorem capacity_ge {M : Matrix (Fin i) (Fin j) ℝ} (h : Basic M) : j+1 ≤ capacity M := by
  have fin : {v : Fin i → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧
      v ∈ Submodule.span ℝ (Set.range M.col)}.Finite := (vectors_finite i).subset fun v h => h.1
  have sub : ((insert 0 (univ.image M.col) : Finset (Fin i → ℝ)) : Set (Fin i → ℝ)) ⊆
      {v : Fin i → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ Submodule.span ℝ (Set.range M.col)} := by
    intro v hv
    rcases mem_insert.mp (mem_coe.mp hv) with rfl | hv
    · exact ⟨fun _ => Or.inl rfl, Submodule.zero_mem _⟩
    · obtain ⟨y, -, rfl⟩ := mem_image.mp hv
      exact ⟨fun x => h.1 x y, Submodule.subset_span ⟨y, rfl⟩⟩
  have card := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset, card_insert_of_notMem, card_image_of_injective _ h.2.2.1, card_univ,
    Fintype.card_fin] at card
  · exact card
  · rw [mem_image]
    rintro ⟨y, -, e⟩
    exact h.2.2.2.2 y e

/-- `C_d(i,j)` is the sum of its refinement, which vanishes unless `b ≤ q ≤ 2^(a-1)`. -/
theorem refinement (d i j : ℕ) :
    basics d i j = ∑ q ∈ Icc (j+1) (2^i), J d (i+1) (j+1) q ∧
    ∀ q, J d (i+1) (j+1) q ≠ 0 → j+1 ≤ q ∧ q ≤ 2^i := by
  have zero : ∀ q, J d (i+1) (j+1) q ≠ 0 → j+1 ≤ q ∧ q ≤ 2^i := by
    intro q h
    obtain ⟨M, hM, -, hq⟩ := Set.nonempty_of_ncard_ne_zero h
    rw [← hq]
    exact ⟨capacity_ge hM, capacity_le M⟩
  refine ⟨?_, zero⟩
  rw [basics_eq d j le_rfl]
  symm
  refine sum_subset (fun q hq => ?_) fun q _ hq => ?_
  · rw [mem_Icc] at hq; rw [mem_range]; omega
  · by_contra h
    exact hq (mem_Icc.mpr (zero q h))

/-- The count of all zero-one matrices through partitions of the labels. -/
theorem labels (d m n : ℕ) :
    {M : Matrix (Fin m) (Fin n) ℝ | Binary M ∧ M.rank = d}.ncard =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
        basics d i j * Nat.stirlingSecond (m+1) (i+1) * Nat.stirlingSecond (n+1) (j+1) := by
  rw [ncard_fibres (binary_finite m n) (fun M h => h.1) capacity (range (2^m+1))
    fun M _ => mem_range.mpr (by have := capacity_le M; omega)]
  have e : ∀ q, {M : Matrix (Fin m) (Fin n) ℝ | (Binary M ∧ M.rank = d) ∧ capacity M = q}.ncard =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
        J d (i+1) (j+1) q * Nat.stirlingSecond (m+1) (i+1) * Nat.stirlingSecond (n+1) (j+1) := by
    intro q
    rw [← labels_refined]
    congr 1
    ext M
    exact and_assoc
  rw [sum_congr rfl fun q _ => e q, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [basics_eq d j (Nat.pow_le_pow_right (by norm_num) (show i ≤ m by have := mem_range.mp hi; omega)),
    sum_mul, sum_mul]

/-- Zero-one matrices with distinct nonzero columns, by capacity. -/
theorem columns_count (d n j q : ℕ) :
    {M : Matrix (Fin n) (Fin j) ℝ | Binary M ∧ (Function.Injective M.col ∧ ∀ y, M.col y ≠ 0) ∧
      M.rank = d ∧ capacity M = q}.ncard =
      ∑ i ∈ range (n+1), Nat.stirlingSecond (n+1) (i+1) * J d (i+1) (j+1) q := by
  have h := frame_count (i := n) (j := j)
    (fun X => Dis (turned X) ∧ Module.finrank ℝ (columns X) = d+1 ∧ cap X = 2*q)
    (fun M => (Function.Injective M.col ∧ ∀ y, M.col y ≠ 0) ∧ M.rank = d ∧ capacity M = q)
    fun ρ γ M hρ hγ _ => by
      rw [rank_frame hρ hγ, cap_frame hρ hγ]
      have cols := frame_dis (M := M.transpose) (cons_sign hγ) hρ
      have flip : Dis (turned (signedFrame (ρ, γ, M))) ↔
          Function.Injective M.col ∧ ∀ y, M.col y ≠ 0 := by
        rw [show turned (signedFrame (ρ, γ, M)) =
          fun y x => (Fin.cons 1 γ : Fin (j+1) → ℝ) y * ρ x * (1 - 2 * framed M.transpose y x) by
            funext y x; rw [framed_transpose, turned, signedFrame, mul_comm (ρ x)]]
        exact cols
      rw [flip]
      refine and_congr Iff.rfl ?_
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  apply mul_left_cancel₀ (show (2^(n+1+j) : ℕ) ≠ 0 by positivity)
  rw [← h, by_types, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have k := rowKinds_card (r := d+1) (m := n+1) (b := j+1) (a := i+1) (q := q)
    (by omega) (by omega) (by omega)
  apply mul_right_cancel₀ (show (2^(i+1) : ℕ) ≠ 0 by positivity)
  refine k.trans ?_
  rw [show i+1+(j+1)-1 = i+1+j by omega, Nat.add_sub_cancel]
  ring

end SignProjection.Spanning
