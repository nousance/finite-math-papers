module

public import Review.MarginEntropyProof.Pivot
public import Review.MarginEntropyProof.Lists

@[expose] public section

/-! # One step of the grid

Paper 8, Section 11.3, "One step" and "Reconstructing the strips". Tables have a fixed
shape; a smaller rectangle is a table which vanishes outside it. -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped Classical

/-- Strings with a prescribed approximate density. -/
lemma string_count {β : Type*} {η p δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    (E : Finset β) :
    (#{S ∈ E.powerset | |(#S : ℝ) - p * #E| ≤ δ} : ℝ) ≤
      Real.exp (#E * Real.binEntropy p + Real.log (1 / η) * δ) := by
  set c := Real.log (1 / η) with hc
  have c0 : 0 ≤ c := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have low : ∀ S ∈ ({S ∈ E.powerset | |(#S : ℝ) - p * #E| ≤ δ} : Finset (Finset β)),
      Real.exp (-(c * δ)) ≤ Real.exp (#E * Real.binEntropy p) * (p ^ #S * (1 - p) ^ (#E - #S)) := by
    intro S hS
    obtain ⟨h3, h4⟩ := mem_filter.1 hS
    refine le_trans (Real.exp_le_exp.2 ?_) (tilt hη h1 h2 (card_le_card (mem_powerset.1 h3)))
    rw [mul_comm p] at h4
    have := mul_le_mul_of_nonneg_left h4 c0
    linarith
  have s1 := card_nsmul_le_sum _ _ _ low
  have s2 : ∑ S ∈ ({S ∈ E.powerset | |(#S : ℝ) - p * #E| ≤ δ} : Finset (Finset β)),
      Real.exp (#E * Real.binEntropy p) * (p ^ #S * (1 - p) ^ (#E - #S)) ≤ Real.exp (#E * Real.binEntropy p) := by
    rw [← mul_sum]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
    rw [sum_pow_mul_eq_add_pow]; simp
  rw [nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at s1
  rw [Real.exp_add]
  exact s1.trans (by gcongr)

variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- The table restricted to a rectangle and zero outside. -/
def mask (X : Finset M) (Y : Finset N) (A : M → N → Bool) : M → N → Bool :=
  fun i j => A i j && decide (i ∈ X ∧ j ∈ Y)

/-- The ones of the table in a rectangle. -/
def cells (A : M → N → Bool) (S : Finset M) (T : Finset N) : Finset (M × N) :=
  {z ∈ S ×ˢ T | A z.1 z.2 = true}

omit [Fintype M] [Fintype N] in
lemma cells_eq {A B : M → N → Bool} {S : Finset M} {T : Finset N} (h : cells A S T = cells B S T)
    {i : M} {j : N} (hi : i ∈ S) (hj : j ∈ T) : A i j = B i j := by
  have := congrArg ((i, j) ∈ ·) h
  simp only [cells, mem_filter, mem_product, hi, hj, true_and, and_self, eq_iff_iff] at this
  exact Bool.eq_iff_iff.2 this

def toMat (ℓ : ℕ) (A : M → N → Bool) : Matrix M N (ZMod ℓ) := Matrix.of fun i j => if A i j then 1 else 0

/-- What is known of the tables in one step. -/
structure Step (ℓ b n : ℕ) [Fact ℓ.Prime] (p ζ δ : ℝ) (X X' : Finset M) (Y Y' : Finset N) (R' Ra Rb : ℕ)
    {u v : ℕ} (gr : Fin u → Fin b → M) (gc : Fin v → Fin b → N) (A₀ A : M → N → Bool) : Prop where
  supp : ∀ i j, A i j = true → i ∈ X' ∧ j ∈ Y'
  base : ∀ i ∈ X, ∀ j ∈ Y, A i j = A₀ i j
  rank : (toMat ℓ A).rank = R'
  rankb : (rowPart X (toMat ℓ A)).rank = Rb
  ranka : (rowPart Y (toMat ℓ A)ᵀ).rank = Ra
  devr : ∀ S ⊆ X' \ X, |(#(cells A S Y) : ℝ) - p * #(S ×ˢ Y)| ≤ δ
  devc : ∀ S ⊆ Y' \ Y, |(#(cells A X S) : ℝ) - p * #(X ×ˢ S)| ≤ δ
  balr : ∀ g, ∑ j ∈ Y', |(#{k | A (gr g k) j = true} : ℝ) / b - p| ≤ ζ * n
  balc : ∀ g, ∑ i ∈ X', |(#{k | A i (gc g k) = true} : ℝ) / b - p| ≤ ζ * n

section
variable {ℓ b n : ℕ} [Fact ℓ.Prime] {p ζ δ : ℝ} {X X' : Finset M} {Y Y' : Finset N} {R' Ra Rb u v : ℕ}
  {gr : Fin u → Fin b → M} {gc : Fin v → Fin b → N} {A₀ : M → N → Bool}

omit [Fact ℓ.Prime] in
lemma sum_picked {β : Type*} {J Y' : Finset β} (hJ : J ⊆ Y') (e : Fin R' ≃ J) (f : β → ℝ) (f0 : ∀ j, 0 ≤ f j) :
    ∑ l, f (e l).1 ≤ ∑ j ∈ Y', f j := by
  rw [Equiv.sum_comp e (fun j : J => f j.1), sum_coe_sort J f]
  exact sum_le_sum_of_subset_of_nonneg hJ fun j _ _ => f0 j

/-- With the pivot lines and the outright entries fixed, the lists determine the table. -/
lemma lists_bound {L : ℝ} (L0 : 0 ≤ L)
    (HL : ∀ V : Matrix (Fin R') (Fin R') (ZMod ℓ), IsUnit V →
      (#{L : (Fin u → Fin b → Fin R' → Bool) × (Fin v → Fin R' → Fin b → Bool) |
          (∀ i, Balanced p ζ n (L.1 i)) ∧ (∀ j, Balanced p ζ n fun i k => L.2 j k i) ∧
            ∀ i j, Compatible V (L.2 j) (L.1 i)} : ℝ) ≤ L)
    (hgr : ∀ g k, gr g k ∈ X') (hgc : ∀ g k, gc g k ∈ Y')
    {badr : Finset M} {badc : Finset N} (covr : ∀ i ∈ X' \ X, i ∈ badr ∨ ∃ g k, gr g k = i)
    (covc : ∀ i ∈ Y' \ Y, i ∈ badc ∨ ∃ g k, gc g k = i)
    {I : Finset M} {J : Finset N} (hI : I ⊆ X') (hJ : J ⊆ Y') (e : Fin R' ≃ I) (f : Fin R' ≃ J)
    (𝒮 : Finset (M → N → Bool)) (hS : ∀ A ∈ 𝒮, Step ℓ b n p ζ δ X X' Y Y' R' Ra Rb gr gc A₀ A)
    (spr : ∀ A ∈ 𝒮, ∀ i, toMat ℓ A i ∈ Submodule.span (ZMod ℓ) (toMat ℓ A '' I))
    (spc : ∀ A ∈ 𝒮, ∀ j, (toMat ℓ A)ᵀ j ∈ Submodule.span (ZMod ℓ) ((toMat ℓ A)ᵀ '' J))
    (d1 : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, cells A (X' \ X) (Y' \ Y) = cells B (X' \ X) (Y' \ Y))
    (d2 : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, cells A (I \ X) Y = cells B (I \ X) Y)
    (d3 : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, cells A X (J \ Y) = cells B X (J \ Y))
    (d4 : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, cells A badr univ = cells B badr univ)
    (d5 : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, cells A univ badc = cells B univ badc) :
    (#𝒮 : ℝ) ≤ L := by
  rcases 𝒮.eq_empty_or_nonempty with h0 | ⟨A₁, h1⟩
  · rw [h0]; simpa using L0
  set r : Fin R' → M := fun k => (e k).1 with hr
  set c : Fin R' → N := fun k => (f k).1 with hc
  have imr : ∀ g : M → (N → ZMod ℓ), g '' I = Set.range fun k => g (r k) := by
    intro g; ext x; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨e.symm ⟨i, hi⟩, by simp [hr]⟩
    · rintro ⟨k, rfl⟩; exact ⟨_, (e k).2, rfl⟩
  have imc : ∀ g : N → (M → ZMod ℓ), g '' J = Set.range fun k => g (c k) := by
    intro g; ext x; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨f.symm ⟨i, hi⟩, by simp [hc]⟩
    · rintro ⟨k, rfl⟩; exact ⟨_, (f k).2, rfl⟩
  have piv : ∀ A ∈ 𝒮, IsUnit ((toMat ℓ A).submatrix r c) ∧
      toMat ℓ A = (toMat ℓ A).submatrix id c * ((toMat ℓ A).submatrix r c)⁻¹ * (toMat ℓ A).submatrix r id := by
    intro A hA
    apply pivot_identity _ _ _ (hS A hA).rank
    · intro i; have := spr A hA i; rw [show toMat ℓ A '' I = Set.range fun k => toMat ℓ A (r k) from imr _] at this; exact this
    · intro j; have := spc A hA j; rw [show (toMat ℓ A)ᵀ '' J = Set.range fun k => (toMat ℓ A)ᵀ (c k) from imc _] at this; exact this
  -- the known entries
  have k0 : ∀ A ∈ 𝒮, ∀ i ∈ X, ∀ j ∈ Y, A i j = A₁ i j := fun A hA i hi j hj =>
    ((hS A hA).base i hi j hj).trans ((hS A₁ h1).base i hi j hj).symm
  have k1 : ∀ A ∈ 𝒮, ∀ i ∈ X' \ X, ∀ j ∈ Y' \ Y, A i j = A₁ i j := fun A hA i hi j hj =>
    cells_eq (d1 A hA A₁ h1) hi hj
  have k2 : ∀ A ∈ 𝒮, ∀ i ∈ I, ∀ j ∈ Y, A i j = A₁ i j := by
    intro A hA i hi j hj
    by_cases hx : i ∈ X
    · exact k0 A hA i hx j hj
    · exact cells_eq (d2 A hA A₁ h1) (mem_sdiff.2 ⟨hi, hx⟩) hj
  have k3 : ∀ A ∈ 𝒮, ∀ i ∈ X, ∀ j ∈ J, A i j = A₁ i j := by
    intro A hA i hi j hj
    by_cases hx : j ∈ Y
    · exact k0 A hA i hi j hx
    · exact cells_eq (d3 A hA A₁ h1) hi (mem_sdiff.2 ⟨hj, hx⟩)
  have k4 : ∀ A ∈ 𝒮, ∀ i ∈ I, ∀ j ∈ J, A i j = A₁ i j := by
    intro A hA i hi j hj
    by_cases hx : i ∈ X
    · exact k3 A hA i hx j hj
    by_cases hy : j ∈ Y
    · exact k2 A hA i hi j hy
    · exact k1 A hA i (mem_sdiff.2 ⟨hI hi, hx⟩) j (mem_sdiff.2 ⟨hJ hj, hy⟩)
  have sq : ∀ A ∈ 𝒮, (toMat ℓ A).submatrix r c = (toMat ℓ A₁).submatrix r c := by
    intro A hA; ext k l
    simp only [toMat, submatrix_apply, of_apply]
    rw [k4 A hA _ (e k).2 _ (f l).2]
  set V := ((toMat ℓ A₁).submatrix r c)⁻¹ with hV
  have uV : IsUnit V := by
    rw [hV, isUnit_iff_isUnit_det]
    exact isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det _).1 (piv A₁ h1).1)
  have entry : ∀ A ∈ 𝒮, ∀ i j, toMat ℓ A i j =
      ∑ l, (∑ k, toMat ℓ A i (c k) * V k l) * toMat ℓ A (r l) j := by
    intro A hA i j
    have := congrFun (congrFun (piv A hA).2 i) j
    rw [sq A hA, Matrix.mul_apply] at this
    simp only [Matrix.mul_apply, submatrix_apply, id] at this
    exact this
  refine le_trans ?_ (HL V uV)
  norm_cast
  refine card_le_card_of_injOn
    (fun A => (fun g k l => A (gr g k) (c l), fun h l k => A (r l) (gc h k))) ?_ ?_
  · intro A hA
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun g => ?_, fun g => ?_, fun g h k k' => ?_⟩)
    · exact (sum_picked hJ f (fun j => |(#{k | A (gr g k) j = true} : ℝ) / b - p|) fun _ => abs_nonneg _).trans
        ((hS A hA).balr g)
    · exact (sum_picked hI e (fun i => |(#{k | A i (gc g k) = true} : ℝ) / b - p|) fun _ => abs_nonneg _).trans
        ((hS A hA).balc g)
    · have en := entry A hA (gr g k) (gc h k')
      have : (residues ℓ (fun k l => A (gr g k) (c l)) * V * residues ℓ (fun l k => A (r l) (gc h k))) k k' =
          toMat ℓ A (gr g k) (gc h k') := by
        rw [en, Matrix.mul_apply]
        simp only [Matrix.mul_apply]; rfl
      rw [this]; simp only [toMat, of_apply]; split <;> simp
  · intro A hA B hB hAB
    have a1 : ∀ g k l, A (gr g k) (c l) = B (gr g k) (c l) := fun g k l =>
      congrFun (congrFun (congrFun (congrArg Prod.fst hAB) g) k) l
    have a2 : ∀ h l k, A (r l) (gc h k) = B (r l) (gc h k) := fun h l k =>
      congrFun (congrFun (congrFun (congrArg Prod.snd hAB) h) l) k
    have back : ∀ i j, toMat ℓ A i j = toMat ℓ B i j → A i j = B i j := by
      intro i j h
      simp only [toMat, of_apply] at h
      cases hA' : A i j <;> cases hB' : B i j <;> rw [hA', hB'] at h <;> simp at h ⊢
    have same : ∀ {i j}, A i j = B i j → toMat ℓ A i j = toMat ℓ B i j := by
      intro i j h; simp only [toMat, of_apply, h]
    have rowJ : ∀ i ∈ X', ∀ l, A i (c l) = B i (c l) := by
      intro i hi l
      by_cases hx : i ∈ X
      · exact (k3 A hA i hx _ (f l).2).trans (k3 B hB i hx _ (f l).2).symm
      rcases covr i (mem_sdiff.2 ⟨hi, hx⟩) with h | ⟨g, k, rfl⟩
      · exact cells_eq (d4 A hA B hB) h (mem_univ _)
      · exact a1 g k l
    have colI : ∀ j ∈ Y', ∀ l, A (r l) j = B (r l) j := by
      intro j hj l
      by_cases hy : j ∈ Y
      · exact (k2 A hA _ (e l).2 j hy).trans (k2 B hB _ (e l).2 j hy).symm
      rcases covc j (mem_sdiff.2 ⟨hj, hy⟩) with h | ⟨g, k, rfl⟩
      · exact cells_eq (d5 A hA B hB) (mem_univ _) h
      · exact a2 g l k
    funext i j
    by_cases h : i ∈ X' ∧ j ∈ Y'
    · apply back
      rw [entry A hA, entry B hB]
      refine sum_congr rfl fun l _ => ?_
      rw [same (colI j h.2 l)]
      congr 1
      exact sum_congr rfl fun k _ => by rw [same (rowJ i h.1 k)]
    · have h1 : A i j = false := by
        by_contra hh; exact h ((hS A hA).supp i j (by simpa using hh))
      have h2 : B i j = false := by
        by_contra hh; exact h ((hS B hB).supp i j (by simpa using hh))
      rw [h1, h2]

omit [Fintype M] [Fintype N] in
lemma cells_powerset (A : M → N → Bool) (S : Finset M) (T : Finset N) : cells A S T ∈ (S ×ˢ T).powerset :=
  mem_powerset.2 (filter_subset _ _)

/-- One step of the count. -/
theorem step_bound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η) {L : ℝ} (L0 : 0 ≤ L)
    (HL : ∀ V : Matrix (Fin R') (Fin R') (ZMod ℓ), IsUnit V →
      (#{L : (Fin u → Fin b → Fin R' → Bool) × (Fin v → Fin R' → Fin b → Bool) |
          (∀ i, Balanced p ζ n (L.1 i)) ∧ (∀ j, Balanced p ζ n fun i k => L.2 j k i) ∧
            ∀ i j, Compatible V (L.2 j) (L.1 i)} : ℝ) ≤ L)
    (hX : X ⊆ X') (hY : Y ⊆ Y')
    (hgr : ∀ g k, gr g k ∈ X') (hgc : ∀ g k, gc g k ∈ Y')
    {badr : Finset M} {badc : Finset N} (covr : ∀ i ∈ X' \ X, i ∈ badr ∨ ∃ g k, gr g k = i)
    (covc : ∀ i ∈ Y' \ Y, i ∈ badc ∨ ∃ g k, gc g k = i)
    (𝒮 : Finset (M → N → Bool)) (hS : ∀ A ∈ 𝒮, Step ℓ b n p ζ δ X X' Y Y' R' Ra Rb gr gc A₀ A) :
    (#𝒮 : ℝ) ≤ 2 ^ (Fintype.card M + Fintype.card N) * (2 ^ (#(X' \ X) * #(Y' \ Y)) *
      Real.exp ((R' - Rb) * #Y * Real.binEntropy p + Real.log (1 / η) * δ) *
      Real.exp ((R' - Ra) * #X * Real.binEntropy p + Real.log (1 / η) * δ) *
      2 ^ (#badr * Fintype.card N) * 2 ^ (Fintype.card M * #badc) * L) := by
  set Q : ℝ := 2 ^ (#(X' \ X) * #(Y' \ Y)) *
      Real.exp ((R' - Rb) * #Y * Real.binEntropy p + Real.log (1 / η) * δ) *
      Real.exp ((R' - Ra) * #X * Real.binEntropy p + Real.log (1 / η) * δ) *
      2 ^ (#badr * Fintype.card N) * 2 ^ (Fintype.card M * #badc) * L with hQ
  have Q0 : 0 ≤ Q := by positivity
  -- pivots
  have ex : ∀ A : M → N → Bool, ∃ IJ : Finset M × Finset N, A ∈ 𝒮 →
      (IJ.1 ⊆ X' ∧ IJ.2 ⊆ Y' ∧ #IJ.1 = R' ∧ #IJ.2 = R' ∧ #(IJ.1 \ X) + Rb = R' ∧ #(IJ.2 \ Y) + Ra = R' ∧
        (∀ i, toMat ℓ A i ∈ Submodule.span (ZMod ℓ) (toMat ℓ A '' IJ.1)) ∧
        ∀ j, (toMat ℓ A)ᵀ j ∈ Submodule.span (ZMod ℓ) ((toMat ℓ A)ᵀ '' IJ.2)) := by
    intro A
    by_cases hA : A ∈ 𝒮
    · have st := hS A hA
      obtain ⟨I, i1, i2, i3, i4⟩ := extend_rows (toMat ℓ A) hX (fun i hi => by
        funext j; simp only [toMat, of_apply]; rw [ite_eq_right]; rfl
        intro h; exact hi (st.supp i j h).1)
      obtain ⟨J, j1, j2, j3, j4⟩ := extend_rows (toMat ℓ A)ᵀ hY (fun j hj => by
        funext i; simp only [toMat, transpose_apply, of_apply]; rw [ite_eq_right]; rfl
        intro h; exact hj (st.supp i j h).2)
      rw [rank_transpose] at j2 j3
      rw [st.rank] at i2 i3 j2 j3
      rw [st.rankb] at i3
      rw [st.ranka] at j3
      exact ⟨(I, J), fun _ => ⟨i1, j1, i2, j2, i3, j3, i4, j4⟩⟩
    · exact ⟨(∅, ∅), fun h => absurd h hA⟩
  choose piv hpiv using ex
  have stage : ∀ IJ : Finset M × Finset N, (#{A ∈ 𝒮 | piv A = IJ} : ℝ) ≤ Q := by
    rintro ⟨I, J⟩
    rcases ({A ∈ 𝒮 | piv A = (I, J)} : Finset _).eq_empty_or_nonempty with h0 | ⟨A₁, hA₁⟩
    · rw [h0]; simpa using Q0
    obtain ⟨a1, a2⟩ := mem_filter.1 hA₁
    have P := hpiv A₁ a1
    rw [a2] at P
    obtain ⟨i1, j1, i2, j2, i3, j3, -, -⟩ := P
    let e : Fin R' ≃ I := (I.equivFinOfCardEq i2).symm
    let f : Fin R' ≃ J := (J.equivFinOfCardEq j2).symm
    set 𝒯 := ({A ∈ 𝒮 | piv A = (I, J)} : Finset _) with h𝒯
    let dev := fun E : Finset (M × N) => ({S ∈ E.powerset | |(#S : ℝ) - p * #E| ≤ δ} : Finset (Finset (M × N)))
    let G := fun A : M → N → Bool => (cells A (X' \ X) (Y' \ Y), cells A (I \ X) Y, cells A X (J \ Y),
      cells A badr univ, cells A univ badc)
    set tgt := ((X' \ X) ×ˢ (Y' \ Y)).powerset ×ˢ dev ((I \ X) ×ˢ Y) ×ˢ dev (X ×ˢ (J \ Y)) ×ˢ
      (badr ×ˢ (univ : Finset N)).powerset ×ˢ ((univ : Finset M) ×ˢ badc).powerset with htgt
    have maps : ∀ A ∈ 𝒯, G A ∈ tgt := by
      intro A hA
      have st := hS A (mem_filter.1 hA).1
      simp only [htgt, mem_product, G]
      exact ⟨cells_powerset _ _ _, mem_filter.2 ⟨cells_powerset _ _ _, st.devr _ (sdiff_subset_sdiff i1 le_rfl)⟩,
        mem_filter.2 ⟨cells_powerset _ _ _, st.devc _ (sdiff_subset_sdiff j1 le_rfl)⟩,
        cells_powerset _ _ _, cells_powerset _ _ _⟩
    have fib : ∀ D ∈ tgt, (#{A ∈ 𝒯 | G A = D} : ℝ) ≤ L := by
      intro D _
      have eqs : ∀ A ∈ ({A ∈ 𝒯 | G A = D} : Finset _), ∀ B ∈ ({A ∈ 𝒯 | G A = D} : Finset _), G A = G B :=
        fun A hA B hB => (mem_filter.1 hA).2.trans (mem_filter.1 hB).2.symm
      have inS : ∀ A ∈ ({A ∈ 𝒯 | G A = D} : Finset _), A ∈ 𝒮 ∧ piv A = (I, J) := fun A hA =>
        mem_filter.1 (mem_filter.1 hA).1
      refine lists_bound L0 HL hgr hgc covr covc i1 j1 e f _ (fun A hA => hS A (inS A hA).1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro A hA
        have := (hpiv A (inS A hA).1).2.2.2.2.2.2.1
        rwa [(inS A hA).2] at this
      · intro A hA
        have := (hpiv A (inS A hA).1).2.2.2.2.2.2.2
        rwa [(inS A hA).2] at this
      · exact fun A hA B hB => congrArg (fun z => z.1) (eqs A hA B hB)
      · exact fun A hA B hB => congrArg (fun z => z.2.1) (eqs A hA B hB)
      · exact fun A hA B hB => congrArg (fun z => z.2.2.1) (eqs A hA B hB)
      · exact fun A hA B hB => congrArg (fun z => z.2.2.2.1) (eqs A hA B hB)
      · exact fun A hA B hB => congrArg (fun z => z.2.2.2.2) (eqs A hA B hB)
    have cnt : (#𝒯 : ℝ) ≤ #tgt * L := by
      rw [card_eq_sum_card_fiberwise maps]
      push_cast
      calc _ ≤ ∑ _ ∈ tgt, L := sum_le_sum fib
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    refine cnt.trans ?_
    rw [hQ]
    refine mul_le_mul_of_nonneg_right ?_ L0
    have s1 : (#(dev ((I \ X) ×ˢ Y)) : ℝ) ≤ Real.exp ((R' - Rb) * #Y * Real.binEntropy p + Real.log (1 / η) * δ) := by
      refine (string_count hη hη1 h1 h2 _).trans (le_of_eq ?_)
      have : (#(I \ X) : ℝ) = R' - Rb := by rw [← i3]; push_cast; ring
      rw [card_product]; push_cast; rw [this]
    have s2 : (#(dev (X ×ˢ (J \ Y))) : ℝ) ≤ Real.exp ((R' - Ra) * #X * Real.binEntropy p + Real.log (1 / η) * δ) := by
      refine (string_count hη hη1 h1 h2 _).trans (le_of_eq ?_)
      have : (#(J \ Y) : ℝ) = R' - Ra := by rw [← j3]; push_cast; ring
      rw [card_product]; push_cast; rw [this]; ring_nf
    rw [htgt]
    simp only [card_product, card_powerset, card_univ]
    push_cast
    calc _ = 2 ^ (#(X' \ X) * #(Y' \ Y)) * (#(dev ((I \ X) ×ˢ Y)) : ℝ) * #(dev (X ×ˢ (J \ Y))) *
          2 ^ (#badr * Fintype.card N) * 2 ^ (Fintype.card M * #badc) := by ring
      _ ≤ _ := by gcongr
  rw [card_eq_sum_card_fiberwise (f := piv) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  calc _ ≤ ∑ _ : Finset M × Finset N, Q := sum_le_sum fun IJ _ => stage IJ
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, ← pow_add]
      push_cast; rfl

end
end MarginEntropy
