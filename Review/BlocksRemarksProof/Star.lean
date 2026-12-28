module

public import Review.BlocksThreeProof.Codes

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Lost labels: the blocks through one slot see as much as all blocks -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks
namespace Star

variable {ι : Type*} [Fintype ι]

/-- The renamings of the slots of B. -/
def inside (B : Finset ι) : Finset (Equiv.Perm ι) := univ.filter fun σ => ∀ i ∉ B, σ i = i

theorem mem_inside {B : Finset ι} {σ : Equiv.Perm ι} : σ ∈ inside B ↔ ∀ i ∉ B, σ i = i := by
  simp [inside]

theorem inside_card (B : Finset ι) : (inside B).card = B.card.factorial := by
  have e := Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm fun i => i ∈ B)
  rw [Fintype.card_perm, Fintype.card_coe] at e
  rw [e, Fintype.card_subtype]
  rfl

theorem inside_maps {B : Finset ι} {σ : Equiv.Perm ι} (h : σ ∈ inside B) {i : ι} (hi : i ∈ B) : σ i ∈ B := by
  by_contra no
  have := mem_inside.mp h _ no
  exact no (by rw [σ.injective this]; exact hi)

theorem inside_mul {B : Finset ι} {σ τ : Equiv.Perm ι} (h : σ ∈ inside B) (k : τ ∈ inside B) :
    σ * τ ∈ inside B := mem_inside.mpr fun i hi => by
  rw [Equiv.Perm.mul_apply, mem_inside.mp k i hi, mem_inside.mp h i hi]

theorem inside_inv {B : Finset ι} {σ : Equiv.Perm ι} (h : σ ∈ inside B) : σ⁻¹ ∈ inside B :=
  mem_inside.mpr fun i hi => by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (mem_inside.mp h i hi).symm

theorem swap_inside {C : Finset ι} {s i : ι} (hs : s ∈ C) (hi : i ∈ C) : Equiv.swap s i ∈ inside C :=
  mem_inside.mpr fun j hj => Equiv.swap_apply_of_ne_of_ne (fun e => hj (e ▸ hs)) fun e => hj (e ▸ hi)

theorem inside_erase {C : Finset ι} {i : ι} {σ : Equiv.Perm ι} :
    σ ∈ inside (C.erase i) ↔ σ ∈ inside C ∧ σ i = i := by
  simp only [mem_inside, mem_erase, not_and]
  constructor
  · intro h
    exact ⟨fun j hj => h j fun _ => hj, h i fun k => absurd rfl k⟩
  · rintro ⟨h, k⟩ j hj
    by_cases e : j = i
    · rw [e, k]
    · exact h j (hj e)

/-- Cosets sorted by the image of s. -/
theorem split_image {C : Finset ι} {s : ι} (hs : s ∈ C) (f : Equiv.Perm ι → ℝ) :
    ∑ σ ∈ inside C, f σ = ∑ i ∈ C, ∑ ρ ∈ inside (C.erase i), f (ρ * Equiv.swap s i) := by
  rw [← sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm ι => σ s) (t := C)
    fun σ hσ => inside_maps hσ hs]
  refine sum_congr rfl fun i hi => ?_
  refine sum_nbij' (fun σ => σ * Equiv.swap s i) (fun ρ => ρ * Equiv.swap s i) (fun σ hσ => ?_)
    (fun ρ hρ => ?_) (fun σ _ => by simp [mul_assoc]) (fun ρ _ => by simp [mul_assoc])
    fun σ _ => by simp [mul_assoc]
  · obtain ⟨h, k⟩ := mem_filter.mp hσ
    exact inside_erase.mpr ⟨inside_mul h (swap_inside hs hi), by simpa using k⟩
  · obtain ⟨h, k⟩ := inside_erase.mp hρ
    exact mem_filter.mpr ⟨inside_mul h (swap_inside hs hi), by simpa using k⟩

/-- Cosets sorted by the slot sent to j. -/
theorem split_source {C : Finset ι} {j : ι} (hj : j ∈ C) (f : Equiv.Perm ι → ℝ) :
    ∑ σ ∈ inside C, f σ = ∑ i ∈ C, ∑ ρ ∈ inside (C.erase j), f (ρ * Equiv.swap j i) := by
  rw [← sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm ι => σ⁻¹ j) (t := C)
    fun σ hσ => inside_maps (inside_inv hσ) hj]
  refine sum_congr rfl fun i hi => ?_
  refine sum_nbij' (fun σ => σ * Equiv.swap j i) (fun ρ => ρ * Equiv.swap j i) (fun σ hσ => ?_)
    (fun ρ hρ => ?_) (fun σ _ => by simp [mul_assoc]) (fun ρ _ => by simp [mul_assoc])
    fun σ _ => by simp [mul_assoc]
  · obtain ⟨h, k⟩ := mem_filter.mp hσ
    refine inside_erase.mpr ⟨inside_mul h (swap_inside hj hi), ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq] at k
    simpa using k.symm
  · obtain ⟨h, k⟩ := inside_erase.mp hρ
    refine mem_filter.mpr ⟨inside_mul h (swap_inside hj hi), ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq]
    simpa using k.symm

variable {n : ℕ}

/-- The sum of a function of the results over the renamings of B. -/
def spread (B : Finset ι) (f : (Fin n → ι) → ℝ) (x : Fin n → ι) : ℝ :=
  ∑ σ ∈ inside B, f fun t => σ (x t)

def size (B : Finset ι) (f : (Fin n → ι) → ℝ) : ℝ := ∑ x, |spread B f x|

theorem size_shift (B : Finset ι) (f : (Fin n → ι) → ℝ) (τ : Equiv.Perm ι) :
    ∑ x : Fin n → ι, |spread B f fun t => τ (x t)| = size B f :=
  Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) τ) fun x => |spread B f x|

theorem size_whole {C : Finset ι} {j : ι} (hj : j ∈ C) (f : (Fin n → ι) → ℝ) :
    size C f ≤ C.card * size (C.erase j) f := by
  have e (x : Fin n → ι) : spread C f x =
      ∑ i ∈ C, spread (C.erase j) f fun t => Equiv.swap j i (x t) :=
    split_source hj fun σ => f fun t => σ (x t)
  calc size C f ≤ ∑ x : Fin n → ι, ∑ i ∈ C, |spread (C.erase j) f fun t => Equiv.swap j i (x t)| :=
        sum_le_sum fun x _ => by rw [e]; exact abs_sum_le_sum_abs _ _
    _ = _ := by
        rw [sum_comm, sum_congr rfl fun i _ => size_shift _ f _, sum_const, nsmul_eq_mul]

theorem size_block {C : Finset ι} {s : ι} (hs : s ∈ C) (f : (Fin n → ι) → ℝ) :
    size (C.erase s) f ≤ size C f + ∑ i ∈ C.erase s, size (C.erase i) f := by
  have e (x : Fin n → ι) : spread (C.erase s) f x = spread C f x -
      ∑ i ∈ C.erase s, spread (C.erase i) f fun t => Equiv.swap s i (x t) := by
    have := split_image hs fun σ => f fun t => σ (x t)
    rw [← add_sum_erase C _ hs] at this
    have h : spread C f x = _ := this
    rw [h]
    simp only [Equiv.swap_self]
    exact (add_sub_cancel_right _ _).symm
  calc size (C.erase s) f ≤ ∑ x : Fin n → ι, (|spread C f x| +
        ∑ i ∈ C.erase s, |spread (C.erase i) f fun t => Equiv.swap s i (x t)|) :=
        sum_le_sum fun x _ => by
          rw [e]
          refine (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ = _ := by
        rw [sum_add_distrib, sum_comm, sum_congr rfl fun i _ => size_shift _ f _]; rfl

theorem count_perm (σ : Equiv.Perm ι) (x : Fin n → ι) (i : ι) :
    count (fun t => σ (x t)) (σ i) = count x i := by
  unfold count
  congr 1
  exact filter_congr fun t _ => σ.injective.eq_iff

variable {μ ν : Measure (ι → ℝ)}

/-- The report distance for lost labels as a sum over all results. -/
theorem distance_size (hμ : isLaw μ) (hν : isLaw ν) (B : Finset ι) :
    size (n := n) B (fun x => moment μ ν (count x)) = B.card.factorial * (2 * distance lost B n μ ν) := by
  let S : Setoid (Fin n → ι) :=
    { r := lost B n
      iseqv := ⟨fun x => ⟨1, fun _ _ => rfl, fun _ => rfl⟩, fun {x y} ⟨σ, a, c⟩ =>
        ⟨σ⁻¹, fun i hi => by rw [Equiv.Perm.inv_eq_iff_eq]; exact (a i hi).symm,
          fun i => by rw [← c]; simp⟩,
        fun {x y z} ⟨σ, a, c⟩ ⟨τ, a', c'⟩ => ⟨σ * τ, fun i hi => by
          rw [Equiv.Perm.mul_apply, a' i hi, a i hi], fun i => by
          rw [Equiv.Perm.mul_apply, c, c']⟩⟩ }
  set M : (Fin n → ι) → ℝ := fun x => moment μ ν (count x) with hM
  rw [distance_code hμ hν (fun x => Quotient.mk S x) fun x y => (Quotient.eq (r := S)).symm, mul_sum]
  have look {σ : Equiv.Perm ι} (hσ : σ ∈ inside B) (x : Fin n → ι) :
      Quotient.mk S (fun t => σ (x t)) = Quotient.mk S x :=
    Quotient.sound ⟨σ, mem_inside.mp hσ, count_perm σ x⟩
  have same {x y : Fin n → ι} (h : lost B n x y) : spread B M x = spread B M y := by
    obtain ⟨ρ, a, c⟩ := h
    have hρ : ρ ∈ inside B := mem_inside.mpr a
    refine sum_nbij' (fun σ => σ * ρ) (fun σ => σ * ρ⁻¹) (fun σ hσ => inside_mul hσ hρ)
      (fun σ hσ => inside_mul hσ (inside_inv hρ)) (fun σ _ => by simp [mul_assoc])
      (fun σ _ => by simp [mul_assoc]) fun σ _ => ?_
    refine congrArg (moment μ ν) (funext fun i => ?_)
    obtain ⟨j, rfl⟩ := (σ * ρ).surjective i
    rw [count_perm (σ * ρ) y j, Equiv.Perm.mul_apply, count_perm σ x, c]
  rw [size, ← sum_fiberwise (s := univ) (g := fun x => Quotient.mk S x)]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨z, rfl⟩ := Quotient.exists_rep k
  have cst : ∀ x ∈ univ.filter (fun x => Quotient.mk S x = Quotient.mk S z), spread B M x = spread B M z :=
    fun x hx => same (Quotient.exact (mem_filter.mp hx).2)
  have e1 : ∑ x with Quotient.mk S x = Quotient.mk S z, |spread B M x| =
      |∑ x with Quotient.mk S x = Quotient.mk S z, spread B M x| := by
    rw [sum_congr rfl fun x hx => by rw [cst x hx], sum_congr rfl cst, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, abs_mul, Nat.abs_cast]
  have e2 : ∑ x with Quotient.mk S x = Quotient.mk S z, spread B M x =
      B.card.factorial * ∑ x with Quotient.mk S x = Quotient.mk S z, M x := by
    unfold spread
    rw [sum_comm, ← inside_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun σ hσ => ?_
    refine sum_nbij' (fun x t => σ (x t)) (fun x t => σ⁻¹ (x t)) (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => by simp) (fun x _ => by simp) fun x _ => rfl
    · exact mem_filter.mpr ⟨mem_univ _, (look hσ x).trans (mem_filter.mp hx).2⟩
    · exact mem_filter.mpr ⟨mem_univ _, (look (inside_inv hσ) x).trans (mem_filter.mp hx).2⟩
  rw [e1, e2, abs_mul, Nat.abs_cast]
  exact congrArg (fun t => (B.card.factorial : ℝ) * |t|) (sum_congr (by ext; simp) fun _ _ => rfl)

/-- The largest distance over the blocks of b slots that contain the slot s. -/
def worstThrough (R : Kind ι) (s : ι) (b n : ℕ) (μ ν : Measure (ι → ℝ)) : ℝ :=
  ⨆ B : {B : Finset ι // B.card = b ∧ s ∈ B}, distance R B.1 n μ ν

theorem le_through (R : Kind ι) {s : ι} {b : ℕ} {B : Finset ι} (hB : B.card = b) (hs : s ∈ B) (n : ℕ) :
    distance R B n μ ν ≤ worstThrough R s b n μ ν :=
  le_ciSup (f := fun B : {B : Finset ι // B.card = b ∧ s ∈ B} => distance R B.1 n μ ν)
    (Set.finite_range _).bddAbove ⟨B, hB, hs⟩

theorem through (hμ : isLaw μ) (hν : isLaw ν) (s : ι) {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    worst lost b n μ ν ≤ (2*b+1) * worstThrough lost s b n μ ν := by
  have p0 : 0 ≤ worstThrough lost s b n μ ν := Real.iSup_nonneg fun B => distance_nonneg _ _ _
  refine Real.iSup_le (fun ⟨B, hB⟩ => ?_) (by positivity)
  by_cases hs : s ∈ B
  · exact (le_through lost hB hs n).trans (le_mul_of_one_le_left p0 (by
      have : (0:ℝ) ≤ b := Nat.cast_nonneg b
      linarith))
  · set f : (Fin n → ι) → ℝ := fun x => moment μ ν (count x)
    set D := worstThrough lost s b n μ ν
    set C := insert s B with hC
    have sC : s ∈ C := mem_insert_self _ _
    have eB : C.erase s = B := erase_insert hs
    have cC : C.card = b+1 := by rw [hC, card_insert_of_notMem hs, hB]
    have q0 : (0:ℝ) < b.factorial := by exact_mod_cast b.factorial_pos
    have bd (i : ι) (hi : i ∈ B) : size (C.erase i) f ≤ b.factorial * (2*D) := by
      have cE : (C.erase i).card = b := by rw [card_erase_of_mem (mem_insert_of_mem hi), cC]; rfl
      rw [distance_size hμ hν, cE]
      have := le_through (μ := μ) (ν := ν) lost cE (mem_erase.mpr ⟨fun e => hs (by rw [e]; exact hi), sC⟩) n
      exact mul_le_mul_of_nonneg_left (by linarith) q0.le
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < B.card by omega)
    have w := size_whole (mem_insert_of_mem hj : j ∈ C) f
    have k := size_block sC f
    rw [eB] at k
    have sm : ∑ i ∈ B, size (C.erase i) f ≤ b * (b.factorial * (2*D)) := by
      refine (sum_le_sum bd).trans (le_of_eq ?_)
      rw [sum_const, hB, nsmul_eq_mul]
    have wj := mul_le_mul_of_nonneg_left (bd j hj) (Nat.cast_nonneg (α := ℝ) C.card)
    rw [distance_size hμ hν, hB] at k
    rw [cC] at w wj
    push_cast at w wj
    have tot : (b.factorial : ℝ) * (2 * distance lost B n μ ν) ≤ b.factorial * (2 * ((2*b+1) * D)) := by
      calc _ ≤ ((b:ℝ)+1) * (b.factorial * (2*D)) + b * (b.factorial * (2*D)) := by linarith
        _ = _ := by ring
    have := le_of_mul_le_mul_left tot q0
    linarith

/-- The comparison with all labels also holds with the blocks through one slot. -/
theorem comparison_through (s : ι) (b : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (h : ℕ) (h0 : 1 ≤ h)
    (hh : 2 * h < bound (Fintype.card ι) b) (n : ℕ) :
    ∃ C : ℝ,
      (2*h-1 ≤ n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ → atMost h ν →
        labelled n μ ν ≤ C * worstThrough lost s b n μ ν) ∧
      (2*h ≤ n → ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → atMost h μ →
        labelled n μ ν ≤ C * worstThrough lost s b n μ ν) := by
  obtain ⟨C, h1, h2⟩ := comparison (ι := ι) b hb hm h h0 hh n
  have go {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν)
      (k : labelled n μ ν ≤ C * worst lost b n μ ν) :
      labelled n μ ν ≤ |C| * (2*b+1) * worstThrough lost s b n μ ν := by
    refine k.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (worst_nonneg _ _ _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (through hμ hν s (by omega) n) (abs_nonneg C)
  exact ⟨|C| * (2*b+1), fun hn μ ν a c d e => go a c (h1 hn μ ν a c d e).1,
    fun hn μ ν a c d => go a c (h2 hn μ ν a c d).1⟩

end Star
end ChangingBlocks
