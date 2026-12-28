module

public import Review.BlocksErrorProof.Gap
public import Review.BlocksRandomProof.Main
public import FiniteMath.ChangingBlocks.Bound
public import FiniteMath.ChangingBlocks.Pairs
public import FiniteMath.ChangingBlocks.Paired
public import FiniteMath.ChangingBlocks.Thresholds

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Lost labels: fewer blocks that suffice

The lemmas on renamings repeat those of BlocksRemarksProof/Star, which cannot be imported together
with the counting argument for exact reports. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks
namespace Through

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

theorem count_perm (σ : Equiv.Perm ι) (x : Fin n → ι) (i : ι) :
    count (fun t => σ (x t)) (σ i) = count x i := by
  unfold count
  congr 1
  exact filter_congr fun t _ => σ.injective.eq_iff

variable {μ ν : Measure (ι → ℝ)}

/-- Difference of the probabilities of a result. -/
def dv (μ ν : Measure (ι → ℝ)) (x : Fin n → ι) : ℝ := moment μ ν (count x)

theorem lost_equiv (B : Finset ι) : Equivalence (lost B n) :=
  ⟨fun x => ⟨1, fun _ _ => rfl, fun _ => rfl⟩, fun {x y} ⟨σ, a, c⟩ =>
    ⟨σ⁻¹, fun i hi => by rw [Equiv.Perm.inv_eq_iff_eq]; exact (a i hi).symm,
      fun i => by rw [← c]; simp⟩,
    fun {x y z} ⟨σ, a, c⟩ ⟨τ, a', c'⟩ => ⟨σ * τ, fun i hi => by
      rw [Equiv.Perm.mul_apply, a' i hi, a i hi], fun i => by
      rw [Equiv.Perm.mul_apply, c, c']⟩⟩

/-- For a block B all reports agree exactly when the sums over the renamings of B vanish. -/
theorem spread_zero (hμ : isLaw μ) (hν : isLaw ν) (B : Finset ι) :
    (∀ x : Fin n → ι, ∫ p, chance lost B x p ∂μ = ∫ p, chance lost B x p ∂ν) ↔
      ∀ x : Fin n → ι, spread B (dv μ ν) x = 0 := by
  have same {x y : Fin n → ι} (h : lost B n x y) : spread B (dv μ ν) x = spread B (dv μ ν) y := by
    obtain ⟨ρ, a, c⟩ := h
    have hρ : ρ ∈ inside B := mem_inside.mpr a
    refine sum_nbij' (fun σ => σ * ρ) (fun σ => σ * ρ⁻¹) (fun σ hσ => inside_mul hσ hρ)
      (fun σ hσ => inside_mul hσ (inside_inv hρ)) (fun σ _ => by simp [mul_assoc])
      (fun σ _ => by simp [mul_assoc]) fun σ _ => ?_
    refine congrArg (moment μ ν) (funext fun i => ?_)
    obtain ⟨j, rfl⟩ := (σ * ρ).surjective i
    rw [count_perm (σ * ρ) y j, Equiv.Perm.mul_apply, count_perm σ x, c]
  have look {σ : Equiv.Perm ι} (hσ : σ ∈ inside B) (x : Fin n → ι) : lost B n (fun t => σ (x t)) x :=
    ⟨σ, mem_inside.mp hσ, count_perm σ x⟩
  have q0 : (0:ℝ) < B.card.factorial := by exact_mod_cast B.card.factorial_pos
  have key (x : Fin n → ι) : ((univ.filter fun y => lost B n x y).card : ℝ) * spread B (dv μ ν) x =
      B.card.factorial * (∫ p, chance lost B x p ∂μ - ∫ p, chance lost B x p ∂ν) := by
    have h : ∫ p, chance lost B x p ∂μ - ∫ p, chance lost B x p ∂ν =
        ∑ y ∈ univ.filter fun y => lost B n x y, dv μ ν y :=
      eventChance_sub hμ hν (univ.filter fun y => lost B n x y)
    rw [h, ← nsmul_eq_mul, ← sum_const,
      sum_congr rfl fun y hy => same (Finset.mem_filter.mp hy).2]
    unfold spread
    rw [sum_comm, ← inside_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun σ hσ => ?_
    have eq := lost_equiv (n := n) B
    refine sum_nbij' (fun x t => σ (x t)) (fun x t => σ⁻¹ (x t)) (fun y hy => ?_) (fun y hy => ?_)
      (fun x _ => by simp) (fun x _ => by simp) fun x _ => rfl
    · exact Finset.mem_filter.mpr ⟨mem_univ _, eq.trans (Finset.mem_filter.mp hy).2 (eq.symm (look hσ y))⟩
    · exact Finset.mem_filter.mpr ⟨mem_univ _, eq.trans (Finset.mem_filter.mp hy).2
        (eq.symm (look (inside_inv hσ) y))⟩
  constructor
  · intro h x
    have k := key x
    rw [h x, sub_self, mul_zero] at k
    refine (mul_eq_zero.mp k).resolve_left ?_
    have : 0 < (univ.filter fun y => lost B n x y).card :=
      card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨mem_univ _, (lost_equiv B).refl x⟩⟩
    exact_mod_cast this.ne'
  · intro h x
    have k := key x
    rw [h x, mul_zero] at k
    exact sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left q0.ne')

theorem same_iff (hμ : isLaw μ) (hν : isLaw ν) {O : Set (Finset ι)} {w : Finset ι → ℝ}
    (hw : isDraw O w) : sameReports lost w n μ ν ↔
      ∀ B ∈ O, ∀ x : Fin n → ι, spread B (dv μ ν) x = 0 := by
  constructor
  · intro same B hB
    exact (spread_zero hμ hν B).mp (same.chances hw hB)
  · intro h B x
    unfold report
    by_cases hB : B ∈ O
    · rw [(spread_zero hμ hν B).mpr (h B hB) x]
    · have : w B = 0 := le_antisymm (not_lt.mp fun k => hB ((hw.2.2 B).mp k)) (hw.1 B)
      rw [this, zero_mul, zero_mul]

/-- Some draw uses all blocks. -/
theorem exists_draw {b : ℕ} (hm : b ≤ Fintype.card ι) : ∃ w, isDraw (allBlocks ι b) w := by
  have c : 0 < (univ.filter fun B : Finset ι => B.card = b).card := by
    obtain ⟨B, _, hB⟩ := exists_subset_card_eq (show b ≤ (univ : Finset ι).card by rwa [card_univ])
    exact card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨mem_univ _, hB⟩⟩
  have c0 : (0:ℝ) < (univ.filter fun B : Finset ι => B.card = b).card := by exact_mod_cast c
  refine ⟨fun B => if B.card = b then ((univ.filter fun B : Finset ι => B.card = b).card : ℝ)⁻¹ else 0,
    fun B => ?_, ?_, fun B => ?_⟩
  · dsimp only; split_ifs <;> positivity
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ c0.ne']
  · change _ ↔ B.card = b
    dsimp only
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by positivity⟩
    · exact ⟨fun k => absurd k (lt_irrefl _), fun k => absurd k h⟩

theorem star_all {s : ι} {b : ℕ} (hb : 1 ≤ b) (f : (Fin n → ι) → ℝ)
    (z : ∀ B ∈ blocksThrough s b, ∀ x, spread B f x = 0) :
    ∀ B ∈ allBlocks ι b, ∀ x, spread B f x = 0 := by
  intro B hB x
  have hB : B.card = b := hB
  by_cases hs : s ∈ B
  · exact z B ⟨hB, hs⟩ x
  · have sC : s ∈ insert s B := mem_insert_self _ _
    have cC : (insert s B).card = b+1 := by rw [card_insert_of_notMem hs, hB]
    have bd (i : ι) (hi : i ∈ B) (y) : spread ((insert s B).erase i) f y = 0 :=
      z _ ⟨by rw [card_erase_of_mem (mem_insert_of_mem hi), cC]; rfl,
        mem_erase.mpr ⟨fun e => hs (by rw [e]; exact hi), sC⟩⟩ y
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < B.card by omega)
    have w : spread (insert s B) f x = 0 := by
      have := split_source (mem_insert_of_mem hj : j ∈ insert s B) fun σ => f fun t => σ (x t)
      refine Eq.trans this (sum_eq_zero fun i _ => ?_)
      exact bd j hj fun t => Equiv.swap j i (x t)
    have k := split_image sC fun σ => f fun t => σ (x t)
    rw [← add_sum_erase _ _ sC, erase_insert hs] at k
    have r : ∑ i ∈ B, ∑ ρ ∈ inside ((insert s B).erase i),
        (fun σ : Equiv.Perm ι => f fun t => σ (x t)) (ρ * Equiv.swap s i) = 0 :=
      sum_eq_zero fun i hi => bd i hi fun t => Equiv.swap s i (x t)
    rw [r, add_zero] at k
    have h : spread (insert s B) f x = _ := k
    rw [w] at h
    simp only [Equiv.swap_self] at h
    exact h.symm

theorem random_through (s : ι) (b h : ℕ) (hb : 2 ≤ b) (hm : b < Fintype.card ι) (w : Finset ι → ℝ)
    (hw : isDraw (blocksThrough s b) w) (ρ : Fin h → Measure (ι → ℝ)) (hρ : ∀ j, isLaw (ρ j))
    (dens : ∀ j, hasDensity (ρ j)) :
    ∀ᵐ p ∂Measure.pi ρ, ∀ μ ν : Measure (ι → ℝ), isLaw μ → isLaw ν → (∀ᵐ q ∂μ, ∃ j, q = p j) →
      sameReports lost w (2*h) μ ν → μ = ν := by
  obtain ⟨w', hw'⟩ := exists_draw (ι := ι) hm.le
  filter_upwards [random_types b h hb hm w' hw' ρ hρ dens] with p hp μ ν hμ hν c same
  exact hp lost (.inl rfl) μ ν hμ hν c ((same_iff hμ hν hw').mpr
    (star_all (by omega) _ ((same_iff hμ hν hw).mp same)))

theorem spread_pair {a c : ι} (ac : a ≠ c) (f : (Fin n → ι) → ℝ) (x : Fin n → ι) :
    spread {a, c} f x = f x + f fun t => Equiv.swap a c (x t) := by
  have e : inside ({a, c} : Finset ι) = {1, Equiv.swap a c} := by
    ext σ
    rw [mem_inside, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hσ : σ ∈ inside ({a, c} : Finset ι) := mem_inside.mpr h
      have ha : σ a = a ∨ σ a = c := by simpa using inside_maps hσ (show a ∈ ({a, c} : Finset ι) by simp)
      have hc : σ c = a ∨ σ c = c := by simpa using inside_maps hσ (show c ∈ ({a, c} : Finset ι) by simp)
      rcases ha with ha | ha
      · left
        have hc : σ c = c := hc.resolve_left fun k => ac (σ.injective (ha.trans k.symm))
        ext i
        by_cases i1 : i = a
        · rw [i1, ha]; rfl
        by_cases i2 : i = c
        · rw [i2, hc]; rfl
        exact h i (by simp [i1, i2])
      · right
        have hc : σ c = a := hc.resolve_right fun k => ac (σ.injective (ha.trans k.symm))
        ext i
        by_cases i1 : i = a
        · rw [i1, ha, Equiv.swap_apply_left]
        by_cases i2 : i = c
        · rw [i2, hc, Equiv.swap_apply_right]
        rw [h i (by simp [i1, i2]), Equiv.swap_apply_of_ne_of_ne i1 i2]
    · rintro (rfl | rfl) i hi
      · rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
  have ne : (1 : Equiv.Perm ι) ≠ Equiv.swap a c := fun k => ac (by
    have := congrArg (fun σ : Equiv.Perm ι => σ a) k
    simpa using this)
  rw [spread, e, sum_pair ne]
  rfl

/-- Pairs along a path. -/
theorem pair_step (f : (Fin n → ι) → ℝ) {a c d : ι} (ac : a ≠ c) (cd : c ≠ d) (ad : a ≠ d)
    (h1 : ∀ x, spread {a, c} f x = 0) (h2 : ∀ x, spread {c, d} f x = 0) :
    ∀ x, spread {a, d} f x = 0 := by
  intro x
  have k1 := h2 x
  have k2 := h1 fun t => Equiv.swap c d (x t)
  have k3 := h2 fun t => Equiv.swap a c (Equiv.swap c d (x t))
  rw [spread_pair cd] at k1 k3
  rw [spread_pair ac] at k2
  rw [spread_pair ad]
  have e : (fun t => Equiv.swap c d (Equiv.swap a c (Equiv.swap c d (x t)))) = fun t => Equiv.swap a d (x t) := by
    funext t
    have := Equiv.swap_mul_swap_mul_swap (x := a) (y := c) (z := d) ac ad
    rw [Equiv.swap_comm d a] at this
    exact congrArg (fun σ : Equiv.Perm ι => σ (x t)) this
  rw [e] at k3
  linarith

theorem pairs_all (f : (Fin n → ι) → ℝ) {O : Set (Finset ι)} (two : ∀ B ∈ O, B.card = 2)
    (conn : ∀ i j, Relation.ReflTransGen (fun a c => ({a, c} : Finset ι) ∈ O) i j)
    (z : ∀ B ∈ O, ∀ x, spread B f x = 0) : ∀ B ∈ allBlocks ι 2, ∀ x, spread B f x = 0 := by
  intro B hB
  obtain ⟨i, j, ij, rfl⟩ := card_eq_two.mp hB
  have key : ∀ j, Relation.ReflTransGen (fun a c => ({a, c} : Finset ι) ∈ O) i j → i ≠ j →
      ∀ x, spread ({i, j} : Finset ι) f x = 0 := by
    intro j r
    induction r with
    | refl => exact fun h => absurd rfl h
    | @tail c d _ hd ih =>
      intro ne
      by_cases k : i = c
      · subst k; exact z _ hd
      · have cd : c ≠ d := fun e => by
          have := two _ hd
          rw [e] at this
          simp at this
        exact pair_step f k cd ne (ih k) (z _ hd)
  exact key j (conn i j) ij

theorem pairs_threshold (hm : 2 < Fintype.card ι) (O : Set (Finset ι)) (two : ∀ B ∈ O, B.card = 2)
    (conn : ∀ i j, Relation.ReflTransGen (fun a c => ({a, c} : Finset ι) ∈ O) i j)
    (w : Finset ι → ℝ) (hw : isDraw O w) (n h : ℕ) (hh : 0 < h) :
    (tellMixtures lost w n h ↔ 2*h < (Fintype.card ι).factorial ∧ 2*h-1 ≤ n) ∧
    (tellLaws lost w n h ↔ 2*h < (Fintype.card ι).factorial ∧ 2*h ≤ n) := by
  obtain ⟨w', hw'⟩ := exists_draw (ι := ι) hm.le
  have t := lost_threshold_of 2 le_rfl hm w' hw' n h hh (paired_card 2 le_rfl hm.le)
    (invisible_pair 2 le_rfl hm.le)
  rw [show bound (Fintype.card ι) 2 = (Fintype.card ι).factorial by simp [bound]] at t
  have go {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν) :
      sameReports lost w n μ ν ↔ sameReports lost w' n μ ν :=
    ⟨fun s => (same_iff hμ hν hw').mpr (pairs_all _ two conn ((same_iff hμ hν hw).mp s)),
      fun s => (same_iff hμ hν hw).mpr fun B hB => (same_iff hμ hν hw').mp s B (two B hB)⟩
  refine ⟨Iff.trans ?_ t.1, Iff.trans ?_ t.2⟩
  · exact ⟨fun H μ ν a c d e s => H μ ν a c d e ((go a c).mpr s), fun H μ ν a c d e s => H μ ν a c d e ((go a c).mp s)⟩
  · exact ⟨fun H μ ν a c d s => H μ ν a c d ((go a c).mpr s), fun H μ ν a c d s => H μ ν a c d ((go a c).mp s)⟩

end Through
end ChangingBlocks
