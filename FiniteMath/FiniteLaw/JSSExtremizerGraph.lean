module

public import FiniteMath.FiniteLaw.JSSExtremizerCopies
public import FiniteMath.FiniteLaw.JSSExtremizerMixed

@[expose] public section

/-!
# The dimension-independent extremizer gap for homogeneous pivot graphs

The proof separates zero forms, noncopy forms, and groups of copies from
the same free coordinate. Every numerical margin is chosen before either
finite coordinate type is introduced.
-/

noncomputable section
namespace JSS.Extremizer
open Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime]
variable {F P : Type} [Fintype F] [Fintype P]
variable [DecidableEq F] [DecidableEq P]

def graphMass (μ : ZMod q → ℝ)
    (L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q) : ℝ :=
  ∑ x : F → ZMod q, JSS.maskMass μ x * ∏ i, μ (L i x)

def IsZeroGraph (L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q) : Prop :=
  ∀ i, L i = 0

def IsBlockGraph (μ : ZMod q → ℝ)
    (L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q) : Prop :=
  ∃ s : F, ∀ i : P, ∃ a : (ZMod q)ˣ,
    Preserves μ (affine a 0) ∧ ∀ x, L i x = (a : ZMod q) * x s

omit [DecidableEq P] in
theorem graph_zero_mass (μ : ZMod q → ℝ) (hs : ∑ x, μ x = 1)
    (L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q) (hz : IsZeroGraph L) :
    graphMass μ L = μ 0 ^ Fintype.card P := by
  have he (x : F → ZMod q) (i : P) : L i x = 0 := by rw [hz i]; rfl
  unfold graphMass
  simp_rw [he]
  simp only [prod_const, card_univ]
  rw [← sum_mul, JSS.maskMass_sum hs, one_mul]

omit [DecidableEq P] in
theorem graph_block_mass (μ : ZMod q → ℝ) (hs : ∑ x, μ x = 1)
    (L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q) (hb : IsBlockGraph μ L) :
    graphMass μ L = collision μ (Fintype.card P) := by
  obtain ⟨s, h⟩ := hb
  have he (x : F → ZMod q) : (∏ i, μ (L i x)) = μ (x s) ^ Fintype.card P := by
    calc
      _ = ∏ _i : P, μ (x s) := by
        apply prod_congr rfl
        intro i _
        obtain ⟨a, hp, hi⟩ := h i
        rw [hi x]
        simpa only [affine_apply, add_zero] using hp (x s)
      _ = _ := by simp
  unfold graphMass
  simp_rw [he]
  rw [JSS.sparse_resample hs s (fun x => μ (x s) ^ Fintype.card P)]
  simp_rw [Function.update_self]
  rw [← sum_mul, JSS.maskMass_sum hs, one_mul]
  simp only [collision, pow_succ']

omit [DecidableEq P] in
theorem graph_mixed_mass (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q)
    (hr : 0 < Fintype.card {i : P // L i ≠ 0}) :
    graphMass μ L ≤ μ 0 ^ Fintype.card {i : P // L i = 0} *
      collision μ (Fintype.card {i : P // L i ≠ 0}) := by
  let Z := {i : P // L i = 0}
  let Q := {i : P // L i ≠ 0}
  have he (x : F → ZMod q) : (∏ i, μ (L i x)) =
      μ 0 ^ Fintype.card Z * ∏ i : Q, μ (L i x) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : P => L i = 0)
      (fun i => μ (L i x))]
    have hz (i : Z) : μ (L i x) = μ 0 := by rw [i.property]; rfl
    simp_rw [hz]
    simp only [prod_const, card_univ]
    rfl
  have hprod : (∑ x : F → ZMod q, JSS.maskMass μ x * ∏ i : Q, μ (L i x)) ≤
      collision μ (Fintype.card Q) := by
    apply JSS.sparse_product_full hr rfl (JSS.maskMass μ) (JSS.maskMass_nonneg hμ)
      (fun i : Q => fun x => μ (L i x)) (fun i x => hμ _)
    intro i
    exact nonzero_form_moment_le μ hμ hs (L i) i.property _
  unfold graphMass
  simp_rw [he, mul_left_comm (JSS.maskMass μ _) (μ 0 ^ Fintype.card Z)]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hprod (pow_nonneg (hμ 0) _)

omit [DecidableEq P] in
theorem graph_noncopy_gap (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1) {d : ℕ} (hd : 0 < d) (hc : Fintype.card P = d)
    (L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q)
    (hne : ∀ i, L i ≠ 0) (i : P) {η : ℝ}
    (hi : formMoment μ (L i) d ≤ collision μ d - η) :
    graphMass μ L ≤ collision μ d - η / d := by
  exact product_gap hd hc (JSS.maskMass μ) (JSS.maskMass_nonneg hμ)
    (fun i x => μ (L i x)) (fun i x => hμ _) i
    (fun i => nonzero_form_moment_le μ hμ hs (L i) (hne i) d) hi

omit [DecidableEq P] in
theorem graph_copy_split_gap (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1) {d : ℕ} (hd : 0 < d) (hc : Fintype.card P = d)
    (L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q)
    (hcopy : ∀ i, IsCopy μ (L i)) (hblock : ¬ IsBlockGraph μ L) {η : ℝ}
    (hgap : ∀ a : Fin (d + 1), 0 < a.val → a.val < d →
      collision μ a.val * collision μ (d - a.val) ≤ collision μ d - η) :
    graphMass μ L ≤ collision μ d - η := by
  choose s a hp he using hcopy
  have hex : ∃ i l, s i ≠ s l := by
    by_contra! hn
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hc ▸ hd)
    apply hblock
    refine ⟨s i, fun l => ⟨a l, hp l, ?_⟩⟩
    intro x
    rw [he, hn l i]
  obtain ⟨i, l, hil⟩ := hex
  have hev (x : F → ZMod q) (i : P) : μ (L i x) = μ (x (s i)) := by
    rw [he i x]
    simpa only [affine_apply, add_zero] using hp i (x (s i))
  unfold graphMass
  simp_rw [hev]
  exact copy_mass_split_gap μ hμ hs hc hgap s i l hil

/-- A normalized law with at least two positive atoms has a uniform atom
ceiling strictly below one, even when unused ambient symbols have weight zero. -/
theorem exists_atom_ceiling {A : Type*} [Fintype A] (μ : A → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, μ x ≤ ρ := by
  obtain ⟨u, v, hu, hv, huv⟩ := hn
  let : Nonempty A := ⟨u⟩
  have hne : u ≠ v := fun h => huv (congrArg μ h)
  have hlt (x : A) : μ x < 1 := by
    obtain ⟨y, hy, hxy⟩ : ∃ y, 0 < μ y ∧ y ≠ x := by
      by_cases hx : x = u
      · exact ⟨v, hv, fun h => hne (hx.symm.trans h.symm)⟩
      · exact ⟨u, hu, Ne.symm hx⟩
    rw [← hs]
    calc
      μ x = ∑ z, if z = x then μ z else 0 := by simp
      _ < ∑ z, μ z := by
        apply sum_lt_sum
        · intro z _
          split
          · exact le_rfl
          · exact hμ z
        · exact ⟨y, mem_univ _, by simp [hxy, hy]⟩
  obtain ⟨x, _, hmax⟩ := exists_max_image univ μ univ_nonempty
  exact ⟨μ x, hμ x, hlt x, fun y => hmax y (mem_univ _)⟩

/-- One positive gap applies to every homogeneous pivot graph of the fixed
codimension. The only exceptions are pure zero graphs and one proportional
block of law-preserving coordinate copies. -/
theorem graph_uniform_gap (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hnu : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y)
    (d : ℕ) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ (F P : Type) [Fintype F] [Fintype P]
      [DecidableEq F] [DecidableEq P], Fintype.card P = d →
      ∀ L : P → (F → ZMod q) →ₗ[ZMod q] ZMod q,
      ¬ IsZeroGraph L → ¬ IsBlockGraph μ L →
      graphMass μ L ≤ max (μ 0 ^ d) (collision μ d) - η := by
  obtain ⟨ρ, hρ, hρ1, hmax⟩ := exists_atom_ceiling μ hμ hs hnu
  have hn : ∃ x y, μ x ≠ μ y := by
    obtain ⟨x, y, _, _, h⟩ := hnu
    exact ⟨x, y, h⟩
  obtain ⟨ηf, hηf, hf⟩ := noncopy_uniform_gap μ hμ hs hn hρ hρ1 hmax hd
  obtain ⟨ηp, hηp, hpart⟩ := binary_partition_gap μ hμ hs hnu d
  obtain ⟨ηz, hηz, hmix⟩ := mixed_zero_uniform_gap μ hμ hs hnu (hμ 0) d
  let η := min (ηf / d) (min ηp ηz)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hη : 0 < η := lt_min (div_pos hηf hd') (lt_min hηp hηz)
  refine ⟨η, hη, ?_⟩
  intro F P _ _ _ _ hc L hzero hblock
  have hηf' : η ≤ ηf / d := min_le_left _ _
  have hηp' : η ≤ ηp := (min_le_right _ _).trans (min_le_left _ _)
  have hηz' : η ≤ ηz := (min_le_right _ _).trans (min_le_right _ _)
  have hM : collision μ d ≤ max (μ 0 ^ d) (collision μ d) := le_max_right _ _
  by_cases hall : ∀ i, L i ≠ 0
  · by_cases hcops : ∀ i, IsCopy μ (L i)
    · have h := graph_copy_split_gap μ hμ hs hd hc L hcops hblock hpart
      linarith
    · obtain ⟨i, hi⟩ := not_forall.mp hcops
      have hm := hf F (L i) (hall i) hi
      have h := graph_noncopy_gap μ hμ hs hd hc L hall i hm
      linarith
  · have hex : ∃ i, L i = 0 := by simpa using hall
    have hsome : ∃ i, L i ≠ 0 := by simpa [IsZeroGraph] using hzero
    let Z := {i : P // L i = 0}
    let Q := {i : P // L i ≠ 0}
    have hz : 0 < Fintype.card Z := by
      obtain ⟨i, hi⟩ := hex
      exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    have hq : 0 < Fintype.card Q := by
      obtain ⟨i, hi⟩ := hsome
      exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    have hsum : Fintype.card Z + Fintype.card Q = d := by
      have he := Fintype.sum_subtype_add_sum_subtype (fun i : P => L i = 0)
        (fun _ => (1 : ℕ))
      simpa only [sum_const, card_univ, smul_eq_mul, mul_one, hc] using he
    have hqd : Fintype.card Q < d := by omega
    have he : Fintype.card Z = d - Fintype.card Q := by omega
    have hg := graph_mixed_mass μ hμ hs L hq
    change graphMass μ L ≤ μ 0 ^ Fintype.card Z * collision μ (Fintype.card Q) at hg
    rw [he] at hg
    have hm := hmix (Fintype.card Q) hq hqd
    linarith

end JSS.Extremizer
