module

public import Review.BinaryProductProof.GrowOrbit

@[expose] public section

/-! # Adding one point at a time -/

noncomputable section
namespace SignProjection.Grow

open Finset Spanning
open scoped Classical

/-- Every set of `a+1` elements arises from `a+1` of its subsets by adding one element. -/
theorem sum_add_one {α M : Type*} [DecidableEq α] [AddCommMonoid M] (S : Finset α) (a : ℕ) (F : Finset α → M) :
    ∑ P ∈ S.powersetCard (a+1), (a+1) • F P =
      ∑ P ∈ S.powersetCard a, ∑ x ∈ S \ P, F (insert x P) := by
  have left : ∑ P ∈ S.powersetCard (a+1), (a+1) • F P =
      ∑ P ∈ S.powersetCard (a+1), ∑ _x ∈ P, F P :=
    sum_congr rfl fun P hP => by rw [sum_const, (mem_powersetCard.mp hP).2]
  rw [left, sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, x⟩ h
    obtain ⟨hP, hx⟩ := mem_sigma.mp h
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
    simp only at hx
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans sub, ?_⟩, ?_⟩
    · rw [card_erase_of_mem hx, card, Nat.add_sub_cancel]
    · exact mem_sdiff.mpr ⟨sub hx, notMem_erase _ _⟩
  · rintro ⟨P, x⟩ h
    obtain ⟨hP, hx⟩ := mem_sigma.mp h
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
    obtain ⟨xS, xP⟩ := mem_sdiff.mp hx
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset xS sub, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem xP, card]
  · rintro ⟨P, x⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨P, x⟩ h
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨P, x⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]

variable {r : ℕ} {M : Type*} [CommRing M]

/-- The sum of a weight over the completions of all sets of `a` points. -/
def total (r a : ℕ) (w : Finset (Space r) → M) : M := ∑ P ∈ (half r).powersetCard a, w (cl P)

/-- One step: a point inside the completion changes nothing, one outside enlarges it. -/
def step (a : ℕ) (w : Finset (Space r) → M) (E : Finset (Space r)) : M :=
  (#E - a) * w E + ∑ x ∈ half r \ E, w (cl (insert x E))

theorem total_succ (a : ℕ) (w : Finset (Space r) → M) :
    ((a+1 : ℕ) : M) * total r (a+1) w = total r a (step a w) := by
  have h := sum_add_one (half r) a fun P => w (cl P)
  simp only [nsmul_eq_mul] at h
  rw [total, mul_sum, h, total]
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
  have sc := subset_cl sub
  have split : half r \ P = (cl P \ P) ∪ (half r \ cl P) := by
    ext x
    simp only [mem_sdiff, mem_union]
    have a : x ∈ P → x ∈ cl P := fun h => sc h
    have b : x ∈ cl P → x ∈ half r := fun h => cl_half P h
    tauto
  have disj : Disjoint (cl P \ P) (half r \ cl P) :=
    disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_sdiff.mp hx).1
  rw [split, sum_union disj, step]
  congr 1
  · have same : ∀ x ∈ cl P \ P, w (cl (insert x P)) = w (cl P) := fun x hx => by
      rw [← cl_insert sub, insert_eq_of_mem (mem_sdiff.mp hx).1, cl_cl sub]
    rw [sum_congr rfl same, sum_const, card_sdiff_of_subset sc, card, nsmul_eq_mul,
      Nat.cast_sub (card ▸ card_le_card sc)]
  · exact sum_congr rfl fun x _ => by rw [cl_insert sub]

/-- A weight that depends only on the orbit. -/
def Invariant (w : Finset (Space r) → M) : Prop :=
  ∀ D E, D ⊆ half r → E ⊆ half r → SameOrbit D E → w D = w E

/-- The points outside a set correspond under a signed coordinate permutation. -/
theorem sum_outside {E E' : Finset (Space r)} (hE : E ⊆ half r) (hE' : E' ⊆ half r)
    (h : SameOrbit E E') {w : Finset (Space r) → M} (hw : Invariant w) :
    ∑ x ∈ half r \ E, w (cl (insert x E)) = ∑ x ∈ half r \ E', w (cl (insert x E')) := by
  obtain ⟨g, hg, c⟩ := sameOrbit_iff.mp h
  have maps : ∀ {g : Space r ≃ₗ[ℝ] Space r} {E E' : Finset (Space r)}, Signed g → E ⊆ half r → E' ⊆ half r →
      Carries g E E' → ∀ x ∈ half r \ E, lift g x ∈ half r \ E' := by
    intro g E E' hg hE hE' c x hx
    obtain ⟨xh, xE⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨lift_mem hg xh, fun h => xE ((c.lift_iff hg hE hE' xh).mp h)⟩
  have back : ∀ {g : Space r ≃ₗ[ℝ] Space r}, Signed g → ∀ x ∈ half r, lift g.symm (lift g x) = x := by
    intro g hg x hx
    have m := lift_mem hg.symm (lift_mem hg hx)
    have key : lift g.symm (lift g x) = x ∨ lift g.symm (lift g x) = -x := by
      rcases lift_eq g.symm (lift g x) with a | a <;> rcases lift_eq g x with b | b <;> rw [a, b] <;> simp
    exact key.elim id (half_unique m hx)
  refine sum_nbij' (lift g) (lift g.symm) (maps hg hE hE' c) (maps hg.symm hE' hE c.symm)
    (fun x hx => back hg x (mem_sdiff.mp hx).1)
    (fun x hx => by simpa using back hg.symm x (mem_sdiff.mp hx).1) fun x _ => ?_
  exact hw _ _ (cl_half _) (cl_half _)
    (SameOrbit.cl (sameOrbit_iff.mpr ⟨g, hg, c.insert (lift_eq g x)⟩))

theorem Invariant.step {w : Finset (Space r) → M} (hw : Invariant w) (a : ℕ) : Invariant (step a w) := by
  intro D E hD hE h
  unfold Grow.step
  rw [hw D E hD hE h, h.card hD hE, sum_outside hD hE h hw]

/-! ## Representatives -/

def Representatives (R : Finset (Finset (Space r))) : Prop :=
  (∀ D ∈ R, D ⊆ half r ∧ completion D = D) ∧
    ∀ D ⊆ half r, completion D = D → ∃! E, E ∈ R ∧ SameOrbit D E

theorem representatives_exist (r : ℕ) : ∃ R : Finset (Finset (Space r)), Representatives R := by
  let S := (half r).powerset.filter fun D => completion D = D
  have mem : ∀ D, D ∈ S ↔ D ⊆ half r ∧ completion D = D := fun D => by
    rw [mem_filter, mem_powerset]
  let s : Setoid (Finset (Space r)) := ⟨SameOrbit, SameOrbit.refl, SameOrbit.symm, SameOrbit.trans⟩
  let ρ : Quotient s → Finset (Space r) := fun q => if h : ∃ E ∈ S, Quotient.mk s E = q then h.choose else ∅
  have hρ : ∀ D ∈ S, ρ (Quotient.mk s D) ∈ S ∧ SameOrbit D (ρ (Quotient.mk s D)) := by
    intro D hD
    have h : ∃ E ∈ S, Quotient.mk s E = Quotient.mk s D := ⟨D, hD, rfl⟩
    have e : ρ (Quotient.mk s D) = h.choose := dite_eq_left h
    rw [e]
    exact ⟨h.choose_spec.1, SameOrbit.symm (Quotient.exact h.choose_spec.2)⟩
  refine ⟨S.image fun D => ρ (Quotient.mk s D), fun E hE => ?_, fun D sub closed => ?_⟩
  · obtain ⟨D, hD, rfl⟩ := mem_image.mp hE
    exact (mem _).mp (hρ D hD).1
  · have hD := (mem D).mpr ⟨sub, closed⟩
    refine ⟨ρ (Quotient.mk s D), ⟨mem_image_of_mem _ hD, (hρ D hD).2⟩, ?_⟩
    rintro E ⟨hE, h⟩
    obtain ⟨D', hD', rfl⟩ := mem_image.mp hE
    have : Quotient.mk s D' = Quotient.mk s D := Quotient.sound ((hρ D' hD').2.trans h.symm)
    simp only [this]

def L (a : ℕ) (D : Finset (Space r)) : ℕ := #{P ∈ (half r).powersetCard a | SameOrbit (completion P) D}

def m (E D : Finset (Space r)) : ℕ := #{x ∈ half r \ E | SameOrbit (completion (insert x E)) D}

variable {R : Finset (Finset (Space r))}

theorem Representatives.closed (hR : Representatives R) {D : Finset (Space r)} (hD : D ∈ R) :
    D ⊆ half r ∧ cl D = D := by
  obtain ⟨a, b⟩ := hR.1 D hD
  exact ⟨a, by rwa [completion_eq a] at b⟩

/-- A sum over all closed sets with an invariant weight, by orbits. -/
theorem sum_orbits (hR : Representatives R) {w : Finset (Space r) → M} (hw : Invariant w) (a : ℕ) :
    total r a w = ∑ D ∈ R, L a D * w D := by
  have one : ∀ P ∈ (half r).powersetCard a, w (cl P) = ∑ D ∈ R, if SameOrbit (completion P) D then w D else 0 := by
    intro P hP
    have sub := (mem_powersetCard.mp hP).1
    obtain ⟨E, ⟨hE, h⟩, unique⟩ := hR.2 (cl P) (cl_half P) (by rw [completion_eq (cl_half P), cl_cl sub])
    rw [completion_eq sub, sum_eq_single E]
    · rw [ite_eq_left h]
      exact hw _ _ (cl_half P) (hR.closed hE).1 h
    · exact fun D hD ne => ite_eq_right fun h' => ne (unique D ⟨hD, h'⟩)
    · exact fun no => (no hE).elim
  rw [total, sum_congr rfl one, sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl

/-- The weight that recognizes one orbit. -/
def spot (D E : Finset (Space r)) : ℤ := if SameOrbit E D then 1 else 0

theorem spot_invariant (D : Finset (Space r)) : Invariant (spot D) := fun E F _ _ h => by
  unfold spot
  simp only [sameOrbit_congr h]

theorem total_spot (a : ℕ) (D : Finset (Space r)) : total r a (spot D) = L a D := by
  rw [L, card_filter, Nat.cast_sum, total]
  refine sum_congr rfl fun P hP => ?_
  rw [completion_eq (mem_powersetCard.mp hP).1, spot]
  split <;> simp

theorem m_eq (E D : Finset (Space r)) (hE : E ⊆ half r) :
    ∑ x ∈ half r \ E, spot D (cl (insert x E)) = m E D := by
  rw [m, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [completion_eq (insert_half hE (mem_sdiff.mp hx).1), spot]
  split <;> simp

/-- Adding a point outside a closed set makes the completion larger. -/
theorem m_small {E D : Finset (Space r)} (hE : E ⊆ half r) (hD : D ⊆ half r) (h : m E D ≠ 0) : #E < #D := by
  obtain ⟨x, hx⟩ := card_ne_zero.mp h
  obtain ⟨hx, same⟩ := mem_filter.mp hx
  obtain ⟨xh, xE⟩ := mem_sdiff.mp hx
  have sub := insert_half hE xh
  rw [completion_eq sub] at same
  rw [← same.card (cl_half _) hD]
  have := card_le_card (subset_cl sub)
  rw [card_insert_of_notMem xE] at this
  omega

theorem growth (hR : Representatives R) {D : Finset (Space r)} (hD : D ∈ R) {a : ℕ} (ha : 1 ≤ a) :
    (a * L a D : ℤ) = (#D - a + 1) * L (a-1) D + ∑ E ∈ R with #E < #D, m E D * L (a-1) E := by
  obtain ⟨a, rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
  have hD' := hR.closed hD
  have h := total_succ (r := r) a (spot D)
  rw [total_spot, sum_orbits hR ((spot_invariant D).step a)] at h
  rw [Nat.add_sub_cancel, h]
  have each : ∀ E ∈ R, (L a E : ℤ) * step a (spot D) E =
      (if D = E then ((#D : ℤ) - a) * L a D else 0) + (m E D : ℤ) * L a E := by
    intro E hE
    have hE' := hR.closed hE
    rw [step, m_eq E D hE'.1, mul_add]
    congr 1
    · by_cases e : D = E
      · subst e
        rw [spot, ite_eq_left (SameOrbit.refl D), ite_eq_left rfl]; ring
      · have no : ¬ SameOrbit E D := by
          intro h
          obtain ⟨F, -, unique⟩ := hR.2 E hE'.1 (hR.1 E hE).2
          exact e ((unique D ⟨hD, h⟩).trans (unique E ⟨hE, SameOrbit.refl E⟩).symm)
        rw [spot, ite_eq_right no, ite_eq_right e]; ring
    · ring
  rw [sum_congr rfl each, sum_add_distrib, sum_ite_eq, ite_eq_left hD]
  congr 1
  · push_cast; ring
  · rw [Nat.cast_sum]
    simp only [Nat.cast_mul]
    symm
    refine sum_subset (filter_subset _ _) fun E hE no => ?_
    have : m E D = 0 := by
      by_contra ne
      exact no (mem_filter.mpr ⟨hE, m_small (hR.closed hE).1 hD'.1 ne⟩)
    rw [this]; simp

theorem singletons (hr : 1 ≤ r) (hR : Representatives R) {D : Finset (Space r)} (hD : D ∈ R) :
    L 1 D = if #D = 1 then 2^(r-1) else 0 := by
  have hD' := hR.closed hD
  have one : ∀ x ∈ half r, cl {x} = {x} := by
    intro x hx
    have e := cl_outside (P := (∅ : Finset (Space r))) (empty_subset _) hx (by
      rw [spanP, coe_empty, Submodule.span_empty, Submodule.mem_bot]
      rintro rfl
      exact sign_ne_zero ((mem_half.mp hx).1 ⟨0, hr⟩) rfl)
    have z : cl (∅ : Finset (Space r)) = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have := (mem_filter.mp hy).2 0 (fun _ h => (notMem_empty _ h).elim)
      exact sign_ne_zero this (zero_dotProduct _)
    rwa [z] at e
  have all : ∀ x ∈ half r, ∀ y ∈ half r, SameOrbit {x} {y} := by
    intro x hx y hy
    have hx := (mem_half.mp hx).1
    have hy := (mem_half.mp hy).1
    refine ⟨Equiv.refl _, fun i => y i * x i, fun i => (hy i).prod (hx i), fun z => ?_⟩
    have e : move (Equiv.refl _) (fun i => y i * x i) x = y := funext fun i => by
      rw [move, Equiv.refl_apply, mul_assoc, sign_sq (hx i), mul_one]
    simp only [mem_singleton, exists_eq_left, e]
    exact or_congr Iff.rfl neg_eq_iff_eq_neg
  rw [L]
  split
  · rename_i c
    obtain ⟨y, rfl⟩ := card_eq_one.mp c
    have hy := hD'.1 (mem_singleton_self y)
    rw [filter_true_of_mem, card_powersetCard, half_card hr, Nat.choose_one_right]
    intro P hP
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
    obtain ⟨x, rfl⟩ := card_eq_one.mp card
    have hx := sub (mem_singleton_self x)
    rw [completion_eq sub, one x hx]
    exact all x hx y hy
  · rename_i c
    rw [card_eq_zero, filter_eq_empty_iff]
    intro P hP h
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
    obtain ⟨x, rfl⟩ := card_eq_one.mp card
    have hx := sub (mem_singleton_self x)
    rw [completion_eq sub, one x hx] at h
    exact c (by rw [← h.card (singleton_subset_iff.mpr hx) hD'.1, card_singleton])

end SignProjection.Grow
