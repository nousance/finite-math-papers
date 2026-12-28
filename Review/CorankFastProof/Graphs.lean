module

public import Review.CorankFastProof.Overlap
public import FiniteMath.Corank.GridCount

@[expose] public section

/-! # Quiet graphs

The first two lists of a graph form the prefix. The low orders are tested by a sum over all
positions, the others by a product over the prefix. -/

noncomputable section
namespace CorankFast
open Finset GraphLaw
open scoped BigOperators Classical DyadicDual

variable {J n k a m u : ℕ}

/-- The positions of the first two blocks. -/
def pre {G : Type*} (v : Smooth.Blocks G a m) : Fin (a+m) → G := Fin.append v.1 v.2.1

section Law
variable {G : Type*} [Fintype G]

def pairEquiv (G : Type*) (a m : ℕ) : Smooth.Blocks G a m ≃ (Fin (a+m) → G) × (Fin m → G) :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Fin.appendEquiv a m) (Equiv.refl _))

lemma pr_pair (Q : (Fin (a+m) → G) → (Fin m → G) → Prop) :
    Smooth.pr (fun v : Smooth.Blocks G a m => Q (pre v) v.2.2) =
      Smooth.pr (fun w : (Fin (a+m) → G) × (Fin m → G) => Q w.1 w.2) :=
  pr_equiv (pairEquiv G a m) fun w => Q w.1 w.2

lemma pr_pre [Nonempty G] (Q : (Fin (a+m) → G) → Prop) :
    Smooth.pr (fun v : Smooth.Blocks G a m => Q (pre v)) = Smooth.pr Q := by
  rw [pr_pair fun x _ => Q x, Smooth.pr_prod]
  unfold Smooth.pr
  simp only [Fintype.expect_const]

variable [AddCommGroup G]

omit [Fintype G] in
lemma binarySum_append (x : Fin a → G) (y : Fin m → G) (c : Smooth.Cube (Fin a))
    (d : Smooth.Cube (Fin m)) :
    Smooth.binarySum (Fin.append x y) (Fin.append c d) =
      Smooth.binarySum x c + Smooth.binarySum y d := by
  unfold Smooth.binarySum
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma fullDensity_eq (v : Smooth.Blocks G a m) :
    Smooth.fullDensity v =
      Smooth.smear (Smooth.density (Smooth.binarySum (pre v))) (Smooth.binarySum v.2.2) := by
  rw [Smooth.smear_density]
  funext z
  unfold Smooth.fullDensity Smooth.density
  congr 1
  rw [← pr_equiv (Equiv.prodCongr (Fin.appendEquiv a m) (Equiv.refl _))]
  congr 1
  funext x
  change (_ = z) = (Smooth.binarySum (Fin.append v.1 v.2.1) (Fin.append x.1.1 x.1.2) + _ = z)
  rw [binarySum_append]
  rfl

end Law

variable (E : Order n k a m) (P : AddSubgroup (Ambient J k))

/-- The low orders of a graph. -/
def lowTotal (v : Graph P a m) : ℝ :=
  ∑ z : P with z ≠ 0 ∧ (2^16 : ℕ) • z = 0, ∏ i, Grid.b (output E P v i z)

/-- The test of the higher orders on the prefix. -/
def highTest (r : ℕ) (v : Graph P a m) : Prop :=
  ∀ z : P, (2^16 : ℕ) • z ≠ 0 → ∏ i, Grid.b (pre v i z) ≤ 1/2^r

def still (u r : ℕ) (v : Graph P a m) : Prop :=
  lowTotal E P v ≤ 1/(4*(u:ℝ)) ∧ highTest P r v

lemma output_product (v : Graph P a m) (z : P) :
    ∏ i, Grid.b (output E P v i z) =
      (∏ i, Grid.b (pre v i z)) * (∏ i, Grid.b (v.2.2 i z)) * ∏ i, Grid.b (pivot P i z) := by
  rw [← E.symm.prod_comp]
  simp only [Fintype.prod_sum_type, output_initial, output_middle, output_final, output_pivot]
  rw [Fin.prod_univ_add]
  have h (i) : Grid.b (pivot P i z) = Grid.b (z.val i) := rfl
  simp only [pre, Fin.append_left, Fin.append_right, h]
  ring

/-- Points of the group are characters of its graphs. -/
def chars : P ≃+ AddChar (DyadicDual.Dual P (2^J)) ℂ :=
  DyadicDual.evalEquiv (DyadicDual.subgroup_killed P)

lemma factor_chars (z : P) (g : DyadicDual.Dual P (2^J)) : factor (chars P z) g = Grid.b (g z) := rfl

lemma mem_high (z : P) :
    chars P z ∈ highChars (DyadicDual.Dual P (2^J)) 16 ↔ (2^16 : ℕ) • z ≠ 0 := by
  rw [highChars, mem_filter, ← map_nsmul, Ne, (chars P).map_eq_zero_iff]
  simp

lemma calm_of_still {r : ℕ} {q : ℝ} (hq : 1/2^r ≤ q) {v : Graph P a m} (h : still E P u r v) :
    calm 16 (1/(4*(u:ℝ))) q (pivot P) (pre v) v.2.2 := by
  constructor
  · refine le_trans (le_of_eq ?_) h.1
    unfold lowTotal
    symm
    refine sum_equiv (chars P).toEquiv (fun z => ?_) (fun z _ => ?_)
    · change _ ↔ chars P z ∈ _
      have h0 : chars P z = 0 ↔ z = 0 := (chars P).map_eq_zero_iff
      rw [mem_erase, mem_compl, mem_high, mem_filter, Ne, Ne, h0]
      simp
    · rw [output_product]
      rfl
  · intro ψ hψ
    obtain ⟨z, rfl⟩ := (chars P).surjective ψ
    exact (h.2 z ((mem_high P z).mp hψ)).trans hq

lemma exceeds_of_mean {c : ℝ} {v : Graph P a m} (h : c < Nat.card P * π (output E P v)) :
    exceeds c (pivot P) (pre v) v.2.2 := by
  refine ⟨0, ?_⟩
  rw [← fullDensity_eq, ← density_identity E (pivot P), dual_card]
  exact h

lemma low_chars_card (hJ : 16 ≤ J) :
    #(highChars (DyadicDual.Dual P (2^J)) 16)ᶜ ≤ 2^(16*k) := by
  have h1 := Witness.card_low (fun _ : Fin k => J) (AddEquiv.refl (Ambient J k)) (fun _ => hJ)
  rw [Fintype.card_fin, ← pow_mul] at h1
  rw [← h1, ← Nat.card_eq_finsetCard]
  let f (ψ : ↥(highChars (DyadicDual.Dual P (2^J)) 16)ᶜ) : Witness.low (Ambient J k) 16 :=
    ⟨((chars P).symm ψ.val).val, by
      have h := mem_compl.mp ψ.property
      rw [← (chars P).apply_symm_apply ψ.val, mem_high, not_not] at h
      exact congrArg Subtype.val h⟩
  refine Nat.card_le_card_of_injective f fun x y h => ?_
  apply Subtype.ext
  apply (chars P).symm.injective
  have h2 : ((chars P).symm x.val).val = ((chars P).symm y.val).val :=
    congrArg (fun q : Witness.low (Ambient J k) 16 => q.val) h
  exact Subtype.ext h2

section Nested
variable {P Q : AddSubgroup (Ambient J k)}

lemma pre_restrict (hpq : P ≤ Q) (v : Graph Q a m) (i) (z : P) :
    pre (restrict hpq v) i z = pre v i (AddSubgroup.inclusion hpq z) := by
  unfold pre
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.append_left]; rfl
  · rw [Fin.append_right, Fin.append_right]; rfl

lemma inclusion_smul (hpq : P ≤ Q) (z : P) :
    (2^16 : ℕ) • AddSubgroup.inclusion hpq z = 0 ↔ (2^16 : ℕ) • z = 0 := by
  rw [← map_nsmul, ← map_zero (AddSubgroup.inclusion hpq),
    (AddSubgroup.inclusion_injective hpq).eq_iff]

/-- Both tests pass to subgroups. -/
theorem still_restrict {r : ℕ} (hpq : P ≤ Q) {v : Graph Q a m} (h : still E Q u r v) :
    still E P u r (restrict hpq v) := by
  constructor
  · refine le_trans ?_ h.1
    unfold lowTotal
    refine sum_le_sum_of_injOn (AddSubgroup.inclusion hpq)
      (AddSubgroup.inclusion_injective hpq).injOn (fun y hy => ?_) (fun z _ => ?_)
      (fun z _ _ => prod_nonneg fun _ _ => Grid.b_nonneg _)
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨-, h0, h1⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_univ _, DyadicDual.inclusion_ne_zero hpq h0,
        (inclusion_smul hpq z).mpr h1⟩
    · rw [output_restrict]
      rfl
  · intro z hz
    simp_rw [pre_restrict]
    exact h.2 _ (mt (inclusion_smul hpq z).mp hz)

end Nested

end CorankFast
