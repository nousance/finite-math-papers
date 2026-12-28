module

public import Review.ExpansionProof.LawBridge

@[expose] public section

/-!
# Conditioning on a set of row labels and the surviving one-column atom

For any fixed head, the two blocks of a fresh column are independent.
If a linear form has a large atom, some value of the head leaves a large
atom on its complement. This conclusion uses only the fresh-column law.
-/

noncomputable section
namespace FiniteMath.Boundary.HeadLaw

open Finset FiniteMath.Review
open scoped Classical

variable {m l : ℕ} {ρ δ r p b c d : ℝ}

def front (I : Finset (Fin m)) : Fin I.card ↪o Fin m := I.orderEmbOfFin rfl

def back (I : Finset (Fin m)) : Fin (m - I.card) ↪o Fin m :=
  Iᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin])

theorem disjoint (I : Finset (Fin m)) (i j) : front I i ≠ back I j := by
  have hi : front I i ∈ I := I.orderEmbOfFin_mem rfl i
  have hj : back I j ∈ Iᶜ := Iᶜ.orderEmbOfFin_mem _ j
  exact fun h => mem_compl.mp hj (h ▸ hi)

theorem front_surjective (I : Finset (Fin m)) (i : Fin m) (hi : i ∈ I) :
    ∃ a, front I a = i := by
  change i ∈ Set.range (I.orderEmbOfFin rfl)
  rwa [I.range_orderEmbOfFin rfl]

def splitIndex (I : Finset (Fin m)) : Fin I.card ⊕ Fin (m - I.card) ≃ Fin m :=
  Equiv.ofBijective (Sum.elim (front I) (back I)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(front I).injective.sumElim (back I).injective (disjoint I), by
        have h := I.card_le_univ
        simp only [Fintype.card_sum, Fintype.card_fin] at *
        omega⟩

theorem sum_split {M : Type*} [AddCommMonoid M] (I : Finset (Fin m)) (f : Fin m → M) :
    (∑ i, f i) = (∑ i, f (front I i)) + (∑ i, f (back I i)) := by
  rw [← (splitIndex I).sum_comp, Fintype.sum_sum_type]
  rfl

theorem colMass_split (I : Finset (Fin m)) (x : Word m) :
    colMass r p b x = colMass r p b (x ∘ front I) * colMass r p b (x ∘ back I) := by
  unfold colMass
  rw [← (splitIndex I).prod_comp (fun i => ![r, p, b] (x i)), Fintype.prod_sum_type]
  rfl

theorem colMass_expect_split (I : Finset (Fin m))
    (P : Word I.card → Word (m - I.card) → ℝ) :
    (∑ x : Word m, colMass r p b x * P (x ∘ front I) (x ∘ back I)) =
      ∑ y, colMass r p b y * ∑ z, colMass r p b z * P y z := by
  let e : Word m ≃ Word I.card × Word (m - I.card) :=
    ((splitIndex I).symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  calc
    _ = ∑ yz : Word I.card × Word (m - I.card),
        colMass r p b yz.1 * (colMass r p b yz.2 * P yz.1 yz.2) := by
      rw [← e.sum_comp]
      refine sum_congr rfl fun x _ => ?_
      rw [colMass_split I x, mul_assoc]
      rfl
    _ = _ := by simp only [Fintype.sum_prod_type, mul_sum]

def form (u : Fin m → ℝ) (x : Word m) := ∑ i, (vector x i : ℝ) * u i

theorem form_split (I : Finset (Fin m)) (u : Fin m → ℝ) (x : Word m) :
    form u x = form (u ∘ front I) (x ∘ front I) + form (u ∘ back I) (x ∘ back I) :=
  sum_split I (fun i => (vector x i : ℝ) * u i)

theorem atom_expect (ρ δ : ℝ) (u : Fin m → ℝ) (z : ℝ) :
    ExpansionInput.freshAtom ρ δ u z =
      ∑ x, colMass ρ (pos ρ δ) (neg ρ δ) x * if form u x = z then 1 else 0 := by
  rw [← Input_atom]
  refine sum_congr rfl fun x _ => ?_
  change (if form u x = z then _ else _) = _
  by_cases h : form u x = z <;> simp [h]

theorem atom_split (ρ δ : ℝ) (I : Finset (Fin m)) (u : Fin m → ℝ) (z : ℝ) :
    ExpansionInput.freshAtom ρ δ u z =
      ∑ y, colMass ρ (pos ρ δ) (neg ρ δ) y *
        ExpansionInput.freshAtom ρ δ (u ∘ back I) (z - form (u ∘ front I) y) := by
  simp only [atom_expect]
  rw [← colMass_expect_split I (fun y x =>
    if form (u ∘ back I) x = z - form (u ∘ front I) y then 1 else 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [form_split I u x]
  simp only [eq_sub_iff_add_eq, add_comm]

theorem atom_tail (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : |δ| ≤ 1 / 2)
    (I : Finset (Fin m)) (u : Fin m → ℝ) {z : ℝ}
    (hz : d < ExpansionInput.freshAtom ρ δ u z) :
    ∃ z', d < ExpansionInput.freshAtom ρ δ (u ∘ back I) z' := by
  by_contra! h
  refine hz.not_ge ?_
  rw [atom_split ρ δ I]
  calc
    _ ≤ ∑ y : Word I.card, colMass ρ (pos ρ δ) (neg ρ δ) y * d :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h _)
        (colMass_nonneg hρ (pos_nonneg hρ' hδ) (neg_nonneg hρ' hδ) y)
    _ = d := by rw [← sum_mul, colMass_sum (pos_neg_sum ρ δ), one_mul]

/-- Charge the head event exactly once. The tail requirement may depend
on the realized head. No positivity of the head probability is needed. -/
theorem prob_head_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (h : r + p + b = 1)
    (I : Finset (Fin m)) (E F : Sample m l → Prop)
    (hE : ∀ x y, (∀ j i, i ∈ I → x j i = y j i) → E x → E y)
    (Q : Sample I.card l → Sample (m - I.card) l → Prop)
    (hQ : ∀ y, prob r p b (Q y) ≤ c)
    (hF : ∀ x, F x → Q (subSample (front I) id x) (subSample (back I) id x)) :
    prob r p b (fun x => E x ∧ F x) ≤ prob r p b E * c := by
  let P := fun y : Sample I.card l => ∃ x, subSample (front I) id x = y ∧ E x
  have hP (x : Sample m l) : E x ↔ P (subSample (front I) id x) := by
    refine ⟨fun hx => ⟨x, rfl, hx⟩, ?_⟩
    rintro ⟨x', hx', he⟩
    refine hE x' x ?_ he
    intro j i hi
    obtain ⟨a, rfl⟩ := front_surjective I i hi
    exact congrFun (congrFun hx' j) a
  have hpE : prob r p b E = prob r p b P :=
    (prob_congr hP).trans (prob_subSample h (front I).injective Function.injective_id P)
  rw [hpE]
  refine (prob_mono hr hp hb
    (F := fun x => P (subSample (front I) id x) ∧
      Q (subSample (front I) id x) (subSample (back I) id x))
    (fun x hx => ⟨(hP x).mp hx.1, hF x hx.2⟩)).trans ?_
  exact prob_blocks_and_le hr hp hb h
    (Function.injective_id.prodMap (front I).injective)
    (Function.injective_id.prodMap (back I).injective)
    (fun a b hab => disjoint I a.2 b.2 (congrArg Prod.snd hab)) P Q (fun y _ => hQ y)

end FiniteMath.Boundary.HeadLaw
end
