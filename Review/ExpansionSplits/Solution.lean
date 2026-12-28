module

public import Review.ExpansionExposure.Solution
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Charging all fixed-size choices of columns

One candidate per set of columns suffices. Each candidate orders its own
exposed coordinates in advance and leaves the complement in its original
coordinates. The bound includes every residue label and every trial
selected after exposure.
-/

noncomputable section
namespace FiniteMath.Review.ExpansionIndex.Splits

open scoped Classical

/-- The column sets with exactly one position per exposed index. -/
abbrev ColumnSet (ι : Type) [Fintype ι] (l : ℕ) :=
  {s : Finset (Fin l) // s.card = Fintype.card ι}

/-- Choose the ordering for every set simultaneously, before seeing a sample.
The remaining coordinates retain their original column indices. -/
theorem exists_splits (ι : Type) [Fintype ι] (l : ℕ) :
    ∃ e : ∀ s : ColumnSet ι l, ι ⊕ ↥(s.valᶜ) ≃ Fin l, ∀ s,
      Set.range (fun j => e s (.inl j)) = ↑s.val ∧ ∀ k, e s (.inr k) = k.val := by
  let left (s : ColumnSet ι l) : ι ≃ ↥s.val :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, s.property])
  let right (s : ColumnSet ι l) : ↥(s.valᶜ) ≃ {k : Fin l // k ∉ s.val} :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_compl
  refine ⟨fun s => (Equiv.sumCongr (left s) (right s)).trans (Equiv.sumCompl (· ∈ s.val)),
    fun s => ⟨?_, fun _ => rfl⟩⟩
  apply Set.ext
  intro x
  change (∃ j, (left s j).val = x) ↔ x ∈ s.val
  constructor
  · rintro ⟨j, rfl⟩
    exact (left s j).property
  · intro hx
    exact ⟨(left s).symm ⟨x, hx⟩, congrArg Subtype.val ((left s).apply_symm_apply ⟨x, hx⟩)⟩

private theorem total_cost (ι : Type) [Fintype ι] [DecidableEq ι]
    (l d : ℕ) [NeZero d] (D : ℕ) (b : ℝ) :
    (∑ s : ColumnSet ι l, ((Fintype.card (ι → ZMod d) : ℝ) *
      (16 / (d : ℝ)) ^ Fintype.card ι) * ((D : ℝ) * b ^ Fintype.card ↥(s.valᶜ))) =
      (l.choose (Fintype.card ι) : ℝ) * 16 ^ Fintype.card ι * D *
        b ^ (l - Fintype.card ι) := by
  have hI : Fintype.card (ColumnSet ι l) = l.choose (Fintype.card ι) := by
    unfold ColumnSet
    rw [Fintype.card_finset_len, Fintype.card_fin]
  have hR (s : ColumnSet ι l) : Fintype.card ↥(s.valᶜ) = l - Fintype.card ι := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, s.property]
  have hG : (Fintype.card (ι → ZMod d) : ℝ) * (16 / (d : ℝ)) ^ Fintype.card ι =
      16 ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← mul_pow,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]
  simp only [hG, hR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI, mul_assoc]

/-- For one auxiliary law and one nonzero complementary modulus, charge all
possible fixed-size sets of exposed columns. The cover may choose its set
and residue label from the whole sample. Each trial and its necessary tests
on the remaining columns must be determined before seeing those columns. -/
theorem fixed_size_bound {ι : Type} [Fintype ι] {l : ℕ} (d : ℕ) [NeZero d]
    {Y Z W T : Type*} [Fintype Y] [Fintype Z]
    (p : Y → ℝ) (ν : Z → ℝ) (witness : (Fin l → Y) → W → Prop) (hit : W → Z → Prop)
    (e : ∀ s : ColumnSet ι l, ι ⊕ ↥(s.valᶜ) ≃ Fin l)
    (he : ∀ s, Set.range (fun j => e s (.inl j)) = ↑s.val ∧ ∀ k, e s (.inr k) = k.val)
    (early : Z → ColumnSet ι l → (ι → ZMod d) → ι → Y → Prop)
    (trials : Z → ColumnSet ι l → (ι → ZMod d) → (ι → Y) → Finset T)
    (finish : Z → ∀ s : ColumnSet ι l, (ι → ZMod d) → (ι → Y) → T → (↥(s.valᶜ) → Y) → Prop)
    (L b : ℝ) (D : ℕ)
    (hp : (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1) (hν : (∀ z, 0 ≤ ν z) ∧ ∑ z, ν z = 1)
    (hchoose : ∀ x, (∃ w, witness x w) →
      ∃ w, witness x w ∧ L ≤ ∑ z, if hit w z then ν z else 0)
    (hcover : ∀ x z, (∃ w, witness x w ∧ hit w z) →
      ∃ s : ColumnSet ι l, ∃ g : ι → ZMod d,
        let u := fun j => x (e s (.inl j))
        (∀ j, early z s g j (u j)) ∧ ∃ t ∈ trials z s g u, finish z s g u t (fun k => x k.val))
    (hearly : ∀ z s g j, (∑ y, if early z s g j y then p y else 0) ≤ 16 / (d : ℝ))
    (hd : ∀ z s g (u : ι → Y), (∀ j, early z s g j (u j)) → (trials z s g u).card ≤ D)
    (hb : 0 ≤ b)
    (htest : ∀ z s g (u : ι → Y), (∀ j, early z s g j (u j)) →
      ∀ t ∈ trials z s g u, ∃ test : ↥(s.valᶜ) → Y → Prop,
        (∀ j, (∑ y, if test j y then p y else 0) ≤ b) ∧
        ∀ v, finish z s g u t v → ∀ j, test j (v j)) :
    (∑ x : Fin l → Y, if ∃ w, witness x w then ∏ j, p (x j) else 0) * L ≤
      (l.choose (Fintype.card ι) : ℝ) * 16 ^ Fintype.card ι * D *
        b ^ (l - Fintype.card ι) := by
  refine (Exposure.iid_exposure_bound (I := ColumnSet ι l) (H := fun _ => ι)
    (R := fun s => ↥(s.valᶜ)) (G := fun _ => ι → ZMod d)
    p ν witness hit e early trials finish L (fun _ => 16 / (d : ℝ)) (fun _ => b) (fun _ => D)
    hp hν hchoose ?_ hearly hd (fun _ => hb) htest).trans_eq (total_cost ι l d D b)
  intro x z hx
  obtain ⟨s, g, hu, t, ht, hf⟩ := hcover x z hx
  refine ⟨s, g, hu, t, ht, ?_⟩
  change finish z s g (fun j => x (e s (.inl j))) t (fun k => x (e s (.inr k)))
  simpa only [(he s).2] using hf

#print axioms exists_splits
#print axioms fixed_size_bound

end FiniteMath.Review.ExpansionIndex.Splits
end
