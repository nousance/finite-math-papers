module

public import Review.ExpansionExplicitProof.Rational
public import Review.ExpansionSplits.Solution

@[expose] public section

/-! # One level of the reverse count without the full rank assumption

The transformed columns lie in a space of dimension r, so r positions contain a
spanning set. A row chosen from these columns alone must kill all others. -/

noncomputable section
namespace FiniteMath.Boundary.Explicit

open Finset Matrix Filter FiniteMath.Review.ExpansionIndex
open scoped Classical

variable {m l q : ℕ} {r p b β u : ℝ}

/-- A positions set of the size of the row index contains a spanning set. -/
theorem spanning_positions {ι K : Type} [Fintype ι] [Field K] (hl : Fintype.card ι ≤ l)
    (c : Fin l → ι → K) : ∃ s : Splits.ColumnSet ι l, ∀ g : ι → K,
      (∀ j ∈ s.val, g ⬝ᵥ c j = 0) → ∀ j, g ⬝ᵥ c j = 0 := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K c
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : (univ.image a).card ≤ Fintype.card ι := by
    rw [card_image_of_injective _ ha, card_univ]
    simpa using hli.fintype_card_le_finrank
  obtain ⟨s, hs, hsc⟩ := Finset.exists_superset_card_eq hcard (by simpa using hl)
  refine ⟨⟨s, hsc⟩, fun g hg j => ?_⟩
  have hmem : c j ∈ Submodule.span K (Set.range (c ∘ a)) :=
    hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  have hle : Submodule.span K (Set.range (c ∘ a)) ≤ LinearMap.ker (dotProductBilin K K g) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hg _ (hs (mem_image_of_mem a (mem_univ k)))
  exact hle hmem

private def proj (F : Finset (Fin m)) (z : Prefixes m) (y : Word m) : ↥F → ℤ :=
  (Triangular.Z F (Auxiliary.digits z))ᵀ *ᵥ vector y

private theorem representation (F : Finset (Fin m)) (z : Prefixes m) (q : ℕ)
    (v : Fin m → ℤ) (hz : Auxiliary.fits q v F z) :
    (fun j => (v j : ZMod q)) = (fun j : ↥F => (v j.val : ZMod q)) ᵥ*
      ((Triangular.Z F (Auxiliary.digits z)).map (Int.castRingHom (ZMod q)))ᵀ := by
  apply Triangular.represent_mod
  intro i hi
  exact (hz i hi).trans (Triangular.sum_earlier i
    (fun j => (Auxiliary.digits z i j : ZMod q) * (v j : ZMod q))).symm

/-- A primitive annihilator with a small atom and a likely representation. -/
def rationalWitness (r p b β u : ℝ) (q : ℕ) (F : Finset (Fin m)) (x : Sample m l)
    (v : Fin m → ℤ) : Prop :=
  kills q v (mat x) ∧ atom r p b q v ≤ 3 * u / 2 ∧
    (2 * u) ^ (m - F.card) ≤ ∑ z : Prefixes m,
      if Auxiliary.fits q v F z then Auxiliary.auxWeight β z else 0

theorem rational_slice (l : ℕ) (F : Finset (Fin m)) (hml : m ≤ l)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hsum : r + p + b = 1)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hu : 0 ≤ u) (hq : q.Prime) :
    prob (l := l) r p b (fun x => ∃ v, rationalWitness r p b β u q F x v) *
      (2 * u) ^ (m - F.card) ≤
      (l.choose F.card : ℝ) * 16 ^ F.card * (3 * u / 2) ^ (l - F.card) := by
  have : Fact q.Prime := ⟨hq⟩
  have hcard : Fintype.card ↥F ≤ l := by
    refine le_trans ?_ hml
    simpa only [Fintype.card_coe, Fintype.card_fin] using card_le_univ F
  have hμ := Sparse.iid_law (α := Fin m) _ (Sparse.symbol_law hr hp hb hsum)
  obtain ⟨e, he⟩ := Splits.exists_splits ↥F l
  let test (z : Prefixes m) (g : ↥F → ZMod q) (y : Word m) : Prop :=
    g ⬝ᵥ (fun i => (proj F z y i : ZMod q)) = 0
  let good (z : Prefixes m) (a : ↥F → Word m) (g : ↥F → ZMod q) : Prop :=
    (∑ y, if test z g y then colMass r p b y else 0) ≤ 3 * u / 2 ∧ ∀ j, test z g (a j)
  let trials (z : Prefixes m) (a : ↥F → Word m) : Finset (↥F → ZMod q) :=
    if h : ∃ g, good z a g then {h.choose} else ∅
  have htrials (z : Prefixes m) (a : ↥F → Word m) (g) (hg : g ∈ trials z a) : good z a g := by
    unfold trials at hg
    split at hg
    · next h => rw [mem_singleton.mp hg]; exact h.choose_spec
    · simp at hg
  have h := Splits.fixed_size_bound (ι := ↥F) (l := l) 1 (colMass r p b)
    (Auxiliary.auxWeight β) (rationalWitness r p b β u q F)
    (fun v z => Auxiliary.fits q v F z) e he (fun _ _ _ _ _ => True)
    (fun z _ _ a => trials z a) (fun z _ _ _ g v => ∀ k, test z g (v k))
    ((2*u)^(m-F.card)) (3*u/2) 1 hμ (Auxiliary.aux_law hβ hβ' m)
    (fun x ⟨v, hv⟩ => ⟨v, hv, hv.2.2⟩) ?_ ?_ ?_ (by positivity) ?_
  · rw [Fintype.card_coe, Nat.cast_one, mul_one] at h
    exact h
  · rintro x z ⟨v, ⟨hkill, hcost, _⟩, hz⟩
    have hrep := representation F z q v hz
    let g : ↥F → ZMod q := fun i => (v i.val : ZMod q)
    have hg (y : Word m) : test z g y ↔ (q : ℤ) ∣ ∑ i, v i * vector y i :=
      (Transport.dvd_pairing_iff hrep (vector y)).symm
    obtain ⟨s, hs⟩ := spanning_positions hcard (fun j i => (proj F z (x j) i : ZMod q))
    refine ⟨s, fun _ => 0, fun _ => trivial, ?_⟩
    have hex : ∃ g, good z (fun j => x (e s (.inl j))) g := by
      refine ⟨g, le_trans (le_of_eq ?_) hcost, fun j => (hg _).mpr (hkill _)⟩
      exact Finset.sum_congr rfl fun y _ => ite_congr (propext (hg y)) (fun _ => rfl) (fun _ => rfl)
    refine ⟨hex.choose, by simp only [trials, hex, dite_eq_left, mem_singleton], fun k => ?_⟩
    refine hs _ (fun j hj => ?_) k.val
    obtain ⟨j', rfl⟩ : j ∈ Set.range (fun j => e s (.inl j)) := (he s).1 ▸ hj
    exact hex.choose_spec.2 j'
  · intro z s g j
    have h₁ : ∑ y : Word m, colMass r p b y = 1 := hμ.2
    simp [h₁]
  · intro z s g a _
    unfold trials
    split <;> simp
  · intro z s g a _ t ht
    exact ⟨fun _ => test z t, fun _ => le_trans (le_of_eq (Finset.sum_congr rfl fun y _ =>
      ite_congr rfl (fun _ => rfl) (fun _ => rfl))) (htrials z a t ht).1, fun _ h => h⟩

end FiniteMath.Boundary.Explicit
end
