module

public import Review.CubeSectionRateProof.Points
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section
/-! # Marked bits and classes of control settings -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

variable {s h r n : ℕ}

namespace Core

/-- The space of affine functions of the chosen shifts. -/
def Wu (D : Core s h r n) : Submodule ℚ (Fn h) := Submodule.span ℚ (insert 1 (Set.range D.u))

lemma finrank_Wu (D : Core s h r n) : finrank ℚ D.Wu ≤ r + 1 := by
  unfold Wu
  have h1 : (insert 1 (Set.range D.u) : Set (Fn h)) = Set.range fun o : Option (Fin r) =>
      match o with | none => (1 : Fn h) | some i => D.u i := by
    ext f
    simp only [Set.mem_insert_iff, Set.mem_range, Option.exists]
    exact or_congr ⟨fun h => h.symm, fun h => h.symm⟩ Iff.rfl
  rw [h1]
  exact (finrank_range_le_card _).trans (by simp)

/-- The exterior bits forced at `x`. -/
def forced (D : Core s h r n) (x : Finset (Fin h)) : Finset (Fin n) :=
  univ.filter fun e => ∃ f ∈ D.Sh e, f x ≠ 0

/-- Shifts that vanish wherever at most `q` bits are forced. -/
def U (D : Core s h r n) (q : ℕ) : Set (Fn h) :=
  {f | (∃ e, f ∈ D.Sh e) ∧ ∀ x ∈ D.F, #(D.forced x) ≤ q → f x = 0}

lemma U_mono (D : Core s h r n) {q Q : ℕ} (hq : q ≤ Q) : D.U Q ⊆ D.U q :=
  fun _ hf => ⟨hf.1, fun x hx hx' => hf.2 x hx (hx'.trans hq)⟩

lemma U_sub (D : Core s h r n) (q : ℕ) : D.U q ⊆ D.Wu := by
  rintro f ⟨⟨e, he⟩, _⟩; exact D.hSh e f he

/-- The dimension that measures scale `q`. -/
def dimU (D : Core s h r n) (q : ℕ) : ℕ := finrank ℚ (Submodule.span ℚ (D.U q))

lemma dimU_le (D : Core s h r n) (q : ℕ) : D.dimU q ≤ r + 1 :=
  (Submodule.finrank_mono (Submodule.span_le.mpr (D.U_sub q))).trans D.finrank_Wu

lemma dimU_mono (D : Core s h r n) {q Q : ℕ} (hq : q ≤ Q) : D.dimU Q ≤ D.dimU q :=
  Submodule.finrank_mono (Submodule.span_mono (D.U_mono hq))

/-- The retained settings. -/
def FQ (D : Core s h r n) (Q : ℕ) : Finset (Finset (Fin h)) :=
  D.F.filter fun x => ∀ f ∈ D.U Q, f x = 0

/-- Their contribution. -/
def aQ (D : Core s h r n) (Q : ℕ) : ℕ := ∑ x ∈ D.FQ Q, #(D.fibre x)

lemma fibre_le (D : Core s h r n) {x : Finset (Fin h)} (hx : x ∈ D.F) :
    #(D.fibre x) * 2^#(D.forced x) ≤ 2^n := by
  have h1 : #(D.fibre x) ≤ #((D.forced x)ᶜ).powerset := by
    refine card_le_card_of_injOn (fun y => y \ D.forced x) ?_ ?_
    · intro y _
      refine mem_powerset.mpr fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
    · intro y hy z hz hyz
      dsimp only at hyz
      replace hy := (mem_filter.mp hy).2.1
      replace hz := (mem_filter.mp hz).2.1
      ext e
      by_cases he : e ∈ D.forced x
      · by_cases hyz' : (e ∈ y ↔ e ∈ z)
        · exact hyz'
        · exfalso
          obtain ⟨f, hf, hfx⟩ := (mem_filter.mp he).2
          have h2 := hy e f hf
          have h3 := hz e f hf
          rcases D.hSh1 e f hf x hx with h4 | h4 | h4
          · exact hfx h4
          · exact hyz' (iff_of_false (h2.1 h4) (h3.1 h4))
          · exact hyz' (iff_of_true (h2.2 h4) (h3.2 h4))
      · have := congrArg (e ∈ ·) hyz
        simpa [he] using this
  calc _ ≤ #((D.forced x)ᶜ).powerset * 2^#(D.forced x) := Nat.mul_le_mul_right _ h1
    _ = 2^(#(D.forced x)ᶜ + #(D.forced x)) := by rw [card_powerset, pow_add]
    _ = 2^n := by rw [card_compl_add_card]; simp

/-- The omitted settings contribute little. -/
lemma aQ_near (D : Core s h r n) (Q : ℕ) :
    D.aQ Q ≤ D.count ∧ (D.count - D.aQ Q) * 2^Q ≤ 2^(h+n) := by
  have h0 : D.count = D.aQ Q + ∑ x ∈ D.F.filter (fun x => ¬ ∀ f ∈ D.U Q, f x = 0), #(D.fibre x) := by
    unfold count aQ FQ
    rw [sum_filter_add_sum_filter_not]
  refine ⟨by omega, ?_⟩
  rw [h0, Nat.add_sub_cancel_left, sum_mul]
  have h1 : ∀ x ∈ D.F.filter (fun x => ¬ ∀ f ∈ D.U Q, f x = 0), #(D.fibre x) * 2^Q ≤ 2^n := by
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    have h2 : Q ≤ #(D.forced x) := by
      by_contra hlt
      exact hx' fun f hf => hf.2 x hx (by omega)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h2)).trans (D.fibre_le hx)
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [smul_eq_mul, pow_add]
  refine Nat.mul_le_mul_right _ ((card_le_univ _).trans ?_)
  simp

/-- Marked bits, and classes on which the unmarked bits do not change. -/
lemma anatomy (D : Core s h r n) {q Q Δ : ℕ} (hq : q ≤ Q) (hΔ : D.dimU q ≤ D.dimU Q + Δ) :
    ∃ (Mk : Finset (Fin n)) (φ : Fin Δ → Fn h), #Mk ≤ (r+1)*q ∧
      (∀ i, φ i ∈ D.Wu ∧ ∀ x ∈ D.F, Tri (φ i x)) ∧
      ∀ e ∉ Mk, ∀ f ∈ D.Sh e, ∀ x ∈ D.FQ Q, ∀ y ∈ D.FQ Q, (∀ i, φ i x = φ i y) → f x = f y := by
  -- marked bits
  obtain ⟨Mk, hMk, hMkU⟩ : ∃ Mk : Finset (Fin n), #Mk ≤ (r+1)*q ∧ ∀ e ∉ Mk, ∀ f ∈ D.Sh e, f ∈ D.U q := by
    let S := D.F.filter fun x => #(D.forced x) ≤ q
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hdet⟩ := exists_points D.Wu S hS D.finrank_Wu
      refine ⟨univ.biUnion fun i => D.forced (p i), ?_, ?_⟩
      · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ q fun i _ => ?_).trans ?_)
        · exact (mem_filter.mp (hp i)).2
        · simp
      · intro e he f hf
        refine ⟨⟨e, hf⟩, fun x hx hx' => hdet f (D.hSh e f hf) (fun i => ?_) x
          (mem_filter.mpr ⟨hx, hx'⟩)⟩
        by_contra h0
        exact he (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, f, hf, h0⟩⟩)
    · refine ⟨∅, by simp, fun e _ f hf => ⟨⟨e, hf⟩, fun x hx hx' => ?_⟩⟩
      exact absurd ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩ hS
  -- a basis from the smaller space extended to the larger one
  obtain ⟨B, hB, hBsp, hBli⟩ := exists_linearIndependent ℚ (D.U Q)
  obtain ⟨B', hBB', hB'U, hU, hB'li⟩ : ∃ B' : Set (Fn h), B ⊆ B' ∧ B' ⊆ D.U q ∧
      D.U q ⊆ Submodule.span ℚ B' ∧ LinearIndependent ℚ ((↑) : B' → Fn h) := by
    obtain ⟨B', h1, h2, h3, h4⟩ := exists_linearIndepOn_id_extension hBli (hB.trans (D.U_mono hq))
    exact ⟨B', h2, h1, h3, h4⟩
  have hfin' : B'.Finite := by
    have := hB'li.finite
    exact B'.toFinite
  have hc1 : B'.ncard = D.dimU q := by
    have h1 := hfin'.fintype
    have h2 := finrank_span_eq_card hB'li
    rw [Subtype.range_coe] at h2
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h2
    rw [← h2]
    exact le_antisymm (Submodule.finrank_mono (Submodule.span_mono hB'U))
      (Submodule.finrank_mono (Submodule.span_le.mpr hU))
  have hc2 : B.ncard = D.dimU Q := by
    have h1 := (hfin'.subset hBB').fintype
    have h2 := finrank_span_eq_card hBli
    rw [Subtype.range_coe] at h2
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hBsp] at h2
    exact h2.symm
  obtain ⟨φ, hφ, hφE⟩ := list_set (hfin'.subset (Set.sdiff_subset (s := B') (t := B)))
    (N := Δ) (by
      rw [Set.ncard_sdiff hBB' (hfin'.subset hBB')]; omega)
  refine ⟨Mk, φ, hMk, fun i => ?_, ?_⟩
  · rcases hφ i with h0 | h0
    · rw [h0]
      exact ⟨zero_mem _, fun x _ => Or.inl rfl⟩
    · have h1 := hB'U h0.1
      exact ⟨D.U_sub q h1, fun x hx => D.hSh1 _ _ h1.1.choose_spec x hx⟩
  · intro e he f hf x hx y hy hxy
    have h1 := hU (hMkU e he f hf)
    clear hf
    induction h1 using Submodule.span_induction with
    | mem b hb =>
      by_cases hbB : b ∈ B
      · rw [(mem_filter.mp hx).2 b (hB hbB), (mem_filter.mp hy).2 b (hB hbB)]
      · obtain ⟨i, rfl⟩ := hφE ⟨hb, hbB⟩
        exact hxy i
    | zero => rfl
    | add a b _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, ha, hb]
    | smul c a _ ha => rw [Pi.smul_apply, Pi.smul_apply, ha]

end Core
end CubeRate
