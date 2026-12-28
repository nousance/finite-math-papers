module

public import Review.SymmRectProof.Group
public import Review.SymmCountRectangleProof.Finsets

@[expose] public section

/-! # Truncation of large denominators -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRect
open FiniteMath.SymmCount Finset Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {s : ℕ}

/-- `x^T U⁻¹ y`. -/
def form (U : Matrix (Fin s) (Fin s) ℤ) (x y : Fin s → ℤ) : ℚ := (fun i => (x i : ℚ)) ⬝ᵥ sol U y

theorem form_add (U : Matrix (Fin s) (Fin s) ℤ) (x y z : Fin s → ℤ) :
    form U x (y+z) = form U x y + form U x z := by
  unfold form; rw [sol_add, dotProduct_add]

def formHom (U : Matrix (Fin s) (Fin s) ℤ) (x : Fin s → ℤ) : (Fin s → ℤ) →+ ℚ :=
  AddMonoidHom.mk' (form U x) (form_add U x)

theorem form_good (U : Matrix (Fin s) (Fin s) ℤ) (x y : Fin s → ℤ) (h : y ∈ good p U) :
    form U x y ∈ loc p :=
  (loc p).sum_mem fun i _ => (loc p).mul_mem (int_loc _) (h i)

/-- The test of `x` on the quotient. -/
def test (p : ℕ) [Fact p.Prime] (U : Matrix (Fin s) (Fin s) ℤ) (x : Fin s → ℤ) :
    ((Fin s → ℤ) ⧸ good p U) →+ (ℚ ⧸ (loc p).toAddSubgroup) :=
  QuotientAddGroup.map _ _ (formHom U x) (fun y hy => form_good U x y hy)

theorem truncate_core {X Y : Type} [Fintype X] [Fintype Y] (f : X → Fin s → ℤ) (g : Y → Fin s → ℤ)
    (U : Matrix (Fin s) (Fin s) ℤ) (hU : U.det ≠ 0) (c : ℤ) (v : ℕ) (n : ℤ) (hn : ¬ (p:ℤ) ∣ n)
    (hv : U.det = p^v * n) (l : ℕ) (hl : 0 < l) (E : Finset (X × Y)) (S : Finset X) (T : Finset Y)
    (hS : S.Nonempty) (hT : T.Nonempty) (hE : ∀ q ∈ E, form U (f q.1) (g q.2) = c) (a ε : ℝ)
    (hε : 0 < ε) (ha : ε < a/3) (h : Dense E a S T) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, ε * (a-ε)^⌈2*(v/l : ℕ)/ε⌉₊ / 2 * S.card ≤ S'.card ∧
      (a-2*ε) * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', Local p (p^l * (form U (f x) (g y) - c))) ∧
      Dense E (a-2*ε) S' T' := by
  obtain ⟨hfin, hk, hcard⟩ := good_quotient (p := p) U hU v n hn hv
  let V := (Fin s → ℤ) ⧸ good p U
  obtain ⟨t, ht, htc⟩ := multiples_generators (p := p) V v l hcard v hk
  have hr : t.card ≤ v / l := by
    rw [Nat.le_div_iff_mul_le hl]; exact (Nat.mul_le_mul_left _ (Nat.le_succ l)).trans htc
  let A := (nsmulAddMonoidHom (p^l) : V →+ V).range
  let w : T → A := fun y => ⟨p^l • (QuotientAddGroup.mk' (good p U) (g y.1)), _, rfl⟩
  let φ : S → A →+ (ℚ ⧸ (loc p).toAddSubgroup) := fun x => (test p U (f x.1)).comp A.subtype
  have hφ : ∀ (x : S) (y : T), φ x (w y) = 0 ↔ Local p (p^l * form U (f x.1) (g y.1)) := by
    intro x y
    have : φ x (w y) = QuotientAddGroup.mk' (loc p).toAddSubgroup (p^l * form U (f x.1) (g y.1)) := by
      change test p U (f x.1) (p^l • (QuotientAddGroup.mk' (good p U) (g y.1))) = _
      rw [← map_nsmul]
      change QuotientAddGroup.mk' _ (formHom U (f x.1) (p^l • g y.1)) = _
      rw [map_nsmul]
      congr 1
      rw [nsmul_eq_mul]; push_cast; rfl
    rw [this]
    exact QuotientAddGroup.eq_zero_iff _
  have key := group_sample (p := p) (X := S) (Y := T) v (fun x : A => Subtype.ext (hk x.1)) t ht
    (v/l) hr w φ (univ.filter fun q : S × T => (q.1.1, q.2.1) ∈ E) (fun q hq => by
      rw [hφ, hE _ (mem_filter.1 hq).2]
      have := int_loc (p := p) (p^l * c); push_cast at this; exact this) a ε hε ha
    (by simpa using hS.card_pos) (by simpa using hT.card_pos) (by
      rw [marks_top, Fintype.card_coe, Fintype.card_coe]; exact h)
  obtain ⟨S', hS', T', hT', h1, h2, h3, h4⟩ := transfer E S T
    (fun x y => Local p (p^l * form U (f x) (g y))) (ε * (a-ε)^⌈2*(v/l : ℕ)/ε⌉₊ / 2) (a-2*ε) (a-2*ε) (by
      obtain ⟨S₁, T₁, h1, h2, h3, h4⟩ := key
      exact ⟨S₁, T₁, h1, h2, fun x hx y hy => (hφ x y).1 (h3 x hx y hy), by convert h4⟩)
  refine ⟨S', hS', T', hT', h1, h2, fun x hx y hy => ?_, h4⟩
  rw [mul_sub]
  have := int_loc (p := p) (p^l * c); push_cast at this
  exact (loc p).sub_mem (h3 x hx y hy) this

end FiniteMath.SymmRect
