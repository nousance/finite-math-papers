module
public import Review.ExpansionProof.LinkRankWallDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Module Expansion Core
open scoped Classical Matrix

/-! # Every five-class facet admits a normalized four-term equation

The majority condition makes a pivot equation ternary. An accepted word
balances its positive and negative terms. Two terms would identify a pair
of coordinate classes, leaving four as the only possible support size.
-/

private theorem sum_on_support (f : Form 5) (x : Fin 5 → ℝ) :
    ∑ i ∈ support f, x i * coeff f i = f x := by
  rw [form_sum]
  apply sum_subset (subset_univ _)
  intro i _ hi
  have : coeff f i = 0 := not_not.mp (mt mem_support.mpr hi)
  exact mul_eq_zero_of_right _ this

private theorem balanced_support {f : Form 5} (ht : ∀ i, ternary (coeff f i))
    {x : Fin 5 → Bool} (hx : f (signs x) = 0) :
    ∃ n : ℕ, 2 * n = (support f).card := by
  let good := fun i => signs x i * coeff f i = 1
  have h (i) (hi : i ∈ support f) :
      signs x i * coeff f i = 2 * (if good i then 1 else 0) - 1 := by
    have hs : signs x i = 1 ∨ signs x i = -1 := sign_cases (x i)
    rcases hs with hs|hs <;> rcases (ht i).resolve_left (mem_support.mp hi) with hc|hc <;>
      norm_num [good, hs, hc]
  have he := sum_on_support f (signs x)
  rw [hx, sum_congr rfl h] at he
  simp only [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one] at he
  refine ⟨((support f).filter good).card, ?_⟩
  exact_mod_cast sub_eq_zero.mp he

private theorem copy_of_two {f : Form 5} (ht : ∀ i, ternary (coeff f i))
    {V : Space 5} (hv : ∀ x ∈ V, f x = 0) (hs : (support f).card = 2) :
    ∃ i j, i ≠ j ∧ CopyAt V i j := by
  obtain ⟨i, j, hij, hs⟩ := card_eq_two.mp hs
  have hi := (ht i).resolve_left (mem_support.mp (by simp [hs]))
  have hj := (ht j).resolve_left (mem_support.mp (by simp [hs]))
  have he (x) (hx : x ∈ V) : x i * coeff f i + x j * coeff f j = 0 := by
    have he := sum_on_support f x
    rwa [hv x hx, hs, sum_pair hij] at he
  refine ⟨i, j, hij, decide (coeff f i ≠ coeff f j), fun x hx => ?_⟩
  have h := he x hx
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    norm_num [hi, hj, sign, Review.ExpansionGeometry.sign] at h ⊢ <;> linarith

private theorem facet_form {V : Space 5} (hv : V ∈ facets) :
    ∃ f : Form 5, (∀ i, ternary (coeff f i)) ∧
      (∀ x ∈ V, f x = 0) ∧ (support f).card = 4 := by
  obtain ⟨_, hd, hr, ha⟩ := mem_facets.mp hv
  obtain ⟨P⟩ : Nonempty (Chart V 4) := by rw [← hd]; exact exists_chart V
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.pivots.card by rw [P.card_pivots]; decide)
  let f := P.equation p
  have ht : ∀ i, ternary (coeff f i) :=
    P.ternary_equation hp (P.ternary_of_strict (by omega) p)
  have hz (x) (hx : x ∈ V) : f x = 0 := by
    have he : (x ∘ P.idx) = P.read ⟨x,hx⟩ := funext fun j => (P.read_apply ⟨x,hx⟩ j).symm
    rw [show f = P.equation p from rfl, P.equation_apply, he, P.form_apply,
      LinearEquiv.symm_apply_apply, sub_self]
  refine ⟨f, ht, hz, ?_⟩
  have hpos : 0 < (support f).card := by
    apply card_pos.mpr
    exact ⟨p, mem_support.mpr (by simp [f, P.coeff_equation_pivot _ hp])⟩
  have hle : (support f).card ≤ 5 := by simpa using card_le_univ (support f)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (accepted V).card by omega)
  obtain ⟨n, hn⟩ := balanced_support ht (hz _ (mem_accepted.mp hx))
  have hne : (support f).card ≠ 2 := by
    intro h
    obtain ⟨i, j, hij, hc⟩ := copy_of_two ht hz h
    have hinj : Set.InjOn (Lift.classRep V) ↑(univ : Finset (Fin 5)) :=
      card_image_iff.mp (by rw [card_fin]; exact hr)
    exact hij (hinj (mem_univ _) (mem_univ _) ((Lift.copy_iff_rep V i j).mp hc))
  omega

private theorem first_nonzero {f : Form 5} (hs : (support f).card = 4) :
    ∃ i ∈ support f, i = 0 ∨ (i = 1 ∧ coeff f 0 = 0) := by
  by_cases h0 : coeff f 0 = 0
  · refine ⟨1, ?_, Or.inr ⟨rfl, h0⟩⟩
    by_contra h1
    have h : ({0, 1} : Finset (Fin 5)) ⊆ (support f)ᶜ := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_compl.mpr (by simp [mem_support, h0]), mem_compl.mpr h1⟩
    have := card_le_card h
    rw [card_compl, Fintype.card_fin, hs, card_pair (by decide : (0 : Fin 5) ≠ 1)] at this
    omega
  exact ⟨0, mem_support.mpr h0, Or.inl rfl⟩

private theorem encode {u c : ℝ} (hu : u = 1 ∨ u = -1) (hc : ternary c) :
    ∃ a : Fin 3, wallSign a = u * c ∧ (a = 0 ↔ c = 0) ∧ (a = 1 ↔ c = u) := by
  refine ⟨if c = 0 then 0 else if c = u then 1 else 2, ?_⟩
  rcases hu with rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> norm_num [wallSign]

/-- A five-class facet is cut out by a normalized balanced equation. -/
theorem facet_wall {V : Core.Space 5} (hv : V ∈ facets) : ∃ z ∈ codes, wall z = V := by
  obtain ⟨f, ht, hz, hs⟩ := facet_form hv
  obtain ⟨p, hp, hfirst⟩ := first_nonzero hs
  have hu := (ht p).resolve_left (mem_support.mp hp)
  choose z hsign hzero hone using fun i => encode hu (ht i)
  have hp1 : z p = 1 := (hone p).mpr rfl
  refine ⟨z, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
  · simpa only [ne_eq, hzero, support] using hs
  · rcases hfirst with rfl|⟨rfl, h0⟩
    · exact Or.inl hp1
    · exact Or.inr ⟨(hzero 0).mpr h0, hp1⟩
  have hle : V ≤ wall z := by
    intro x hx
    rw [mem_wall]
    calc
      _ = coeff f p * f x := by
        rw [form_sum, mul_sum]
        exact sum_congr rfl fun i _ => by rw [hsign, mul_assoc, mul_comm (coeff f i)]; rfl
      _ = 0 := by rw [hz x hx, mul_zero]
  have hproper : wall z ≠ ⊤ := by
    intro h
    have ht : Pi.single p (1 : ℝ) ∈ wall z := by rw [h]; trivial
    rw [mem_wall] at ht
    simp [Pi.single_apply, hp1, wallSign] at ht
  apply (Submodule.eq_of_le_of_finrank_le hle _).symm
  have hlt := Submodule.finrank_lt hproper
  rw [finrank_pi, Fintype.card_fin] at hlt
  rw [(mem_facets.mp hv).2.1]
  omega

end FiniteMath.Boundary.Links.Fiber
end
