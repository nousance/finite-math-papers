module

public import Review.ExpansionProof.Chart
public import Review.ExpansionProof.ClassWeights
public import Review.ExpansionProof.Table

@[expose] public section

/-!
# The weighted count on a fixed active set

The strict planes and all boundary planes on at least eight labels
are counted by direction classes. Sum over all ordered presentations
with the reciprocal of the number of presentations of each plane,
then group by the three class sizes and fair mass.
-/

noncomputable section
namespace FiniteMath.Boundary

open Module Finset
open scoped Classical

namespace Classes

open Expansion Expansion.Sixth

variable {s : ℕ} {V : Core.Space s}

def selected (s : ℕ) : Finset (Core.Space s) :=
  (fullPlanes s).filter (fun V => fair V ≠ 1/8 ∨ (s ≠ 6 ∧ s ≠ 7))

def eligible (s : ℕ) : Finset (Code s) := (codes s).filter fun p => decode p ∈ selected s

theorem selected_has_code (hV : V ∈ selected s) : (fiber V).Nonempty := by
  obtain ⟨hV,hx⟩ := mem_filter.mp hV
  obtain ⟨hV,ha⟩ := mem_fullPlanes.mp hV
  obtain ⟨hc,hd,hm⟩ := mem_planes.mp hV
  have h : 1/8 < fair V ∨ 7 < s := by
    rcases hm.eq_or_lt with he|he
    · have hs := six_le_support hc hd he.symm
      obtain ⟨h₆,h₇⟩ := hx.resolve_left (not_not.mpr he.symm)
      exact Or.inr (by omega)
    · exact Or.inl he
  obtain ⟨f,b,hf,he⟩ := coverage hc hd ha hm h
  exact ⟨(f,b),mem_fiber.mpr ⟨hf,he⟩⟩

def codeWeight (g : ℝ → ℝ) (p : Code s) : ℝ :=
  g (fair (decode p)) / (fiber (decode p)).card

theorem sum_codes (s : ℕ) (g : ℝ → ℝ) :
    ∑ V ∈ selected s, g (fair V) = ∑ p ∈ eligible s, codeWeight g p := by
  have hm : ∀ p ∈ eligible s, decode p ∈ selected s := fun _ hp => (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl ?_
  intro V hV
  have he : ((eligible s).filter fun p => decode p = V) = fiber V := by
    ext p
    simp only [eligible,mem_filter,fiber]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hV⟩,h.2⟩⟩
  have hc (p : Code s) (hp : p ∈ fiber V) : codeWeight g p =
      g (fair V) / (fiber V).card := by rw [codeWeight,(mem_fiber.mp hp).2]
  rw [he,sum_congr rfl hc,sum_const,nsmul_eq_mul]
  have hn : ((fiber V).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (selected_has_code hV)).ne'
  field_simp

def record (p : Code s) : Record := (shape p,fair (decode p))

theorem fair_of_shape {p : Code s} {i j k : ℕ} (h : shape p = (i,j,k)) :
    fair (decode p) = mass i j k := by
  simp only [shape,Prod.mk.injEq] at h
  rw [decode, fair_plane,h.1,h.2.1,h.2.2]

theorem record_mem (p : Code s) (hp : p ∈ eligible s) : record p ∈ records := by
  obtain ⟨hc,hs⟩ := mem_filter.mp hp
  obtain ⟨h₀,h₁⟩ := mem_codes.mp hc
  obtain ⟨hV,ha⟩ := mem_fullPlanes.mp (mem_filter.mp hs).1
  obtain ⟨-,hd,hm⟩ := mem_planes.mp hV
  have hb := support_le_sixteen hd ha hm
  rw [decode,fair_plane] at hm
  rw [record,shape,decode,fair_plane]
  exact record_of_mass (card_pos.mpr h₀) (card_pos.mpr h₁)
    ((sum_card_block p.1).le.trans hb) hm

private theorem selected_of_record {p : Code s} {i j k : ℕ} {a : ℝ}
    (hc : p ∈ codes s) (hs : shape p = (i,j,k)) (hr : ((i,j,k),a) ∈ records) :
    decode p ∈ selected s ∧ fair (decode p) = a := by
  obtain ⟨-,-,hm,hx⟩ := record_spec hr
  have he := (fair_of_shape hs).trans hm
  have hsum := shape_sum p
  rw [hs] at hsum
  change i+j+k = s at hsum
  have hd : finrank ℝ (decode p) + 2 = s := dim_plane (mem_codes.mp hc) p.2
  have ha : active (decode p) = univ := active_plane p.1 p.2
  have hl : 1/8 ≤ fair (decode p) := by rw [he]; rcases hx with h|⟨h,-⟩; exact h.le; exact h.ge
  have hlarge : 1/8 < fair (decode p) ∨ 6 < s := by
    rw [he]
    rcases hx with h|⟨-,h⟩
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hcl := closed_if_large hd ha hl hlarge
  refine ⟨mem_filter.mpr ⟨mem_fullPlanes.mpr ⟨mem_planes.mpr ⟨hcl,hd,hl⟩,ha⟩,?_⟩,he⟩
  rw [he]
  rcases hx with h|⟨-,h⟩
  · exact Or.inl h.ne'
  · exact Or.inr (by omega)

theorem codes_at_record {i j k : ℕ} {a : ℝ} (hr : ((i,j,k),a) ∈ records) :
    ((eligible s).filter fun p => record p = ((i,j,k),a)) =
      ((codes s).filter fun p => shape p = (i,j,k)) := by
  ext p
  simp only [eligible,mem_filter,record,Prod.mk.injEq]
  constructor
  · exact fun h => ⟨h.1.1,h.2.1⟩
  · rintro ⟨hc,hs⟩
    obtain ⟨h₁,h₂⟩ := selected_of_record hc hs hr
    exact ⟨⟨hc,h₁⟩,hs,h₂⟩

theorem sum_record (s : ℕ) (g : ℝ → ℝ) (r : Record) (hr : r ∈ records) :
    ∑ p ∈ (eligible s).filter (fun p => record p = r), codeWeight g p = contribution s g r := by
  obtain ⟨⟨i,j,k⟩,a⟩ := r
  rw [codes_at_record hr]
  simp only [contribution]
  split
  · rename_i hsum
    obtain ⟨hi,hj,-⟩ := record_spec hr
    have hw (p : Code s) (hp : p ∈ (codes s).filter fun p => shape p = (i,j,k)) :
        codeWeight g p = g a / (if k = 0 then 8 else 12) := by
      obtain ⟨hc,hs⟩ := mem_filter.mp hp
      have he := (selected_of_record hc hs hr).2
      rw [codeWeight,he,decode,fiber_card (mem_codes.mp hc)]
      simp only [shape,Prod.mk.injEq] at hs
      rw [hs.2.2]
      split <;> norm_num
    rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,card_shape hi hj hsum]
  · rename_i hsum
    apply sum_eq_zero
    intro p hp
    have hx := shape_sum p
    rw [(mem_filter.mp hp).2] at hx
    exact (hsum hx.symm).elim

end Classes

namespace Expansion.Sixth

open Classes

/-- One side of the five strict scales and the eight-coordinate term. -/
theorem class_sum (s : ℕ) (g : ℝ → ℝ) :
    (∑ V ∈ (fullPlanes s).filter (fun V => fair V ≠ 1/8 ∨ (s ≠ 6 ∧ s ≠ 7)), g (fair V)) =
      classWeight s g := by
  change (∑ V ∈ selected s, g (fair V)) = _
  rw [sum_codes,← sum_fiberwise_of_maps_to record_mem,← sum_contribution]
  exact sum_congr rfl (sum_record s g)

end Expansion.Sixth

end FiniteMath.Boundary
end
