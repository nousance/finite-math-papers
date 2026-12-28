module

public import Review.ExpansionProof.Class
public import Review.ExpansionProof.LiftDefs
public import Review.ExpansionProof.HexadGain

@[expose] public section

/-!
# Eight labels and six free inputs

Each boundary plane on eight active labels already has no copies.
This identifies the corresponding row of the reduced core table with
the boundary part of the labelled count in codimension two.
-/

noncomputable section
namespace FiniteMath.Boundary

open Finset Module Function
open scoped Classical

namespace Classes

open Core Expansion Expansion.Sixth

variable {s : ℕ} {f : Fin s → Fin 3} {b : Fin s → Bool}

/-- The three equal signed sums, in any order. -/
def Equal224 (V : Space s) : Prop :=
  ∃ f b, EighthRow (block f 0).card (block f 1).card (block f 2).card ∧ plane f b = V

private theorem large_blocks
    (h : EighthRow (block f 0).card (block f 1).card (block f 2).card) (d : Fin 3) :
    1 < (block f d).card := by
  unfold EighthRow at h
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> decide
  rcases hd with rfl|rfl|rfl <;> omega

/-- A signed transversal through i has all three sums equal to one.
It separates i from any other label in the same class. -/
private theorem transversal (hf : ∀ d, (block f d).Nonempty) (b : Fin s → Bool) (i : Fin s) :
    ∃ x ∈ plane f b, x i ≠ 0 ∧ ∀ j, j ≠ i → f j = f i → x j = 0 := by
  have hex (d : Fin 3) : ∃ l, f l = d ∧ (d = f i → l = i) := by
    by_cases hd : d = f i
    · exact ⟨i,hd.symm,fun _ => rfl⟩
    obtain ⟨l,hl⟩ := hf d
    exact ⟨l,mem_block.mp hl,fun h => (hd h).elim⟩
  choose t ht ht' using hex
  let x := fun j => if j = t (f j) then Core.sign (b j) else 0
  have he (d) : total f b d x = 1 := by
    rw [total,sum_eq_single (t d)]
    · simp [x,ht]
    · intro l hl hn
      simp [x,mem_block.mp hl,hn]
    · exact fun hn => (hn (mem_block.mpr (ht d))).elim
  refine ⟨x,mem_plane.mpr (by simp [he]),by simp [x,ht' _ rfl],?_⟩
  intro j hj heq
  simp [x,heq,ht' _ rfl,hj]

theorem reduced_of_large_blocks (hf : ∀ d, 1 < (block f d).card) (b : Fin s → Bool) :
    Reduced (plane f b) := by
  refine ⟨fun i => by rw [active_plane]; exact mem_univ _,?_⟩
  rintro i j ⟨o,ho⟩
  by_contra hij
  by_cases he : f j = f i
  · obtain ⟨x,hx,hi,hj⟩ := transversal (f := f) (fun d => card_pos.mp (by have := hf d; omega)) b i
    exact hi (by rw [ho x hx,hj j (Ne.symm hij) he,mul_zero])
  obtain ⟨l,hl,hli⟩ := exists_mem_ne (hf (f i)) i
  rw [mem_block] at hl
  have hjl : j ≠ l := fun h => he (h.symm ▸ hl)
  let x : Fin s → ℝ := Pi.single i (Core.sign (b i)) - Pi.single l (Core.sign (b l))
  have hx : x ∈ plane f b := by simp [x,total_sub,total_single,hl]
  have hc := ho x hx
  simp [x,Ne.symm hij,hjl,hli.symm] at hc

theorem equal224_iff {V : Space 8} :
    Equal224 V ↔ V ∈ fullPlanes 8 ∧ fair V = 1/8 := by
  constructor
  · rintro ⟨f,b,hf,rfl⟩
    have h := large_blocks hf
    have hp : present f := ⟨card_pos.mp (by have := h 0; omega),card_pos.mp (by have := h 1; omega)⟩
    have hm : fair (plane f b) = 1/8 := by
      rw [fair_plane]
      exact (mass_eighth_iff (card_pos.mpr hp.1) (card_pos.mpr hp.2)
        (by rw [sum_card_block]; decide)).mpr hf
    have hd := dim_plane hp b
    have ha := active_plane f b
    have hc := closed_if_large hd ha hm.ge (Or.inr (by decide))
    exact ⟨mem_fullPlanes.mpr ⟨mem_planes.mpr ⟨hc,hd,hm.ge⟩,ha⟩,hm⟩
  · rintro ⟨hV,hm⟩
    obtain ⟨hV,ha⟩ := mem_fullPlanes.mp hV
    obtain ⟨hc,hd,-⟩ := mem_planes.mp hV
    obtain ⟨f,b,hf,rfl⟩ := coverage hc hd ha hm.ge (Or.inr (by decide))
    rw [fair_plane] at hm
    exact ⟨f,b,(mass_eighth_iff (card_pos.mpr hf.1) (card_pos.mpr hf.2)
      (by rw [sum_card_block]; decide)).mp hm,rfl⟩

theorem Equal224.reduced {V : Space s} (h : Equal224 V) : Reduced V := by
  obtain ⟨f,b,hf,rfl⟩ := h
  exact reduced_of_large_blocks (large_blocks hf) b

end Classes

namespace Expansion.Lift

open Core Classes Sixth

theorem mem_cores_eight {V : Space 8} : V ∈ cores 8 2 ↔ Equal224 V := by
  rw [mem_cores]
  constructor
  · rintro ⟨hr,hd,hs,hc⟩
    have hm : fair V = 1/8 := by
      rw [show finrank ℝ V = 6 by omega] at hc
      rw [fair,show (accepted V).card = 32 by norm_num at hc; omega]
      norm_num
    exact equal224_iff.mpr ⟨mem_fullPlanes.mpr ⟨mem_planes.mpr
      ⟨closed_sign.mpr hs,hd,hm.ge⟩,eq_univ_of_forall hr.1⟩,hm⟩
  · intro h
    obtain ⟨hV,hm⟩ := equal224_iff.mp h
    obtain ⟨hs,hd,-⟩ := mem_planes.mp (mem_fullPlanes.mp hV).1
    refine ⟨h.reduced,hd,closed_sign.mp hs,?_⟩
    rw [fair,div_eq_div_iff (by positivity) (by norm_num)] at hm
    norm_cast at hm
    rw [show finrank ℝ V = 6 by omega]
    norm_num at hm ⊢
    omega

theorem card_cores_eight : (cores 8 2).card = 26880 := by
  have he : cores 8 2 = (fullPlanes 8).filter (fun V => fair V = 1/8) := by
    ext V
    rw [mem_cores_eight,equal224_iff,mem_filter]
  have h := class_sum 8 (fun a => if a = 1/8 then 1 else 0)
  norm_num [classWeight] at h
  rw [he]
  exact_mod_cast h

end Expansion.Lift

end FiniteMath.Boundary
end
