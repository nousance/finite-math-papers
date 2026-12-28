module
public import Review.ExpansionProof.PentCountModel

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Pent

open Module Finset Function Core
open scoped Classical


/-!
# Every signed placement is an active, sign-spanned, reduced core

If the accepted signs failed to span, the equality case of the pivot
bound would force a signed copy on the sign section itself.
-/

open Expansion

def act (c : Code) (y : Label → Bool) : Label → Bool :=
  fun i => Classes.orient (c.2 (c.1.symm i)) (y (c.1.symm i))

theorem signs_act (c : Code) (y : Label → Bool) : signs (act c y) = put c (signs y) := by
  ext i
  exact Classes.sign_orient _ _

private theorem inj_act (c : Code) : Injective (act c) := by
  intro x y h
  have he := congrArg signs h
  rw [signs_act,signs_act] at he
  exact funext fun i => FiniteMath.Review.ExpansionGeometry.sign_injective
    (congrFun ((put c).injective he) i)

theorem accepted_decode (c : Code) : (accepted (decode c)).card = 16 := by
  have he : (accepted model).image (act c) = accepted (decode c) := by
    ext x
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_bijective.mp (inj_act c)).surjective x
    rw [mem_accepted,signs_act,put_mem,← mem_model,← mem_accepted]
    constructor
    · intro h
      obtain ⟨w,hw,he⟩ := mem_image.mp h
      exact inj_act c he ▸ hw
    · exact mem_image_of_mem _
  rw [← he,card_image_of_injective _ (inj_act c),accepted_model]

theorem separate_decode (c : Code) {i j : Label} {b : Bool}
    (h : ∀ x ∈ accepted (decode c), signs x i = sign b * signs x j) : i = j := by
  obtain ⟨k,rfl⟩ := c.1.surjective i
  obtain ⟨l,rfl⟩ := c.1.surjective j
  apply congrArg c.1
  apply separate_model (b := Classes.orient (c.2 k) (Classes.orient b (c.2 l)))
  intro x hx
  have he := h (act c x) (by rw [mem_accepted,signs_act,put_mem]; exact mem_accepted.mp hx)
  rw [signs_act,put_at,put_at] at he
  rw [Classes.sign_orient,Classes.sign_orient,mul_assoc,mul_assoc,← he,
    ← mul_assoc,sign_mul_self,one_mul]

theorem reduced_decode (c : Code) : Reduced (decode c) := by
  constructor
  · intro i
    obtain ⟨j,rfl⟩ := c.1.surjective i
    rw [mem_active,mem_decode]
    have he : (put c).symm (Pi.single (c.1 j) 1) = Pi.single j (sign (c.2 j)) := by
      ext k
      by_cases h : k = j
      · subst k; simp
      · simp [h]
    rw [he]
    exact active_model _ _
  · rintro i j ⟨b,h⟩
    exact separate_decode c (b := b) fun x hx => h _ (mem_accepted.mp hx)

theorem decode_mem (c : Code) : decode c ∈ Lift.cores 8 3 := by
  have hd : finrank ℝ (decode c) = 5 := (rank_decode c).trans rank_model
  have hc : 2 * (accepted (decode c)).card = 2 ^ finrank ℝ (decode c) := by
    rw [hd,accepted_decode]; decide
  refine Lift.mem_cores.mpr ⟨reduced_decode c, by rw [hd], ?_, hc⟩
  by_contra hn
  obtain ⟨k,C,hk,_,_,he,_⟩ := half_copy hc hn
  have hi (i : Label) : i = C.rep (C.block i) := by
    apply separate_decode c (b := C.orient i)
    intro y hy
    rw [← he,mem_accepted,C.mem_iff] at hy
    exact hy i
  have hinj : Injective C.block := by
    intro i j hij
    exact (hi i).trans ((congrArg C.rep hij).trans (hi j).symm)
  have hl := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin,Fintype.card_fin] at hl
  rw [hd] at hk
  omega

end FiniteMath.Boundary.Pent
end
