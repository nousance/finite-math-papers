module
public import Review.ExpansionProof.PentCountSymmetry

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Pent

open Module Finset Function Core
open scoped Classical


/-! # Counting distinct signed placements by the fibers of the normal form -/

private theorem cancel_back (c d : Code) : thenCode (thenCode c (back d)) d = c := by
  apply code_ext
  · intro i; simp
  · intro i; simp [← mul_assoc]

private theorem cancel_then (c d : Code) : thenCode (thenCode c d) (back d) = c := by
  apply code_ext
  · intro i; simp
  · intro i; simp [← mul_assoc]

theorem fiber_card (c : Code) : (univ.filter fun d => decode d = decode c).card = 64 := by
  let f := fun u => thenCode (symmetry u) c
  have hf : Injective f := by
    intro u v h
    apply symmetry_inj
    simpa only [f,cancel_then] using congrArg (fun d => thenCode d (back c)) h
  have he : (univ.filter fun d => decode d = decode c) = univ.image f := by
    ext d
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      obtain ⟨u,hu⟩ := symmetry_surj (stable_relative.mpr h)
      exact ⟨u,by rw [show f u = thenCode (symmetry u) c from rfl,hu,cancel_back]⟩
    · rintro ⟨u,rfl⟩
      exact (symmetry_stable u).keep c
  rw [he,card_image_of_injective _ hf,card_univ]
  simp [Bits]

private theorem uniform_image {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (n : ℕ)
    (hf : ∀ a, (univ.filter fun b => f b = f a).card = n) :
    Fintype.card α = (univ.image f).card * n := by
  have hu : Set.MapsTo f (univ : Finset α) (univ.image f) :=
    fun c hc => mem_image_of_mem _ hc
  have h := card_eq_sum_card_fiberwise hu
  rw [sum_congr (s₂ := univ.image f) rfl (g := fun _ => n) ?_,sum_const,
    smul_eq_mul,card_univ] at h
  · exact h
  · intro V hV
    obtain ⟨c,-,rfl⟩ := mem_image.mp hV
    exact hf c

theorem orbit_card : (univ.image decode).card = 161280 := by
  have h := uniform_image decode 64 fiber_card
  have hc : Fintype.card Code = 10321920 := by
    rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    decide
  omega

end FiniteMath.Boundary.Pent
end
