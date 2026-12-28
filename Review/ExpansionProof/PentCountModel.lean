module
public import Review.ExpansionProof.PentCountDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Pent

open Module Finset Function Core
open scoped Classical


/-!
# Dimension and sign section of the model

Five entries are free. The sign section is checked on all eight Boolean
coordinates and the no-copy test uses just five explicit accepted rows.
-/

def graph : (Fin 5 → ℝ) →ₗ[ℝ] Vec where
  toFun x := ![x 0,x 1,x 2,-x 0-x 1-x 2,x 3,x 0+x 1-x 3,x 4,x 0+x 2-x 4]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem rank_model : finrank ℝ model = 5 := by
  have hi : Injective graph := by
    intro x y h
    have hg := congrArg (fun z : Vec => ![z 0,z 1,z 2,z 4,z 6]) h
    ext i
    have hh := congrFun hg i
    fin_cases i <;> exact hh
  have he : model = LinearMap.range graph := by
    apply le_antisymm
    · rintro x ⟨a,b,c⟩
      refine ⟨![x 0,x 1,x 2,x 4,x 6], ?_⟩
      ext i
      fin_cases i <;> simp [graph] <;> linarith
    · rintro _ ⟨x,rfl⟩
      rw [mem_model]
      simp [OK,graph]
  rw [he,LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]

private def bit (b : Bool) : ℤ := if b then 1 else -1

private def hit (x : Label → Bool) : Prop :=
  bit (x 0) + bit (x 1) + bit (x 2) + bit (x 3) = 0 ∧
  bit (x 4) + bit (x 5) = bit (x 0) + bit (x 1) ∧
  bit (x 6) + bit (x 7) = bit (x 0) + bit (x 2)

private instance (x : Label → Bool) : Decidable (hit x) := by unfold hit; infer_instance

private theorem iff_hit (x : Label → Bool) : x ∈ accepted model ↔ hit x := by
  have e (b : Bool) : sign b = (bit b : ℝ) := by
    cases b <;> norm_num [sign,FiniteMath.Review.ExpansionGeometry.sign,bit]
  simp only [mem_accepted,mem_model,OK,signs,comp_apply,e,hit]
  norm_cast

private abbrev Word8 := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

private def vec8 (u : Word8) : Label → Bool :=
  let (a,b,c,d,e,f,g,h) := u
  ![a,b,c,d,e,f,g,h]

set_option maxRecDepth 4096 in
private theorem count : (univ.filter (fun u : Word8 => hit (vec8 u))).card = 16 := by
  decide +kernel

theorem accepted_model : (accepted model).card = 16 := by
  let inv (x : Label → Bool) : Word8 := (x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7)
  rw [← count]
  symm
  refine card_bij (fun u _ => vec8 u) (fun u h => (iff_hit _).mpr (mem_filter.mp h).2)
    (fun u _ v _ h => ?_) ?_
  · exact congrArg inv h
  · intro x hx
    have he : vec8 (inv x) = x := by ext i; fin_cases i <;> rfl
    exact ⟨inv x,mem_filter.mpr ⟨mem_univ _,he.symm ▸ (iff_hit _).mp hx⟩,he⟩


private def tests : Fin 5 → Label → Bool := ![
  ![true,false,false,true,false,true,false,true],
  ![true,false,false,true,false,true,true,false],
  ![true,false,false,true,true,false,false,true],
  ![true,false,true,false,false,true,true,true],
  ![true,true,false,false,true,true,false,true]]

private theorem tests_hit : ∀ a, hit (tests a) := by decide +kernel

private theorem tests_separate :
    ∀ (i j : Label) (b : Bool),
      (∀ a, tests a i = Classes.orient b (tests a j)) → i = j := by
  decide +kernel

theorem separate_model {i j : Label} {b : Bool}
    (h : ∀ x ∈ accepted model, signs x i = sign b * signs x j) : i = j := by
  apply tests_separate i j b
  intro a
  apply FiniteMath.Review.ExpansionGeometry.sign_injective
  change sign (tests a i) = sign (Classes.orient b (tests a j))
  rw [Classes.sign_orient]
  exact h _ ((iff_hit _).mpr (tests_hit a))

theorem active_model (i : Label) (b : Bool) : ¬ OK (Pi.single i (sign b)) := by
  fin_cases i <;> simp [OK,sign_ne_zero]


end FiniteMath.Boundary.Pent
end
