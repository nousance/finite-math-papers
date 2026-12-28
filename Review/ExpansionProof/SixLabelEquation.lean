module

public import Review.ExpansionProof.SixLabelZero

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Recover the normalized 21111 equation

Order the ordinary labels by their positions in a complete class and
absorb all chosen orientations into the signs of the equation. The
coordinate that permits the single zero is its doubled coefficient.
-/

def equationSpace (i : Fin m) (σ : Fin m → Bool) : Space m where
  carrier := {x | 2 * sign (σ i) * x i = ∑ j ∈ univ.erase i, sign (σ j) * x j}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, sum_add_distrib] at hx hy ⊢
    rw [hx,hy]
  smul_mem' := by
    intro a x hx
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [mul_left_comm, hx, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem equation_rank_lt (i : Fin m) (σ : Fin m → Bool) :
    finrank ℝ (equationSpace i σ) < m := by
  have hn : equationSpace i σ ≠ ⊤ := by
    intro he
    have hx : Pi.single i (1:ℝ) ∈ equationSpace i σ := by rw [he]; exact Submodule.mem_top
    change 2 * sign (σ i) * (Pi.single i (1:ℝ) : Fin m → ℝ) i =
      ∑ j ∈ univ.erase i, sign (σ j) * (Pi.single i (1:ℝ) : Fin m → ℝ) j at hx
    rw [Pi.single_eq_same, mul_one, sum_eq_zero] at hx
    · exact mul_ne_zero (by norm_num) (sign_ne_zero _) hx
    · intro j hj
      rw [Pi.single_eq_of_ne (mem_erase.mp hj).1, mul_zero]
  simpa only [finrank_pi, Fintype.card_fin] using Submodule.finrank_lt hn

theorem sum_ordinary {A : Rows m} {b : Bool} {i : Fin m}
    (hb : ∀ k, (b,k) ∈ rays A) (hi : SoleOpposite A b i) (ha : Injective (ray A))
    (f : Index → ℝ) :
    (∑ j ∈ univ.erase i, f (ray A j).2) = ∑ k, f k := by
  apply sum_bij (fun j _ => (ray A j).2) (fun _ _ => mem_univ _)
  · intro j hj l hl he
    exact ha (Prod.ext ((hi.2 j (mem_erase.mp hj).1).trans
      (hi.2 l (mem_erase.mp hl).1).symm) he)
  · intro k _
    obtain ⟨j,-,hj⟩ := mem_image.mp (hb k)
    change ray A j = (b,k) at hj
    have hji : j ≠ i := by
      intro h
      subst j
      have he := hi.1
      rw [hj] at he
      cases b <;> contradiction
    exact ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,congrArg Prod.snd hj⟩
  · exact fun _ _ => rfl

theorem oriented_value (A : Rows m) (x : Coeff) (j : Fin m) :
    sign (col A j).2 * synth A x j = dot x (vertex (ray A j)) := by
  rw [synth_apply, ← mul_assoc, Core.sign_mul_self, one_mul]
  rfl

theorem exists_equation {A : Rows m} {b : Bool} {i : Fin m}
    (hb : ∀ k, (b,k) ∈ rays A) (hi : SoleOpposite A b i) (ha : Injective (ray A)) :
    ∃ σ, rowSpan A ≤ equationSpace i σ := by
  let q := vertex (ray A i)
  have hc (k : Index) : ∃ c, dot (vertex (b,k)) q / 2 = sign c := by
    unfold q
    rw [ray_eq hi.1]
    exact circuit_sign b k _
  choose c hc using hc
  let σ : Fin m → Bool := fun j =>
    if j = i then (col A j).2 else twist (c (ray A j).2) (col A j).2
  refine ⟨σ, ?_⟩
  rintro _ ⟨x,rfl⟩
  change 2 * sign (σ i) * synth A x i =
    ∑ j ∈ univ.erase i, sign (σ j) * synth A x j
  rw [show σ i = (col A i).2 by simp [σ],mul_assoc,oriented_value]
  let f := fun k => dot x (vertex (b,k)) * (dot (vertex (b,k)) q / 2)
  calc
    _ = ∑ k, f k := (circuit b x q).symm
    _ = ∑ j ∈ univ.erase i, f (ray A j).2 := (sum_ordinary hb hi ha f).symm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      rw [show σ j = twist (c (ray A j).2) (col A j).2 by simp [σ,hji],
        sign_twist,mul_assoc,oriented_value]
      unfold f
      rw [← hc, mul_comm]
      rw [ray_eq (hi.2 j hji)]

end FourCube

end FiniteMath.Boundary.Expansion.Sixth

namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core Sixth Sixth.FourCube
open scoped Classical

/-- A label admitting a forced zero is the doubled position in a normalized
five-term equation defining the whole allowed space. -/
theorem cores_five_circuit {V : Space 5} (h : V ∈ cores 5 1)
    {i : Fin 5} (hi : (forcedZero V i).Nonempty) :
    ∃ σ : Fin 5 → Bool, ∀ x, x ∈ V ↔
      2 * sign (σ i) * x i = ∑ j ∈ univ.erase i, sign (σ j) * x j := by
  rw [cores_four_eq (s := 5) (r := 1) rfl, mem_filter] at h
  obtain ⟨A,rfl⟩ := exists_rows h.1
  have hg := good_iff.mpr h.1
  have ha := (reduced_iff hg).mp h.2
  obtain ⟨b,hb,ht⟩ := hg
  obtain ⟨σ,hσ⟩ := exists_equation hb (soleOpposite_of_forcedZero hb ht hi) ha
  have he : rowSpan A = equationSpace i σ := by
    apply Submodule.eq_of_le_of_finrank_le hσ
    rw [(mem_fourSpaces.mp h.1).1]
    exact Nat.lt_succ_iff.mp (equation_rank_lt i σ)
  exact ⟨σ,fun x => by rw [he]; rfl⟩

end FiniteMath.Boundary.Expansion.Lift
end
