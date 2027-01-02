module

public import Review.LawOneProof.Interpolation

/-! Expose a fixed set of columns and a fixed set of rows. Interpolate
the nuisance term on those rows and restrict the remaining coefficients
to unit mesh cells. This leaves independent small-ball tests on the
unused rectangle. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset JSS.Sparse
open scoped Classical

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {a : ι → ℂ} {m n t : ℕ}

theorem row_tests {I : Type} [Fintype I] [DecidableEq I] (hw : ∀ i, 0 < w i)
    (P : I → (Fin t → ι) → Prop) {δ : ℝ} (hp : ∀ i, hit w (P i) ≤ δ) :
    mass w (fun X : Matrix I (Fin t) ι => ∀ i, P i (X i)) ≤ δ^(Fintype.card I) := by
  have h : mass w (fun X : Matrix I (Fin t) ι => ∀ i, P i (X i)) = ∏ i, hit w (P i) := by
    unfold mass hit
    rw [Fintype.prod_sum,← Equiv.sum_comp Matrix.of]
    apply sum_congr rfl
    intro X _
    change (@ite ℝ (∀ i, P i (X i)) (Classical.propDecidable _) (weight w (Matrix.of X)) 0) = _
    by_cases hx : ∀ i, P i (X i)
    · rw [ite_eq_left hx]
      simp only [hx,ite_true]
      rfl
    · simp only [hx,ite_false]
      obtain ⟨i,hi⟩ := not_forall.mp hx
      symm
      apply prod_eq_zero (mem_univ i)
      exact ite_eq_right hi
  rw [h]
  have hn (i : I) : 0 ≤ hit w (P i) :=
    sum_nonneg fun _ _ => ite_nonneg (rowWeight_pos hw _).le le_rfl
  have h1 : ∏ i, hit w (P i) ≤ ∏ _i : I, δ := by
    exact prod_le_prod₀ (fun i _ => hn i) (fun i _ => hp i)
  simpa using h1

theorem resample {I : Type} [Fintype I] [DecidableEq I]
    (e : I ↪ Fin m) (f : Fin t ↪ Fin n) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (E : Matrix (Fin m) (Fin n) ι → Prop) {B : ℝ}
    (h : ∀ X, mass w (fun Y => E (replace e f X Y)) ≤ B) : mass w E ≤ B := by
  have g := mass_rect_le e f hw hs (fun _ => True) (fun X Y => E (replace e f X Y))
    (fun _ _ => Iff.rfl) (by
      intro X Y Z
      have : replace e f (replace e f X Y) Z = replace e f X Z := by
        ext i j
        by_cases h : (i,j) ∈ Set.range (embedCell e f)
        · obtain ⟨⟨k,l⟩,h⟩ := h
          change (e k,f l) = (i,j) at h
          cases h
          simp
        · simp only [replace_out e f _ _ h]
      rw [this]) h
  have restore (X : Matrix (Fin m) (Fin n) ι) : replace e f X (X.submatrix e f) = X := by
    ext i j
    by_cases h : (i,j) ∈ Set.range (embedCell e f)
    · obtain ⟨⟨k,l⟩,h⟩ := h
      change (e k,f l) = (i,j) at h
      cases h
      simp
    · exact replace_out e f _ _ h
  simpa only [true_and,restore,mass_univ hs,one_mul] using g

def radius (m t : ℕ) (C R : ℝ) := ((m:ℝ)+1) * (2*R+t*C)

def part (a : ι → ℂ) (X : Matrix (Fin m) (Fin n) ι) (J : Finset (Fin n)) :=
  (X.map a).submatrix id (fun j : J => j.val)

def packet (w : ι → ℝ) (a : ι → ℂ) (P : Fin t ↪ Fin n)
    (J : Finset (Fin n)) (S : Finset (Fin m)) {B : ℝ} (code : Fin t → cells B)
    (C R δ : ℝ) (X : Matrix (Fin m) (Fin n) ι) : Prop :=
  #S ≤ #J ∧ (∀ j ∈ J, j ∉ Set.range P) ∧
  (∀ u ∈ LinearMap.range (part a X J).mulVecLin, ∀ r : ℝ, 0 ≤ r →
    (∀ i ∈ S, ‖u i‖ ≤ r) → ∀ i, ‖u i‖ ≤ (m : ℝ) * r) ∧
  ∃ (x : Fin t → ℂ) (u : Fin m → ℂ), u ∈ LinearMap.range (part a X J).mulVecLin ∧
    (∀ i, mesh (x i) = code i) ∧ (∀ z, disk w a x (radius m t C R) z ≤ δ) ∧
    ∀ i, ‖form a x (X i ∘ P) + u i‖ ≤ R

theorem form_close {C B : ℝ} (hA : ∀ i, ‖a i‖ ≤ C)
    {x y : Fin t → ℂ} {code : Fin t → cells B}
    (hx : ∀ i, mesh (x i) = code i) (hy : ∀ i, mesh (y i) = code i) (u : Fin t → ι) :
    ‖form a x u - form a y u‖ ≤ t*C := by
  unfold form
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le univ (n := fun _ => C) ?_).trans_eq (by simp)
  intro j _
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mesh_close ((hx j).trans (hy j).symm)).le).trans (hA _)

theorem packet_cost (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    {C R B δ : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖a i‖ ≤ C) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (P : Fin t ↪ Fin n) (J : Finset (Fin n)) (S : Finset (Fin m)) (code : Fin t → cells B) :
    mass w (packet w a P J S code C R δ) ≤ δ^(m-#S) := by
  let I := (Sᶜ : Finset (Fin m))
  let e : I ↪ Fin m := ⟨Subtype.val,Subtype.val_injective⟩
  apply resample e P hw hs
  intro Z
  let X := fun Y : Matrix I (Fin t) ι => replace e P Z Y
  let E := fun Y => packet w a P J S code C R δ (X Y)
  by_cases existsY : ∃ Y, E Y
  swap
  · push Not at existsY
    change mass w E ≤ _
    simpa [mass,existsY] using pow_nonneg hδ (m-#S)
  obtain ⟨Y,hY⟩ := existsY
  obtain ⟨_,hJ,hinterp,x,u,hu,hx,htest,hgood⟩ := hY
  have hpart (Y' : Matrix I (Fin t) ι) : part a (X Y') J = part a Z J := by
    ext i j
    have h : (i,j.val) ∉ Set.range (embedCell e P) := by
      rintro ⟨⟨i',j'⟩,he⟩
      exact hJ _ j.property ⟨j',congrArg Prod.snd he⟩
    simp [part,X,replace_out e P _ _ h]
  have hrows (Y' : Matrix I (Fin t) ι) (i : Fin m) (hi : i ∈ S) : X Y' i = Z i := by
    funext j
    have h : (i,j) ∉ Set.range (embedCell e P) := by
      rintro ⟨⟨i',j'⟩,he⟩
      have h' : i'.val = i := congrArg Prod.fst he
      exact mem_compl.mp i'.property (h'.symm ▸ hi)
    exact replace_out e P _ _ h
  rw [hpart] at hu hinterp
  let T (i : I) (y : Fin t → ι) := ‖form a x y - (-u i.val)‖ ≤ radius m t C R
  have hT : mass w (fun U : Matrix I (Fin t) ι => ∀ i, T i (U i)) ≤ δ^(m-#S) := by
    refine (row_tests hw T (fun i => htest _)).trans_eq ?_
    simp [I]
  refine le_trans (mass_mono hw ?_) hT
  intro Y' hY'
  obtain ⟨_,_,_,x',u',hu',hx',_,hgood'⟩ := hY'
  change u' ∈ LinearMap.range (part a (X Y') J).mulVecLin at hu'
  change ∀ i, ‖form a x' (X Y' i ∘ P) + u' i‖ ≤ R at hgood'
  rw [hpart] at hu'
  have hsmall (i : Fin m) : ‖form a x (X Y' i ∘ P) + u' i‖ ≤ t*C + R := by
    have h := norm_add_le (form a x (X Y' i ∘ P) - form a x' (X Y' i ∘ P))
      (form a x' (X Y' i ∘ P) + u' i)
    rw [← add_assoc,sub_add_cancel] at h
    exact h.trans (add_le_add (form_close hA hx hx' _) (hgood' i))
  have hd : ∀ i, ‖u i - u' i‖ ≤ m*(2*R+t*C) := by
    apply hinterp (u-u') (Submodule.sub_mem _ hu hu') _ (by positivity)
    intro i hi
    have hy := hgood i
    have hy' := hsmall i
    rw [hrows Y i hi] at hy
    rw [hrows Y' i hi] at hy'
    have hh := (norm_sub_le _ _).trans (add_le_add hy hy')
    rw [add_sub_add_left_eq_sub] at hh
    exact hh.trans_eq (by ring)
  intro i
  have hrow : X Y' i.val ∘ P = Y' i := by
    funext j
    exact replace_in e P Z Y' i j
  have h := (norm_add_le _ _).trans (add_le_add (hsmall i.val) (hd i.val))
  rw [hrow,show form a x (Y' i) + u' i.val + (u i.val - u' i.val) =
    form a x (Y' i) - (-u i.val) by ring] at h
  exact h.trans (by unfold radius; linarith)

end JSS.Proper.SquareProof
