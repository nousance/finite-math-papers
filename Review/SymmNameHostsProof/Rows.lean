module

public import Review.SymmNameCoreProof.Ranks

@[expose] public section

/-! # Few bits when the residual has a four-letter alphabet -/

noncomputable section
namespace FiniteMath.SymmName
open Finset Module

variable {t d : ℕ}

/-- The four letters of the residual. -/
def letters : Finset ℚ := {-1, 0, 1, 2}

theorem binom_42 : 8 * (2*21).choose 21 < 2^(2*21) := by decide +kernel

open scoped Classical in
theorem letters_count {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Fin t → ℚ)
    (hv : ∀ J : Finset ι, 2*21 * vrank v univ ≤ 2*21 * vrank v Jᶜ + J.card) (w : Fin t → ℚ) :
    (univ.filter fun x : ι → Bool => ∀ j, (∑ i, (if x i then v i else 0) + w) j ∈ letters).card *
      2^(vrank v univ) ≤ 2^(Fintype.card ι) := by
  set e := vrank v univ with he
  set S := univ.filter fun x : ι → Bool => ∀ j, (∑ i, (if x i then v i else 0) + w) j ∈ letters with hS
  set C := (2*21).choose 21 with hC
  let f : (ι → Bool) → (Fin t → ℚ) := fun x => ∑ i, (if x i then v i else 0)
  have himg : (S.image f).card ≤ 4^e := by
    obtain ⟨J, hJ, hinj⟩ := coord_select (Submodule.span ℚ (v '' ((univ : Finset ι) : Set ι)))
    have hJ' : J.card ≤ e := hJ
    have h1 : (S.image f).card ≤ (Fintype.piFinset fun _ : J => letters).card := by
      refine card_le_card_of_injOn (fun u (j : J) => (u + w) j) ?_ ?_
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hu)
        rw [mem_coe, Fintype.mem_piFinset]
        exact fun j => (mem_filter.1 hx).2 j
      · intro u hu u' hu' h
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hu)
        obtain ⟨x', hx', rfl⟩ := mem_image.1 (mem_coe.1 hu')
        have hm : ∀ x, f x ∈ Submodule.span ℚ (v '' ((univ : Finset ι) : Set ι)) := fun x =>
          Submodule.sum_mem _ fun i _ => by
            split_ifs
            · exact Submodule.subset_span ⟨i, by simp, rfl⟩
            · exact zero_mem _
        refine sub_eq_zero.1 (hinj _ (Submodule.sub_mem _ (hm x) (hm x')) fun j hj => ?_)
        have := congrFun h ⟨j, hj⟩
        simp only [Pi.add_apply, add_left_inj] at this
        rw [Pi.sub_apply, this, sub_self]
    have h2 : (Fintype.piFinset fun _ : J => letters).card = 4^J.card := by
      rw [Fintype.card_piFinset]
      have : letters.card = 4 := by decide +kernel
      simp [this]
    rw [h2] at h1
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) hJ')
  have hfib : ∀ u ∈ S.image f, (S.filter fun x => f x = u).card * 2^(2*21*e) ≤
      2^(Fintype.card ι) * C^e := by
    intro u _
    have hle : (S.filter fun x => f x = u).card ≤ (univ.filter fun x => f x = u).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    refine (Nat.mul_le_mul_right _ hle).trans ?_
    convert atom v 21 (by norm_num) hv u
  have h1 : S.card * 2^(2*21*e) ≤ 4^e * (2^(Fintype.card ι) * C^e) := by
    rw [card_eq_sum_card_image f S, sum_mul]
    refine (sum_le_sum hfib).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ himg
  have h2 : 2^e * (4*C)^e ≤ 2^(2*21*e) := by
    rw [← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (by have := binom_42.le; rw [← hC] at this; omega) _
  have hC0 : 0 < C := Nat.choose_pos (by norm_num)
  refine Nat.le_of_mul_le_mul_right (c := (4*C)^e) ?_ (by positivity)
  calc S.card * 2^e * (4*C)^e = S.card * (2^e * (4*C)^e) := by ring
    _ ≤ S.card * 2^(2*21*e) := Nat.mul_le_mul_left _ h2
    _ ≤ _ := h1
    _ = _ := by rw [mul_pow]; ring

open scoped Classical in
/-- The rows outside `A` are arbitrary, those in `A` satisfy the deletion condition. -/
theorem rows_count (R : Fin d → Fin t → ℚ) (c : Fin t → ℚ) (A : Finset (Fin d))
    (hA : ∀ J ⊆ A, 42 * vrank R A ≤ 42 * vrank R (A \ J) + J.card) :
    (univ.filter fun x : Fin d → Bool => ∀ j, (∑ i, (if x i then R i else 0) + c) j ∈ letters).card *
      2^(vrank R A) ≤ 2^d := by
  let v : A → Fin t → ℚ := fun i => R i
  have hv : ∀ S : Finset A, vrank v S = vrank R (S.map (Function.Embedding.subtype _)) := by
    intro S
    have e : v '' (S : Set A) =
        R '' ((S.map (Function.Embedding.subtype _) : Finset (Fin d)) : Set (Fin d)) := by
      rw [coe_map, Set.image_image]; rfl
    unfold vrank; rw [e]
  have hu : vrank v univ = vrank R A := by
    rw [hv]; congr 1; ext; simp
  have hdel : ∀ J : Finset A, 2*21 * vrank v univ ≤ 2*21 * vrank v Jᶜ + J.card := by
    intro J
    rw [hu, hv]
    have := hA (J.map (Function.Embedding.subtype _)) (by intro i; simp; tauto)
    rw [card_map] at this
    have e : Jᶜ.map (Function.Embedding.subtype _) = A \ J.map (Function.Embedding.subtype _) := by
      ext i
      simp only [mem_map, mem_compl, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right,
        exists_eq_right, mem_sdiff, not_exists]
      exact ⟨fun ⟨h, h'⟩ => ⟨h, fun _ => h'⟩, fun ⟨h, h'⟩ => ⟨h, h' h⟩⟩
    rw [e]; exact this
  set S := univ.filter fun x : Fin d → Bool => ∀ j, (∑ i, (if x i then R i else 0) + c) j ∈ letters with hS
  rw [card_eq_sum_card_fiberwise (s := S) (t := univ)
    (f := fun x (i : (Aᶜ : Finset (Fin d))) => x i) (by simp), sum_mul]
  have hone : ∀ y : (Aᶜ : Finset (Fin d)) → Bool,
      (S.filter fun x => (fun (i : (Aᶜ : Finset (Fin d))) => x i) = y).card * 2^(vrank R A) ≤ 2^A.card := by
    intro y
    have := letters_count v hdel (∑ i : (Aᶜ : Finset (Fin d)), (if y i then R i else 0) + c)
    rw [hu, Fintype.card_coe] at this
    refine le_trans (Nat.mul_le_mul_right _ ?_) this
    refine card_le_card_of_injOn (fun x (i : A) => x i) ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, fun j => ?_⟩
      have h3 := (mem_filter.1 h1).2 j
      have h4 : ∑ i, (if x i then R i else 0) = ∑ i : A, (if x i then v i else 0) +
          ∑ i : (Aᶜ : Finset (Fin d)), (if y i then R i else 0) := by
        rw [← h2, ← sum_add_sum_compl A, ← sum_coe_sort A, ← sum_coe_sort Aᶜ]
      rw [h4, add_assoc] at h3
      exact h3
    · intro x hx x' hx' h
      funext i
      by_cases hi : i ∈ A
      · exact congrFun h ⟨i, hi⟩
      · exact congrFun ((mem_filter.1 (mem_coe.1 hx)).2.trans (mem_filter.1 (mem_coe.1 hx')).2.symm)
          ⟨i, mem_compl.2 hi⟩
  refine (sum_le_sum fun y _ => hone y).trans (le_of_eq ?_)
  have := card_add_card_compl A
  rw [Fintype.card_fin] at this
  conv_rhs => rw [← this]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, smul_eq_mul, pow_add]
  ring

end FiniteMath.SymmName
