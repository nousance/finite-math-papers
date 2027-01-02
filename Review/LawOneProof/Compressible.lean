module

public import Review.LawOneProof.Packets

/-! A normal with many tiny coordinates. Normalize the largest entry
to n^6. A fixed number of entries of size at least n^3 supplies the
small-ball estimate. If fewer entries are that large, the same argument
with no interpolation and a single large entry suffices. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset Filter JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {a : ι → ℂ} {m n t D : ℕ}
  {b d : ι} {p C R : ℝ}

theorem disk_one (law : Law w) (hp : 0 < p) (hb : p ≤ w b) (hd : p ≤ w d)
    {x : Fin t → ℂ} (i : Fin t) (h : 2*R < ‖a b * x i - a d * x i‖) (z : ℂ) :
    disk w a x R z ≤ 1 - p^t := by
  let y (c : ι) (j : Fin t) := if j = i then c else d
  have he : form a x (y b) - form a x (y d) = a b * x i - a d * x i := by
    unfold form
    rw [← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
    · simp [y]
    · intro j _ h
      simp [y,h]
  have miss : ∃ c : ι, p ≤ w c ∧ ¬‖form a x (y c) - z‖ ≤ R := by
    by_contra! hm
    have h₁ := (norm_sub_le _ _).trans (add_le_add (hm _ hb) (hm _ hd))
    rw [sub_sub_sub_cancel_right,he,← two_mul] at h₁
    exact h.not_ge h₁
  obtain ⟨c,hc,hc'⟩ := miss
  have hw : p^t ≤ rowWeight w (y c) := by
    have heq : p^t = ∏ _ : Fin t, p := by simp
    rw [heq]
    exact prod_le_prod₀ (fun _ _ => hp.le) fun j _ => by unfold y; split <;> assumption
  have hsum : p^t ≤ ∑ u, (rowWeight w u - if ‖form a x u - z‖ ≤ R then rowWeight w u else 0) := by
    apply le_trans _ (single_le_sum _ (mem_univ (y c)))
    · simpa only [hc',ite_false,sub_zero] using hw
    · intro u _
      split
      · simp
      · simpa [rowWeight] using (prod_nonneg (s := univ) fun j _ => law.1 (u j))
  rw [sum_sub_distrib,rowWeight_sum law.2] at hsum
  exact le_sub_comm.mp hsum

theorem get_packet (w : ι → ℝ) {Y : Matrix (Fin m) (Fin n) ι} (hC : 0 ≤ C)
    (hA : ∀ i, ‖a i‖ ≤ C) {B H δ : ℝ} (hH : 0 ≤ H)
    {v : Fin n → ℂ} (hv : ∀ i, ‖v i‖ ≤ B) (hk : Y.map a *ᵥ v = 0)
    (P : Fin t ↪ Fin n) (J : Finset (Fin n))
    (hJ : ∀ j ∈ J, j ∉ Set.range P)
    (hsmall : ∀ j, j ∉ Set.range P → j ∉ J → ‖v j‖ ≤ H)
    (hδ : ∀ z, disk w a (v ∘ P) (radius m t C (n * (C * H))) z ≤ δ) :
    ∃ S : Finset (Fin m), ∃ code : Fin t → cells B, packet w a P J S code C (n*(C*H)) δ Y := by
  obtain ⟨S,hS,h⟩ := interpolate (part a Y J)
  let u := (part a Y J) *ᵥ (fun j : J => v j.val)
  let code : Fin t → cells B := fun j => ⟨_,mesh_mem (hv (P j))⟩
  rw [Fintype.card_coe] at hS
  rw [Fintype.card_fin] at h
  refine ⟨S,code,hS,hJ,h,v ∘ P,u,⟨_,rfl⟩,fun _ => rfl,hδ,?_⟩
  intro i
  let f (j : Fin n) := a (Y i j) * v j
  let T := univ.map P ∪ J
  have hsum : ∑ j ∈ T, f j = form a (v ∘ P) (Y i ∘ P) + u i := by
    have hd : Disjoint (univ.map P) J := by
      rw [disjoint_left]
      intro j hj h
      obtain ⟨k,_,rfl⟩ := mem_map.mp hj
      exact hJ _ h ⟨k,rfl⟩
    rw [sum_union hd,sum_map,sum_subtype J (fun j => Iff.rfl) f]
    rfl
  have e : form a (v ∘ P) (Y i ∘ P) + u i = -∑ j ∈ Tᶜ, f j := by
    rw [← hsum]
    apply eq_neg_of_add_eq_zero_left
    rw [sum_add_sum_compl]
    exact congrFun hk i
  rw [e,norm_neg]
  refine (norm_sum_le_of_le Tᶜ (n := fun _ => C*H) ?_).trans ?_
  · intro j hj
    have hj' := mem_compl.mp hj
    have h₁ : j ∉ Set.range P := by
      rintro ⟨k,rfl⟩
      exact hj' (mem_union_left _ (mem_map.mpr ⟨k,mem_univ _,rfl⟩))
    rw [show f j = _ from rfl,norm_mul]
    exact mul_le_mul (hA _) (hsmall j h₁ (fun h => hj' (mem_union_right _ h))) (norm_nonneg _) hC
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin n)))
      (by positivity)

def Tiny (a : ι → ℂ) (D : ℕ) (Y : Matrix (Fin m) (Fin n) ι) : Prop :=
  ∃ v : Fin n → ℂ, Y.map a *ᵥ v = 0 ∧ (∀ i, ‖v i‖ ≤ (n : ℝ)^6) ∧
    (∃ i, ‖v i‖ = (n : ℝ)^6) ∧ n ≤ D * #{i | ‖v i‖ ≤ 1}

def firstCase (w : ι → ℝ) (a : ι → ℂ) (t : ℕ) (C δ : ℝ)
    (Y : Matrix (Fin m) (Fin n) ι) : Prop :=
  ∃ P : Fin t ↪ Fin n, ∃ code : Fin t → cells ((n:ℝ)^6),
    packet w a P ∅ ∅ code C (n*(C*(n:ℝ)^3)) δ Y

def secondCase (w : ι → ℝ) (a : ι → ℂ) (t D : ℕ) (C δ : ℝ)
    (Y : Matrix (Fin m) (Fin n) ι) : Prop :=
  ∃ P : Fin t ↪ Fin n, ∃ code : Fin t → cells ((n:ℝ)^6), ∃ J : Finset (Fin n), ∃ S : Finset (Fin m),
    n ≤ D * (n-#S) ∧ packet w a P J S code C (n*(C*1)) δ Y

theorem tiny_cover {δ : ℝ} (law : Law w) (hp : 0 < p) (hb : p ≤ w b) (hd : p ≤ w d)
    (hC : 0 ≤ C) (hA : ∀ i, ‖a i‖ ≤ C) (ht : t ≤ n) (hn : 1 ≤ n)
    (h₁ : 2 * radius m t C (n*(C*(n:ℝ)^3)) < ‖a b-a d‖ * (n:ℝ)^6)
    (h₂ : 2 * radius m t C (n*(C*1)) < ‖a b-a d‖ * (n:ℝ)^3)
    (hδ : ∀ (x : Fin t → ℂ) (r : ℝ), 0 ≤ r →
      (∀ i, 2*r < ‖a b * x i - a d * x i‖) → ∀ z, disk w a x r z ≤ δ)
    {Y : Matrix (Fin m) (Fin n) ι} (hY : Tiny a D Y) :
    firstCase w a t C (1-p^t) Y ∨ secondCase w a t D C δ Y := by
  obtain ⟨v,hk,hv,⟨i,hi⟩,hD⟩ := hY
  let H := univ.filter fun j => (n:ℝ)^3 ≤ ‖v j‖
  by_cases h : #H ≤ t
  · obtain ⟨U,hU,_,hu⟩ := exists_subsuperset_card_eq (subset_univ H) h (by simpa using ht : t ≤ #univ)
    let P := (U.orderEmbOfFin hu).toEmbedding
    have hP : Set.range P = U := U.range_orderEmbOfFin hu
    have hir : i ∈ Set.range P := by
      rw [hP]
      exact hU (mem_filter.mpr ⟨mem_univ _,hi.ge.trans' (pow_le_pow_right₀
        (Nat.one_le_cast.mpr hn) (by norm_num))⟩)
    obtain ⟨l,hl⟩ := hir
    have hsmall (j : Fin n) (hj : j ∉ Set.range P) (_ : j ∉ (∅ : Finset (Fin n))) : ‖v j‖ ≤ (n:ℝ)^3 := by
      rw [hP] at hj
      exact le_of_not_gt fun h => hj (hU (mem_filter.mpr ⟨mem_univ _,h.le⟩))
    obtain ⟨S,code,hc⟩ := get_packet w hC hA (by positivity) hv hk P ∅ (by simp) hsmall
      (disk_one law hp hb hd l (by rw [← sub_mul,norm_mul,Function.comp_apply,hl,hi]; exact h₁))
    have e := hc.1
    simp only [card_empty,Nat.le_zero,card_eq_zero] at e
    subst S
    exact Or.inl ⟨P,code,hc⟩
  · obtain ⟨U,_,hU,hu⟩ := exists_subsuperset_card_eq (empty_subset H) (by simp) (by omega : t ≤ #H)
    let P := (U.orderEmbOfFin hu).toEmbedding
    have hP : Set.range P = U := U.range_orderEmbOfFin hu
    let J := univ.filter fun j => j ∉ Set.range P ∧ ¬‖v j‖ ≤ 1
    have hsmall (j : Fin n) (hj : j ∉ Set.range P) (hj' : j ∉ J) : ‖v j‖ ≤ 1 :=
      by_contra fun h => hj' (mem_filter.mpr ⟨mem_univ _,hj,h⟩)
    have he (l : Fin t) : (n:ℝ)^3 ≤ ‖v (P l)‖ := by
      have : P l ∈ Set.range P := ⟨l,rfl⟩
      rw [hP] at this
      exact (mem_filter.mp (hU this)).2
    obtain ⟨S,code,hc⟩ := get_packet w hC hA zero_le_one hv hk P J
      (fun j hj => (mem_filter.mp hj).2.1) hsmall (hδ _ _ (by unfold radius; positivity)
        (fun l => by
          rw [← sub_mul,norm_mul]
          exact h₂.trans_le (mul_le_mul_of_nonneg_left (he l) (norm_nonneg _))))
    have hsub : univ.filter (fun j => ‖v j‖ ≤ 1) ⊆ Jᶜ := by
      intro j hj
      exact mem_compl.mpr (fun h => (mem_filter.mp h).2.2 (mem_filter.mp hj).2)
    have hle := card_le_card hsub
    rw [card_compl,Fintype.card_fin] at hle
    exact Or.inr ⟨P,code,J,S,hD.trans (Nat.mul_le_mul_left D
      (hle.trans (Nat.sub_le_sub_left hc.1 n))),hc⟩

end JSS.Proper.SquareProof
