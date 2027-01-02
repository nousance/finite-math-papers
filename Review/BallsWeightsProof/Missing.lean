module

public import Review.BallsWeightsProof.Expose
public import Review.BallsWeightsProof.Labels

@[expose] public section

/-! Lists that miss a letter, lists with zeros at deleted places, and largest matchings. -/

noncomputable section
namespace BallsWeights
open Finset BallsBalance
open scoped Classical

variable {r n : ℕ}

def held (R : Finset (Fin n)) (S : Finset (Fin r → ℕ)) (i : Fin n) : Finset (Fin r → ℕ) := if i ∈ R then {0} else S

theorem held_miss {S : Finset (Fin r → ℕ)} (R : Finset (Fin n)) {K : ℕ} (s1 : 1 ≤ #S) (z : 0 ∈ S) (hK : #S ≤ K)
    (K1 : 1 ≤ K) : (#{x ∈ Fintype.piFinset (held R S) | ∃ v ∈ S, ∀ i, x i ≠ v} : ℝ) ≤
      #S * ((#S : ℝ) ^ (n - #R) * (1 - 1 / (K : ℝ)) ^ (n - #R)) := by
  have cover : ({x ∈ Fintype.piFinset (held R S) | ∃ v ∈ S, ∀ i, x i ≠ v} : Finset (Fin n → Fin r → ℕ)) ⊆
      S.biUnion fun v => Fintype.piFinset fun i => if i ∈ R then {0} else S.erase v := by
    intro x hx
    obtain ⟨m, v, hv, ne⟩ := mem_filter.mp hx
    refine mem_biUnion.mpr ⟨v, hv, Fintype.mem_piFinset.mpr fun i => ?_⟩
    have := Fintype.mem_piFinset.mp m i
    unfold held at this
    split_ifs at this ⊢
    · exact this
    · exact mem_erase.mpr ⟨ne i, this⟩
  have h := (card_le_card cover).trans card_biUnion_le
  have h' : (#{x ∈ Fintype.piFinset (held R S) | ∃ v ∈ S, ∀ i, x i ≠ v} : ℝ) ≤
      ∑ v ∈ S, (#(Fintype.piFinset fun i => if i ∈ R then ({0} : Finset (Fin r → ℕ)) else S.erase v) : ℝ) := by exact_mod_cast h
  refine h'.trans ((sum_le_card_nsmul _ _ _ fun v hv => ?_).trans (by rw [nsmul_eq_mul]))
  rw [Fintype.card_piFinset]; push_cast
  refine (list_prod (S := S) (R := R) (fun i => if i ∈ R then ({0} : Finset (Fin r → ℕ)) else S.erase v)
    (fun i => by split_ifs; exacts [singleton_subset_iff.mpr z, erase_subset _ _])
    (fun i hi => by rw [if_pos hi, card_singleton]) K1 s1 hK).trans (le_of_eq ?_)
  congr 2
  have : ({i | i ∉ R ∧ (if i ∈ R then ({0} : Finset (Fin r → ℕ)) else S.erase v) ≠ S} : Finset (Fin n)) = Rᶜ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_compl]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [if_neg h]; intro e; exact notMem_erase v S (e.symm ▸ hv)
  rw [this, card_compl, Fintype.card_fin]

theorem held_card (S : Finset (Fin r → ℕ)) (R : Finset (Fin n)) :
    (#(Fintype.piFinset (held R S)) : ℝ) = (#S : ℝ) ^ (n - #R) := by
  rw [Fintype.card_piFinset]; push_cast
  have : ∀ i, (#(held R S i) : ℝ) = if i ∈ Rᶜ then (#S : ℝ) else 1 := fun i => by
    unfold held; by_cases h : i ∈ R <;> simp [h]
  simp_rw [this]; rw [prod_ite_mem, univ_inter, prod_const, card_compl, Fintype.card_fin]

/-- All but few of the lists show every letter. -/
theorem miss {S T : Finset (Fin r → ℕ)} (zS : 0 ∈ S) (zT : 0 ∈ T) {H : Finset (Fin n × Fin n)} {σ τ : Fin n → ℤ}
    (R C : Finset (Fin n)) {K : ℕ} (hK : K = #S * #T) (W : Finset (Lists n r)) (sub : W ⊆ fits S T H σ τ)
    (w : ∀ p ∈ W, p.1 ∈ Fintype.piFinset (held R S) ∧ p.2 ∈ Fintype.piFinset (held C T)) :
    (#W : ℝ) ≤ #(onto S T H σ τ) + 2 * K * ((#S : ℝ) ^ (n - #R) * (#T : ℝ) ^ (n - #C) *
      (1 - 1 / (K : ℝ)) ^ (n - #R - #C)) := by
  have s1 : 1 ≤ #S := card_pos.mpr ⟨_, zS⟩
  have t1 : 1 ≤ #T := card_pos.mpr ⟨_, zT⟩
  have hSK : #S ≤ K := hK ▸ Nat.le_mul_of_pos_right _ t1
  have hTK : #T ≤ K := hK ▸ Nat.le_mul_of_pos_left _ s1
  have K1 : 1 ≤ K := s1.trans hSK
  have K1' : (1 : ℝ) ≤ K := by exact_mod_cast K1
  set q := 1 - 1 / (K : ℝ)
  have q0 : 0 ≤ q := by rw [sub_nonneg, div_le_one (by linarith)]; exact K1'
  have q1 : q ≤ 1 := by simp only [q]; linarith [show 0 ≤ 1 / (K : ℝ) by positivity]
  set X₁ := ({x ∈ Fintype.piFinset (held R S) | ∃ v ∈ S, ∀ i, x i ≠ v} : Finset (Fin n → Fin r → ℕ))
  set X₂ := ({x ∈ Fintype.piFinset (held C T) | ∃ v ∈ T, ∀ i, x i ≠ v} : Finset (Fin n → Fin r → ℕ))
  have cover : W ⊆ onto S T H σ τ ∪ (X₁ ×ˢ Fintype.piFinset (held C T) ∪ Fintype.piFinset (held R S) ×ˢ X₂) := by
    intro p hp
    obtain ⟨m1, m2⟩ := w p hp
    by_cases a : ∃ v ∈ S, ∀ i, p.1 i ≠ v
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨m1, a⟩, m2⟩))
    by_cases b : ∃ v ∈ T, ∀ i, p.2 i ≠ v
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨m1, mem_filter.mpr ⟨m2, b⟩⟩))
    push Not at a b
    exact mem_union_left _ (mem_filter.mpr ⟨sub hp, a, b⟩)
  have h := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_product, card_product] at h
  have h' : (#W : ℝ) ≤ #(onto S T H σ τ) + ((#X₁ : ℝ) * #(Fintype.piFinset (held C T)) +
      (#(Fintype.piFinset (held R S)) : ℝ) * #X₂) := by exact_mod_cast h
  rw [held_card, held_card] at h'
  have b1 : (#X₁ : ℝ) ≤ #S * ((#S : ℝ) ^ (n - #R) * q ^ (n - #R)) := held_miss R s1 zS hSK K1
  have b2 : (#X₂ : ℝ) ≤ #T * ((#T : ℝ) ^ (n - #C) * q ^ (n - #C)) := held_miss C t1 zT hTK K1
  have e1 : q ^ (n - #R) ≤ q ^ (n - #R - #C) := pow_le_pow_of_le_one q0 q1 (by omega)
  have e2 : q ^ (n - #C) ≤ q ^ (n - #R - #C) := pow_le_pow_of_le_one q0 q1 (by omega)
  have sK : (#S : ℝ) ≤ K := by exact_mod_cast hSK
  have tK : (#T : ℝ) ≤ K := by exact_mod_cast hTK
  have c1 : (#X₁ : ℝ) * (#T : ℝ) ^ (n - #C) ≤ K * ((#S : ℝ) ^ (n - #R) * (#T : ℝ) ^ (n - #C) * q ^ (n - #R - #C)) := by
    calc _ ≤ #S * ((#S : ℝ) ^ (n - #R) * q ^ (n - #R)) * (#T : ℝ) ^ (n - #C) := by gcongr
      _ ≤ K * ((#S : ℝ) ^ (n - #R) * q ^ (n - #R - #C)) * (#T : ℝ) ^ (n - #C) := by gcongr
      _ = _ := by ring
  have c2 : (#S : ℝ) ^ (n - #R) * #X₂ ≤ K * ((#S : ℝ) ^ (n - #R) * (#T : ℝ) ^ (n - #C) * q ^ (n - #R - #C)) := by
    calc _ ≤ (#S : ℝ) ^ (n - #R) * (#T * ((#T : ℝ) ^ (n - #C) * q ^ (n - #C))) := by gcongr
      _ ≤ (#S : ℝ) ^ (n - #R) * (K * ((#T : ℝ) ^ (n - #C) * q ^ (n - #R - #C))) := by gcongr
      _ = _ := by ring
  linarith

/-- Zeros at the deleted places and balanced signs elsewhere. -/
theorem held_zeros {L : Finset (Fin r → ℕ)} (h : Good L) (ne : L ≠ {0}) (R : Finset (Fin n)) (σ : Fin n → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (z : ∑ i ∈ Rᶜ, σ i = 0) :
    (#(zeros (held R L) σ) : ℝ) = In L (n - #R) * (#L : ℝ) ^ (n - #R) := by
  have iff : ∀ i, held R L i = L ↔ i ∉ R := fun i => by
    unfold held; split_ifs with c
    · exact ⟨fun e => (ne e.symm).elim, fun e => (e c).elim⟩
    · simp [c]
  rw [split_zeros (L := L)]
  have only : (Fintype.piFinset fun i : {i // ¬ held R L i = L} => held R L i.1) = {fun _ => 0} := by
    ext w; rw [Fintype.mem_piFinset, mem_singleton]
    have : ∀ i : {i // ¬ held R L i = L}, held R L i.1 = {0} := fun i => by
      have : i.1 ∈ R := by by_contra c; exact i.2 ((iff _).mpr c)
      unfold held; rw [if_pos this]
    simp_rw [this, mem_singleton]
    exact ⟨fun h => funext h, fun h i => by rw [h]⟩
  rw [only, sum_singleton]
  have v0 : (fun a : Fin r => -∑ i : {i // ¬ held R L i = L}, σ i.1 * (((0 : Fin r → ℕ) a : ℕ) : ℤ)) = 0 := by
    funext a; simp
  have m0 := h.card_pos
  have card : Fintype.card {i // held R L i = L} = n - #R := by
    rw [Fintype.card_subtype]; simp_rw [iff]
    rw [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]
  have bal := h.balanced (ι := {i // held R L i = L}) (fun i => σ i.1) (fun i => hσ i.1) (by
    rw [← z, ← sum_subtype]
    intro i; rw [mem_compl, iff])
  rw [v0]
  rw [card] at bal
  rw [← bal, prob, card, div_mul_cancel₀ _ (by positivity)]

/-- Deleting at most 4m places on one side balances the signs. -/
theorem rebalance (R : Finset (Fin n)) (σ : Fin n → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {m : ℕ} (hR : #R ≤ m)
    (b : |∑ i, σ i| ≤ 2 * m) : ∃ R', R ⊆ R' ∧ #R' ≤ 4 * m ∧ ∑ i ∈ R'ᶜ, σ i = 0 := by
  have main : ∀ σ : Fin n → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) → |∑ i, σ i| ≤ 2 * m → 0 ≤ ∑ i ∈ Rᶜ, σ i →
      ∃ R', R ⊆ R' ∧ #R' ≤ 4 * m ∧ ∑ i ∈ R'ᶜ, σ i = 0 := by
    intro σ hσ b pos
    set P := Rᶜ.filter fun i => σ i = 1
    set N := Rᶜ.filter fun i => ¬ σ i = 1
    have sP : ∑ i ∈ P, σ i = #P := by rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, nsmul_eq_mul, mul_one]
    have sN : ∑ i ∈ N, σ i = -#N := by
      rw [sum_congr rfl fun i hi => (hσ i).resolve_left (mem_filter.mp hi).2, sum_const, nsmul_eq_mul, mul_neg, mul_one]
    have tot : ∑ i ∈ Rᶜ, σ i = (#P : ℤ) - #N := by rw [← sum_filter_add_sum_filter_not Rᶜ (fun i => σ i = 1), sP, sN]; ring
    rw [tot] at pos
    obtain ⟨D, DP, cD⟩ := exists_subset_card_eq (show #P - #N ≤ #P by omega)
    have dR : Disjoint R D := by
      rw [disjoint_left]; intro i hi hd
      exact mem_compl.mp (mem_filter.mp (DP hd)).1 hi
    have sD : ∑ i ∈ D, σ i = #D := by rw [sum_congr rfl fun i hi => (mem_filter.mp (DP hi)).2]; simp
    have sR : |∑ i ∈ R, σ i| ≤ m := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_)
      · rcases hσ i with e | e <;> rw [e] <;> simp
      · simp only [nsmul_eq_mul, mul_one]; exact_mod_cast hR
    have all := sum_add_sum_compl R σ
    have b' := abs_le.mp b; have sR' := abs_le.mp sR
    refine ⟨R ∪ D, subset_union_left, ?_, ?_⟩
    · rw [card_union_of_disjoint dR, cD]
      rw [tot] at all; omega
    · have e := sum_add_sum_compl (R ∪ D) σ
      rw [sum_union dR, sD, cD] at e
      rw [tot] at all; omega
  rcases le_total 0 (∑ i ∈ Rᶜ, σ i) with h | h
  · exact main σ hσ b h
  · obtain ⟨R', a, b', c⟩ := main (fun i => -σ i) (fun i => by rcases hσ i with e | e <;> simp [e])
      (by rw [sum_neg_distrib, abs_neg]; exact b) (by rw [sum_neg_distrib]; omega)
    exact ⟨R', a, b', by rw [sum_neg_distrib] at c; omega⟩

/-- The largest number of cells of H in distinct rows and distinct columns. -/
def matching (H : Finset (Fin n × Fin n)) : ℕ :=
  (H.powerset.filter fun M : Finset (Fin n × Fin n) => Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (M : Set (Fin n × Fin n))).sup card

theorem largest (H : Finset (Fin n × Fin n)) : ∃ M ⊆ H, Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) ∧
    Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) ∧ #M = matching H ∧
    ∀ e ∈ H, e.1 ∈ M.image Prod.fst ∨ e.2 ∈ M.image Prod.snd := by
  set 𝒞 := H.powerset.filter fun M : Finset (Fin n × Fin n) => Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (M : Set (Fin n × Fin n))
  have ne : 𝒞.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp, by simp⟩⟩
  obtain ⟨M, hM, eq⟩ := exists_mem_eq_sup 𝒞 ne card
  obtain ⟨sub, i1, i2⟩ := mem_filter.mp hM
  rw [mem_powerset] at sub
  refine ⟨M, sub, i1, i2, eq.symm, fun e he => ?_⟩
  by_contra c
  push Not at c
  have new : e ∉ M := fun h => c.1 (mem_image_of_mem _ h)
  have big : insert e M ∈ 𝒞 := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he sub), ?_, ?_⟩
    · rw [coe_insert, Set.injOn_insert (by exact_mod_cast new)]
      exact ⟨i1, fun h => c.1 (by obtain ⟨x, hx, h⟩ := h; exact mem_image.mpr ⟨x, hx, h⟩)⟩
    · rw [coe_insert, Set.injOn_insert (by exact_mod_cast new)]
      exact ⟨i2, fun h => c.2 (by obtain ⟨x, hx, h⟩ := h; exact mem_image.mpr ⟨x, hx, h⟩)⟩
  have := le_sup (f := card) big
  rw [eq, card_insert_of_notMem new] at this
  omega

end BallsWeights
