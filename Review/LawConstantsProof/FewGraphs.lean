module

public import Review.LawConstantsProof.Witness

/-! Lemma 19.4: the count of the graphs, given the moment bound for one homomorphism. -/

@[expose] public section
noncomputable section
namespace JSS.Constants

open Finset FiniteMath.LawEvery.Small
open scoped Classical DyadicDual BigOperators

variable {q : ℕ} [Fact q.Prime] {J k L n T : ℕ}

theorem pr_count {X : Type*} [Fintype X] [Nonempty X] (p : X → Prop) :
    (Nat.card {x // p x} : ℝ) = Smooth.pr p * Fintype.card X := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Smooth.pr,Fintype.expect_eq_sum_div_card,div_mul_cancel₀ _ h,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [Smooth.flag]
  rw [sum_boole]

theorem moment_count {P : AddSubgroup (Host (q^J) k)} {I : Type} [Fintype I] {z : I → P}
    (hz : Witness.Prescribes (ZMod (q^L)) z) (hLJ : L ≤ J) {u : ZMod (q^J) → ℝ} (hu : ∀ x, 0 ≤ u x)
    (hT : ∀ y, ∑ x with q^L • x = 0, u (y + x)^T ≤ 2) {ρ a : ℝ} (hρ : 0 < ρ) (m : ℕ)
    (ha : (2/(q:ℝ)^L)^m ≤ a*ρ^T) :
    (Nat.card {v : Fin m → DyadicDual.Dual P (q^J) // Compatible u ρ z v} : ℝ) ≤
      a^Fintype.card I*(Nat.card P:ℝ)^m := by
  have hgrid (y : ZMod (q^J)) : ∑ x, u (y + gridMap hLJ x)^T ≤ 2 := by
    refine le_trans (le_of_eq ?_) (hT y)
    have e := @sum_subtype _ _ _ (fun x => x ∈ low q (ZMod (q^J)) L) (Fintype.ofFinite _)
      (univ.filter fun x : ZMod (q^J) => q^L • x = 0) (fun x => by simp [mem_low]) (fun x => u (y+x)^T)
    rw [e]
    exact @Fintype.sum_equiv _ _ _ _ (Fintype.ofFinite _) _ (gridEquiv hLJ).toEquiv _ _ fun x => rfl
  have h1 := moment_tail (m := m) (T := T) hρ.le hz (gridMap hLJ) hu hgrid
  have h2 : Smooth.pr (Compatible u ρ z : (Fin m → DyadicDual.Dual P (q^J)) → Prop) ≤ a^Fintype.card I := by
    refine le_of_mul_le_mul_right (h1.trans ?_) (by positivity : 0 < (ρ^T)^Fintype.card I)
    rw [← mul_pow,← pow_mul,mul_comm (Fintype.card I),pow_mul]
    exact pow_le_pow_left₀ (by positivity) ha _
  rw [pr_count,Fintype.card_fun,Fintype.card_fin,FiniteMath.LawEvery.Small.dual_card,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The graphs with prescribed pivot coordinates are determined by the other coordinates. -/
theorem graphs_le {R : Type} [Fintype R] (pivot : Fin k ↪ Fin n) (B : Finset (Fin n)) (hB : ∀ l, pivot l ∉ B)
    {m : ℕ} (hm : #B = m) (c : Fin k → R) (good : (Fin m → R) → Prop)
    (E : (Fin n → R) → Prop) (hE : ∀ v, E v → good fun i => v (B.orderEmbOfFin hm i)) :
    Nat.card {v : {v : Fin n → R // ∀ l, v (pivot l) = c l} // E v.val} ≤
      Fintype.card R^(n-k-m)*Nat.card {v : Fin m → R // good v} := by
  let S : Finset (Fin n) := (univ \ (univ.map pivot)) \ B
  have hS : #S = n-k-m := by
    rw [card_sdiff_of_subset,card_sdiff_of_subset (subset_univ _)]
    · simp [hm]
    · intro i hi
      simp only [mem_sdiff,mem_univ,mem_map,true_and,not_exists]
      exact fun l hl => hB l (hl ▸ hi)
  have e : Nat.card (S → R) = Fintype.card R^(n-k-m) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe,hS]
  rw [← e,← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun v => (fun i : S => v.val.val i.val,⟨_,hE _ v.property⟩))
  intro v v' h
  obtain ⟨h1,h2⟩ := Prod.ext_iff.mp h
  have h2 := congrArg Subtype.val h2
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hp : ∃ l, pivot l = i
  · obtain ⟨l,rfl⟩ := hp
    rw [v.val.property,v'.val.property]
  by_cases hi : i ∈ B
  · have : i ∈ Set.range (B.orderEmbOfFin hm) := by rw [range_orderEmbOfFin]; exact hi
    obtain ⟨j,rfl⟩ := this
    exact congrFun h2 j
  · have : i ∈ S := by
      simp only [S,mem_sdiff,mem_univ,mem_map,true_and]
      exact ⟨fun h => hp h,hi⟩
    exact congrFun h1 ⟨i,this⟩

theorem graphs_count {P : AddSubgroup (Host (q^J) k)} (pivot : Fin k ↪ Fin n) (B : Finset (Fin n))
    (hB : ∀ l, pivot l ∉ B) {m : ℕ} (hm : #B = m) (r : Fin k → ℕ) (hr : ∀ l, L ≤ r l ∧ r l ≤ J)
    (E : P ≃+ ((l : Fin k) → ZMod (q^r l))) (z : {l // r l < J} → P)
    (hz : ∀ l, ∃ c : ℤ, IsCoprime c q ∧ ∃ y : P, z l = c • E.symm (Pi.single l.val 1) + q • y)
    (hLJ : L ≤ J) {u : ZMod (q^J) → ℝ} (hu : ∀ x, 0 ≤ u x)
    (hT : ∀ y, ∑ x with q^L • x = 0, u (y + x)^T ≤ 2) {ρ a : ℝ} (hρ : 0 < ρ)
    (ha : (2/(q:ℝ)^L)^m ≤ a*ρ^T) :
    (Nat.card {v : {v : Fin n → (P →+ ZMod (q^J)) // ∀ l z, v (pivot l) z = z.val l} //
        ∀ l, ρ < ∏ i ∈ B, u (v.val i (z l))} : ℝ) ≤
      (Nat.card P:ℝ)^(n-k)*a^Fintype.card {l // r l < J} := by
  let c (l : Fin k) : P →+ ZMod (q^J) := (Pi.evalAddMonoidHom _ l).comp P.subtype
  have hpre := prescribes_witness r hr E z hz
  have hmn : k + m ≤ n := by
    have h1 : Disjoint (univ.map pivot) B := by
      rw [disjoint_left]
      intro i hi hi'
      obtain ⟨l,_,rfl⟩ := mem_map.mp hi
      exact hB l hi'
    have := card_le_univ (univ.map pivot ∪ B)
    rw [card_union_of_disjoint h1,card_map,card_univ,Fintype.card_fin,hm,Fintype.card_fin] at this
    exact this
  have h := graphs_le pivot B hB hm c (Compatible u ρ z) (fun v => ∀ l, ρ < ∏ i ∈ B, u (v i (z l))) (by
    intro v hv l
    refine (hv l).le.trans (le_of_eq ?_)
    rw [← prod_coe_sort B]
    exact (Fintype.prod_equiv (B.orderIsoOfFin hm).toEquiv _ _ fun j => rfl).symm)
  have e : Nat.card {v : {v : Fin n → (P →+ ZMod (q^J)) // ∀ l z, v (pivot l) z = z.val l} //
        ∀ l, ρ < ∏ i ∈ B, u (v.val i (z l))} =
      Nat.card {v : {v : Fin n → (P →+ ZMod (q^J)) // ∀ l, v (pivot l) = c l} //
        ∀ l, ρ < ∏ i ∈ B, u (v.val i (z l))} := by
    apply Nat.card_congr
    have hiff (v : Fin n → (P →+ ZMod (q^J))) :
        (∀ l (z : P), v (pivot l) z = z.val l) ↔ ∀ l, v (pivot l) = c l :=
      ⟨fun h l => AddMonoidHom.ext (h l),fun h l z => by rw [h l]; rfl⟩
    exact (Equiv.subtypeEquivRight hiff).subtypeEquiv fun v => Iff.rfl
  rw [e]
  have h' : (Nat.card {v : {v : Fin n → (P →+ ZMod (q^J)) // ∀ l, v (pivot l) = c l} //
        ∀ l, ρ < ∏ i ∈ B, u (v.val i (z l))} : ℝ) ≤
      (Nat.card P:ℝ)^(n-k-m)*(Nat.card {v : Fin m → DyadicDual.Dual P (q^J) // Compatible u ρ z v} : ℝ) := by
    rw [← FiniteMath.LawEvery.Small.dual_card (N := q^J)]
    exact_mod_cast h
  refine h'.trans ((mul_le_mul_of_nonneg_left (moment_count hpre hLJ hu hT hρ m ha) (by positivity)).trans
    (le_of_eq ?_))
  rw [mul_left_comm,← pow_add,mul_comm]
  congr 2
  omega

end JSS.Constants
