module

public import Review.SquaresRouteProof.Small
public import Review.SquaresRouteProof.Ratio

@[expose] public section

/-! # A relation modulo an odd prime on a few rows -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt
open scoped Classical

lemma mem_flt {α : Type} {s : Finset α} {q : α → Prop} {d : DecidablePred q} {x : α} : x ∈ @filter α q d s ↔ x ∈ s ∧ q x := mem_filter

def EvB (n h a P : ℕ) : Finset (Fin n → Fin h → Bool) :=
  univ.filter fun B => (∀ l, ∑ k, (B k l).toNat = a) ∧ ∃ w : Fin h → ZMod P, (∀ l, w l ≠ 0) ∧ ∃ t, ∀ k, ∑ l, (if B k l then w l else 0) = t

lemma evB_card {n h a P : ℕ} (hP : P.Prime) {p β : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hβ : ∀ w : Fin h → ZMod P, (∀ l, w l ≠ 0) → ∀ t, atom p w t ≤ β) :
    (#(EvB n h a P) : ℝ) * MarginLower.rowWeight p n a ^ h ≤ (P : ℝ) ^ (h + 1) * β ^ n := by
  have : Fact P.Prime := ⟨hP⟩
  let g : (Fin h → ZMod P) → ZMod P → (Fin h → Bool) → ℝ := fun w t x => if ∑ l, (if x l then w l else 0) = t then ∏ l, (if x l then p else 1 - p) else 0
  have w0 : ∀ x : Fin h → Bool, 0 ≤ ∏ l, (if x l then p else 1 - p) := fun x => prod_nonneg fun l _ => by split_ifs <;> linarith
  have g0 : ∀ w t x, 0 ≤ g w t x := fun w t x => by simp only [g]; split_ifs; exacts [w0 x, le_rfl]
  have pw : ∀ w t, ∑ B : Fin n → Fin h → Bool, ∏ k, g w t (B k) = (atom p w t) ^ n := by
    intro w t
    have := sum_pow' (univ : Finset (Fin h → Bool)) (g w t) n
    refine Eq.trans ?_ this.symm
    exact sum_congr (by ext; simp) fun _ _ => rfl
  let W : Finset (Fin h → ZMod P) := univ.filter fun w => ∀ l, w l ≠ 0
  calc _ = ∑ _B ∈ EvB n h a P, MarginLower.rowWeight p n a ^ h := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ B ∈ EvB n h a P, ∑ w ∈ W, ∑ t, ∏ k, g w t (B k) := by
        refine sum_le_sum fun B hB => ?_
        obtain ⟨-, h1, w, hw, t, ht⟩ := mem_flt.1 hB
        have e : MarginLower.rowWeight p n a ^ h = ∏ k, g w t (B k) := by
          have e1 : ∀ k, g w t (B k) = ∏ l, (if B k l then p else 1 - p) := fun k => ite_eq_left (ht k)
          simp only [e1]
          rw [prod_comm]
          have e2 : ∀ l, ∏ k, (if B k l then p else 1 - p) = MarginLower.rowWeight p n a := fun l =>
            wt_weight p (x := fun k => B k l) (by rw [MarginCost.Answer.ones]; exact h1 l)
          simp only [e2]; simp
        rw [e]
        have pn : ∀ w t, 0 ≤ ∏ k, g w t (B k) := fun w t => prod_nonneg fun k _ => g0 _ _ _
        refine le_trans (single_le_sum (f := fun t => ∏ k, g w t (B k)) (fun t _ => pn w t) (mem_univ t)) ?_
        exact single_le_sum (f := fun w => ∑ t, ∏ k, g w t (B k)) (fun w _ => sum_nonneg fun t _ => pn w t) (mem_filter.2 ⟨mem_univ _, hw⟩)
    _ ≤ ∑ B : Fin n → Fin h → Bool, ∑ w ∈ W, ∑ t, ∏ k, g w t (B k) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun B _ _ => sum_nonneg fun w _ => sum_nonneg fun t _ => prod_nonneg fun k _ => g0 _ _ _
    _ = ∑ w ∈ W, ∑ t, (atom p w t) ^ n := by
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun t _ => pw w t
    _ ≤ ∑ _w ∈ W, ∑ _t : ZMod P, β ^ n := by
        refine sum_le_sum fun w hw => sum_le_sum fun t _ => ?_
        have : 0 ≤ atom p w t := sum_nonneg fun x _ => g0 w t x
        gcongr
        exact hβ w (mem_filter.1 hw).2 t
    _ ≤ ∑ _w : Fin h → ZMod P, ∑ _t : ZMod P, β ^ n := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ hw => sum_nonneg fun t _ => ?_
        by_cases hW : W.Nonempty
        · obtain ⟨w', hw'⟩ := hW
          have := hβ w' (mem_filter.1 hw').2 0
          have h0 : 0 ≤ atom p w' 0 := sum_nonneg fun x _ => g0 w' 0 x
          exact pow_nonneg (h0.trans this) _
        · exfalso
          apply hW
          exact ⟨fun _ => 1, mem_filter.2 ⟨mem_univ _, fun _ => one_ne_zero⟩⟩
    _ = _ := by
        simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
        push_cast; ring

/-- A relation supported on U. -/
def Rl {n : ℕ} (U : Finset (Fin n)) (P : ℕ) (X : Table n n) : Prop :=
  ∃ w : Fin n → ZMod P, (∀ i ∈ U, w i ≠ 0) ∧ ∃ t, ∀ k, ∑ i ∈ U, (if X i k then w i else 0) = t

theorem expose_rel {η ε β : ℝ} (hη : 0 < η) (hε : 0 < ε) (β0 : 0 ≤ β) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
    ∀ (U : Finset (Fin n)) (P : ℕ), P.Prime → 2 * #U ≤ n → (∀ w : Fin #U → ZMod P, (∀ l, w l ≠ 0) → ∀ t, atom p w t ≤ β) →
      (#{X : Table n n | Reg a a X ∧ Rl U P X} : ℝ) ≤ (#{X : Table n n | Reg a a X} : ℝ) *
        ((P : ℝ) ^ (#U + 1) * β ^ n * (Real.exp (2 * ε * n) * (Real.exp (2 * #U) * (n : ℝ) ^ #U))) := by
  obtain ⟨M₁, H1⟩ := expose hη hε
  obtain ⟨M₂, H2⟩ := rest_any hη hε
  refine ⟨2 * max (max M₁ M₂) 1, fun n hn p p1 p2 a ha U P hP hU hβ => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = n - #U := ⟨_, rfl⟩
  have ms : M + #U = n := by omega
  have cardM : Fintype.card {i // i ∉ U} = M := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hM]
  let σ : Fin M ≃ {i // i ∉ U} := (Fintype.equivFinOfCardEq cardM).symm
  let e : Fin #U ≃ {i // i ∈ U} := U.equivFin.symm
  let Ev : Finset ({i // i ∈ U} → Fin n → Bool) := univ.filter fun A => (fun k l => A (e l) k) ∈ EvB n #U a P
  have cE : #Ev ≤ #(EvB n #U a P) := by
    refine card_le_card_of_injOn (fun A k l => A (e l) k) (fun A hA => (mem_filter.1 (mem_coe.1 hA)).2) ?_
    intro A _ A' _ h
    funext i k
    have := congrFun (congrFun h k) (e.symm i)
    simpa using this
  have main := H1 n M #U n ms (by omega) le_rfl p p1 p2 a a ha ha U σ Ev (fun _ _ => True) (Real.exp (ε * n)) (Real.exp_pos _).le
    (fun A _ _ => H2 M n (by omega) (by omega) p p1 p2 a _ _)
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  have ω0 : 0 < MarginLower.rowWeight p n a := by unfold MarginLower.rowWeight; positivity
  refine le_trans ?_ (main.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · refine Nat.cast_le.2 (card_le_card fun X hX => ?_)
    obtain ⟨-, reg, w, hw, t, ht⟩ := mem_filter.1 hX
    refine mem_flt.2 ⟨mem_univ _, reg, mem_flt.2 ⟨mem_univ _, mem_flt.2 ⟨mem_univ _, fun l => reg.1 _, fun l => w (e l), fun l => hw _ (e l).2, t, fun k => ?_⟩⟩, trivial⟩
    rw [← ht k, ← sum_coe_sort U]
    exact e.sum_comp fun i : {i // i ∈ U} => if X i k then w i else 0
  · have b := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 cE) (by positivity : 0 ≤ MarginLower.rowWeight p n a ^ #U)).trans (evB_card hP p0.le (by linarith) hβ)
    have s : Real.exp (n * (#U / M : ℝ)) ≤ Real.exp (2 * #U) := by
      apply Real.exp_le_exp.2
      have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have h2 : (n : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : n ≤ 2 * M)
      rw [← mul_div_assoc, div_le_iff₀ this]
      calc (n : ℝ) * #U ≤ 2 * M * #U := by gcongr
        _ = _ := by ring
    calc _ ≤ ((P : ℝ) ^ (#U + 1) * β ^ n) * Real.exp (ε * n) * (Real.exp (ε * n) * (Real.exp (2 * #U) * (n : ℝ) ^ #U)) := by gcongr
      _ = _ := by
        rw [show 2 * ε * n = ε * n + ε * n by ring, Real.exp_add]; ring

end SquaresRt
