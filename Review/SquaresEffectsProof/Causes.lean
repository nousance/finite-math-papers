module

public import Review.SquaresEffectsProof.Jump
public import Review.MarginPairsProof.Answer

@[expose] public section

/-! # Equal and complementary pairs at degree n/2 -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain MarginMatch Filter
open scoped Classical Topology

def Eqp {n : ℕ} (X : Table n n) : Prop := ∃ i i', i ≠ i' ∧ (X i = X i' ∨ tr X i = tr X i')
def Cop {n : ℕ} (X : Table n n) : Prop := ∃ i i', i ≠ i' ∧ ((∀ j, X i j = !X i' j) ∨ ∀ j, tr X i j = !tr X i' j)

lemma prob_false {n a : ℕ} {E : Table n n → Prop} (h : ∀ X, ¬ E X) : prob n a E ≤ 0 := by
  show MarginLowRank.Answer.pr n n a a E ≤ 0
  unfold MarginLowRank.Answer.pr
  rw [card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => h X (SquaresRt.mem_fl.1 hX).2.2), Nat.cast_zero, zero_div]

lemma prob_ex {n a : ℕ} {ι : Type} (S : Finset ι) (G : ι → Table n n → Prop) : prob n a (fun X => ∃ x ∈ S, G x X) ≤ ∑ x ∈ S, prob n a (G x) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact prob_false fun X h => by obtain ⟨x, hx, -⟩ := h; simp at hx
  | insert x S hx ih =>
    rw [sum_insert hx]
    refine (pr_or (F := G x) (G := fun X => ∃ x ∈ S, G x X) fun X _ h => ?_).trans (add_le_add le_rfl ih)
    obtain ⟨y, hy, h⟩ := h
    rcases mem_insert.1 hy with rfl | hy
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, h⟩

/-- A symmetric relation between rows, on either side. -/
lemma pairs_upper {n a : ℕ} (G : Table n n → Fin n → Fin n → Prop) (sym : ∀ X i i', G X i i' → G X i' i) {B : ℝ}
    (hB : ∀ i i', i ≠ i' → prob n a (fun X => G X i i') ≤ B) : prob n a (fun X => ∃ i i', i ≠ i' ∧ (G X i i' ∨ G (tr X) i i')) ≤ n * (n - 1) * B := by
  let S : Finset (Fin n × Fin n) := univ.filter fun q => q.1 < q.2
  have cS : (#S : ℝ) * 2 = n * (n - 1) := by
    let S' : Finset (Fin n × Fin n) := univ.filter fun q => q.2 < q.1
    have h1 : #S' = #S := by
      refine card_bij' (fun q _ => (q.2, q.1)) (fun q _ => (q.2, q.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      · intro q hq; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2⟩
      · intro q hq; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2⟩
    have h2 : S ∪ S' = (univ : Finset (Fin n)).offDiag := by
      ext q
      simp only [S, S', mem_union, mem_filter, mem_univ, true_and, mem_offDiag]
      exact ne_iff_lt_or_gt.symm
    have h3 : Disjoint S S' := by
      rw [disjoint_left]; intro q h h'
      exact absurd ((mem_filter.1 h).2.trans (mem_filter.1 h').2) (lt_irrefl _)
    have h4 := card_union_of_disjoint h3
    rw [h2, offDiag_card, card_univ, Fintype.card_fin, h1] at h4
    have h5 : n ≤ n * n := Nat.le_mul_self n
    have h6 : ((n * n - n : ℕ) : ℝ) = #S + #S := by exact_mod_cast h4
    rw [Nat.cast_sub h5] at h6; push_cast at h6; linarith
  have one : prob n a (fun X => ∃ q ∈ S, G X q.1 q.2) ≤ #S * B := by
    refine (prob_ex S fun q X => G X q.1 q.2).trans ?_
    calc _ ≤ ∑ _q ∈ S, B := sum_le_sum fun q hq => hB _ _ (mem_filter.1 hq).2.ne
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have two : prob n a (fun X => ∃ q ∈ S, G (tr X) q.1 q.2) ≤ #S * B := by
    refine le_trans (le_of_eq ?_) one
    exact pr_tr fun X => ∃ q ∈ S, G X q.1 q.2
  calc _ ≤ prob n a (fun X => ∃ q ∈ S, G X q.1 q.2) + prob n a (fun X => ∃ q ∈ S, G (tr X) q.1 q.2) := by
        refine pr_or fun X _ h => ?_
        obtain ⟨i, i', ne, h⟩ := h
        have both : ∀ Y : Table n n, G Y i i' → ∃ q ∈ S, G Y q.1 q.2 := by
          intro Y hY
          rcases lt_or_gt_of_ne ne with l | l
          · exact ⟨(i, i'), mem_filter.2 ⟨mem_univ _, l⟩, hY⟩
          · exact ⟨(i', i), mem_filter.2 ⟨mem_univ _, l⟩, sym _ _ _ hY⟩
        exact h.imp (both X) (both (tr X))
    _ ≤ #S * B + #S * B := add_le_add one two
    _ = _ := by rw [← cS]; ring

lemma two_near (cgm : MarginPairs.DenseEnumeration) {δ : ℝ} (hδ : 0 < δ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    |prob (2 * m) m (fun X => 1 ≤ defi X ∧ Eqp X) / lead (2 * m) m - 1 / (1 + Real.exp 2)| ≤ 3 * δ ∧
      |prob (2 * m) m (fun X => 1 ≤ defi X ∧ Cop X) / lead (2 * m) m - Real.exp 2 / (1 + Real.exp 2)| ≤ 3 * δ := by
  obtain ⟨n₁, H1⟩ := MarginPairs.equal_rows cgm one_pos (show (0 : ℝ) < 1 / 6 by norm_num) hδ
  obtain ⟨n₂, H2⟩ := MarginPairs.complementary_rows cgm one_pos hδ
  obtain ⟨ν, hν, h⟩ := surplus
  obtain ⟨n₃, H3⟩ := main_answer cgm hν hδ
  obtain ⟨c, c0, n₄, H4⟩ := main_no_link hν
  obtain ⟨n₅, H5⟩ := gain_small 1 one_pos (show (0 : ℝ) < 1 / 6 by norm_num) hδ c0
  obtain ⟨n₆, H6⟩ := facts cgm (le_refl 1) one_pos (show (0 : ℝ) < 1 / 6 by norm_num) (by norm_num) one_pos
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ 2))))), fun m hm => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * m := ⟨_, rfl⟩
  have ha : (m : ℝ) = 1 / 2 * n := by rw [hn]; push_cast; ring
  rw [← hn]
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have nr : (0 : ℝ) < n := by linarith
  have b0 : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have ℓ0 := lead_pos (n := n) (a := m) (by omega) (by omega)
  have x0 := Real.exp_pos (-1)
  have x1 := Real.exp_pos 1
  have x2 := Real.exp_pos 2
  have e2 : Real.exp 1 = Real.exp (-1) * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = lead n m := ⟨_, rfl⟩
  have lE : (n * (n - 1) * (Real.exp (-1) / n.choose m) : ℝ) = ℓ * (1 / (1 + Real.exp 2)) := by
    rw [hℓ]; unfold lead
    rw [ite_eq_left (by omega : 2 * m = n), e2]; field_simp
  have lC : (n * (n - 1) * (Real.exp 1 / n.choose m) : ℝ) = ℓ * (Real.exp 2 / (1 + Real.exp 2)) := by
    rw [hℓ]; unfold lead
    rw [ite_eq_left (by omega : 2 * m = n), e2]; field_simp
  rw [← hℓ] at ℓ0 ⊢
  have up : ∀ x y : ℝ, 0 < y → |x / y - 1| ≤ δ → x ≤ (1 + δ) * y := by
    intro x y hy h
    have := (abs_le.1 h).2
    have h2 : x / y ≤ 1 + δ := by linarith
    rwa [div_le_iff₀ hy] at h2
  have nn : (n : ℝ) / n = 1 := div_self nr.ne'
  have uE : prob n m Eqp ≤ (1 + δ) * (ℓ * (1 / (1 + Real.exp 2))) := by
    have := pairs_upper (n := n) (a := m) (fun X i i' => X i = X i') (fun X i i' h => h.symm) (B := (1 + δ) * (Real.exp (-1) / n.choose m)) fun i i' ne => by
      have h := (H1 n n (by omega) (by rw [one_mul]) le_rfl (1 / 2) (by norm_num) (by norm_num) m m ha ha i i' ne).2
      rw [nn] at h
      exact up _ _ (by positivity) h
    refine this.trans (le_of_eq ?_)
    rw [← lE]; ring
  have uC : prob n m Cop ≤ (1 + δ) * (ℓ * (Real.exp 2 / (1 + Real.exp 2))) := by
    have := pairs_upper (n := n) (a := m) (fun X i i' => ∀ j, X i j = !X i' j) (fun X i i' h j => by rw [h j, Bool.not_not]) (B := (1 + δ) * (Real.exp 1 / n.choose m)) fun i i' ne => by
      have h := (H2 n n (by omega) (by rw [one_mul]) le_rfl m m ha ha i i' ne).2
      rw [nn] at h
      have e : (fun X : Table n n => ∀ j, X i j = !X i' j) = fun X => X i = fun j => !X i' j := by
        funext X; exact propext ⟨fun h => funext h, fun h => congrFun h⟩
      rw [e]
      exact up _ _ (by positivity) h
    refine this.trans (le_of_eq ?_)
    rw [← lC]; ring
  have sg := (H3 n (by omega) (1 / 2) (by norm_num) (by norm_num) (h _ (by norm_num) (by norm_num)) m ha).1
  have nl := H4 n (by omega) (1 / 2) (by norm_num) (by norm_num) (h _ (by norm_num) (by norm_num)) m ha
  have gs := H5 n n (by omega) (by rw [one_mul]) (1 / 2) (by norm_num) (by norm_num) m ha
  obtain ⟨-, A0, -⟩ := H6 n n (by omega) (by rw [one_mul]) le_rfl (1 / 2) (by norm_num) (by norm_num) m m ha ha
  have le := lead_eq (by omega : 1 ≤ n) ha
  rw [Nat.cast_one, one_mul] at gs
  rw [← hℓ] at sg le
  have nl' : prob n m (fun X => 1 ≤ defi X ∧ ¬ HasLink X) ≤ δ * ℓ := by
    refine nl.trans (gs.trans ?_)
    rw [le]; nlinarith
  obtain ⟨S, hS⟩ : ∃ S, S = prob n m fun X => 1 ≤ defi X := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = prob n m fun X => 1 ≤ defi X ∧ Eqp X := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = prob n m fun X => 1 ≤ defi X ∧ Cop X := ⟨_, rfl⟩
  have cover : S ≤ δ * ℓ + (E + C) := by
    rw [hS, hE, hC]
    refine le_trans (pr_or (F := fun X => 1 ≤ defi X ∧ ¬ HasLink X) (G := fun X => (1 ≤ defi X ∧ Eqp X) ∨ (1 ≤ defi X ∧ Cop X)) fun X _ hX => ?_)
      (add_le_add nl' (pr_or fun X _ h => h))
    by_cases hl : HasLink X
    · right
      obtain ⟨i, i', ne, hl⟩ := hl
      rcases hl with (l | l) | (l | l)
      · exact Or.inl ⟨hX, i, i', ne, Or.inl l⟩
      · exact Or.inr ⟨hX, i, i', ne, Or.inl l⟩
      · exact Or.inl ⟨hX, i, i', ne, Or.inr l⟩
      · exact Or.inr ⟨hX, i, i', ne, Or.inr l⟩
    · exact Or.inl ⟨hX, hl⟩
  have uE' : E ≤ (1 + δ) * (ℓ * (1 / (1 + Real.exp 2))) := (hE.le.trans (MarginPairs.pr_mono fun X _ h => h.2)).trans uE
  have uC' : C ≤ (1 + δ) * (ℓ * (Real.exp 2 / (1 + Real.exp 2))) := (hC.le.trans (MarginPairs.pr_mono fun X _ h => h.2)).trans uC
  rw [← hS] at sg
  rw [← hE, ← hC]
  obtain ⟨α, hα⟩ : ∃ α, α = 1 / (1 + Real.exp 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.exp 2 / (1 + Real.exp 2) := ⟨_, rfl⟩
  have ab : α + β = 1 := by rw [hα, hβ]; field_simp
  have α0 : 0 < α := by rw [hα]; positivity
  have β0 : 0 < β := by rw [hβ]; positivity
  rw [← hα] at uE' ⊢
  rw [← hβ] at uC' ⊢
  have vE : E / ℓ ≤ (1 + δ) * α := by rw [div_le_iff₀ ℓ0]; linarith
  have vC : C / ℓ ≤ (1 + δ) * β := by rw [div_le_iff₀ ℓ0]; linarith
  have vS : S / ℓ ≤ δ + (E / ℓ + C / ℓ) := by rw [div_le_iff₀ ℓ0, add_mul, add_mul, div_mul_cancel₀ _ ℓ0.ne', div_mul_cancel₀ _ ℓ0.ne']; exact cover
  have sl := (abs_le.1 sg).1
  have da : δ * α ≤ δ := mul_le_of_le_one_right hδ.le (by linarith)
  have db : δ * β ≤ δ := mul_le_of_le_one_right hδ.le (by linarith)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma cond (cgm : MarginPairs.DenseEnumeration) (F : ∀ n, Table n n → Prop) {γ : ℝ}
    (hF : ∀ δ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → |prob (2 * m) m (fun X => 1 ≤ defi X ∧ F _ X) / lead (2 * m) m - γ| ≤ 3 * δ) :
    Tendsto (fun m : ℕ => prob (2 * m) m (fun X => 1 ≤ defi X ∧ F _ X) / sing (2 * m) m) atTop (𝓝 γ) := by
  have a2 := sing_lead cgm (fun m => m) fun m _ => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    constructor <;> linarith
  have a1 : Tendsto (fun m : ℕ => prob (2 * m) m (fun X => 1 ≤ defi X ∧ F _ X) / lead (2 * m) m) atTop (𝓝 γ) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m₀, H⟩ := hF (δ / 6) (by positivity)
    refine ⟨m₀, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (H m hm) (by linarith)
  have t := a1.div a2 one_ne_zero
  rw [div_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have l0 := lead_pos (n := 2 * m) (a := m) (by omega) (by omega)
  simp only [Pi.div_apply]
  field_simp

theorem equal_cause (cgm : MarginPairs.DenseEnumeration) :
    Tendsto (fun m : ℕ => prob (2 * m) m (fun X => 1 ≤ defi X ∧ Eqp X) / sing (2 * m) m) atTop (𝓝 (1 / (1 + Real.exp 2))) :=
  cond cgm (fun _ X => Eqp X) fun δ hδ => by
    obtain ⟨m₀, H⟩ := two_near cgm hδ
    exact ⟨m₀, fun m hm => (H m hm).1⟩

theorem opposite_cause (cgm : MarginPairs.DenseEnumeration) :
    Tendsto (fun m : ℕ => prob (2 * m) m (fun X => 1 ≤ defi X ∧ Cop X) / sing (2 * m) m) atTop (𝓝 (Real.exp 2 / (1 + Real.exp 2))) :=
  cond cgm (fun _ X => Cop X) fun δ hδ => by
    obtain ⟨m₀, H⟩ := two_near cgm hδ
    exact ⟨m₀, fun m hm => (H m hm).2⟩

end SquaresCt
