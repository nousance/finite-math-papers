module

public import Review.MarginGoodProof.Window
public import Review.MarginGoodProof.Count
public import Review.MarginGoodProof.Profile
public import Review.MarginCostProof.Rate

@[expose] public section

/-! # Lemma 5.2 with explicit constants: the first precision gives separated good arrays -/

noncomputable section
namespace MarginGood
open Finset MarginCost
open scoped Classical

variable {M r : ℕ}

lemma prod_inst {X R : Type*} [CommMonoid R] {i i' : Fintype X} {f g : X → R} (h : ∀ x, f x = g x) :
    @Finset.prod X R _ (@univ X i) f = @Finset.prod X R _ (@univ X i') g := by
  have : i = i' := Subsingleton.elim _ _
  subst this
  exact prod_congr rfl fun x _ => h x

lemma miss_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (Fin M → Bool) → Prop) : 0 ≤ miss p E := by
  have := sub_nonneg.2 hp1
  exact sum_nonneg fun c _ => by
    split_ifs
    · exact le_rfl
    · exact prod_nonneg fun i _ => by split_ifs <;> assumption

/-- The event of the window depends on one block only. -/
lemma miss_window {p d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 ≤ d) (I : Finset (Fin M)) (hI : 0 < #I)
    (hdI : d ≤ 2 * (#I : ℝ)) : miss p (window p d I) ≤ 2 * Real.exp (-(d ^ 2 / (4 * #I))) := by
  have cI : Fintype.card {i // i ∈ I} = #I := Fintype.card_coe I
  have h := window_tail (J := {i // i ∈ I}) hp hp1 hd (by rw [cI]; exact hI) (by rw [cI]; exact hdI)
  rw [cI] at h
  refine le_trans (le_of_eq ?_) h
  unfold miss ms
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin M => i ∈ I) (fun _ => Bool)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_inst fun x => ?_
  have val : ∀ (y : {i // i ∉ I} → Bool) (i : Fin M), e.symm (x, y) i = if h : i ∈ I then x ⟨i, h⟩ else y ⟨i, h⟩ := by
    intro y i; rfl
  have w : ∀ y : {i // i ∉ I} → Bool, window p d I (e.symm (x, y)) ↔ |ones x - p * #I| ≤ d := by
    intro y
    unfold window ones
    have : ∑ i ∈ I, (if e.symm (x, y) i then (1 : ℝ) else 0) = ∑ i : {i // i ∈ I}, if x i then (1 : ℝ) else 0 := by
      rw [← sum_coe_sort I]
      apply sum_congr rfl; intro i _
      rw [val, dite_eq_left i.2]
    rw [this]
  have pr : ∀ y : {i // i ∉ I} → Bool, ∏ i, (if e.symm (x, y) i then p else 1 - p) = bt p x * bt p y := by
    intro y
    unfold bt
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ I)]
    congr 1
    · refine prod_inst fun i => ?_; rw [val, dite_eq_left i.2]
    · refine prod_inst fun i => ?_; rw [val, dite_eq_right i.2]
  simp only [w, pr]
  by_cases hh : |ones x - p * #I| ≤ d
  · simp [hh]
  · simp only [hh, ite_false, ← mul_sum]
    have s := bt_sum (J := {i // i ∉ I}) p
    have : ∑ y : {i // i ∉ I} → Bool, bt p y = 1 := (sum_inst fun x => rfl).trans s
    rw [this, mul_one]

lemma good_mono {t : Fin r → ℕ} {p b b' : ℝ} {E : (Fin M → Bool) → Prop} {v : Fin M → Grp t} (h : Good p E b v)
    (hb : b ≤ b') : Good p E b' v := by
  intro y ω
  obtain ⟨z, hz⟩ := h y ω
  exact ⟨z, hz.trans (by linarith)⟩

lemma sep_mono {t : Fin r → ℕ} {S S' : ℝ} {I : Finset (Fin M)} {v : Fin M → Grp t} (h : Separated I S v)
    (hb : S' ≤ S) : Separated I S' v := fun z hz u => hb.trans (h z hz u)

/-- Lemma 5.2: the first precision. -/
theorem initial_good {η p ρ Q : ℝ} {L W : ℕ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hL : 0 < L)
    (hρ : 1 ≤ ρ) (hr : (r : ℝ) ≤ ρ) (hM : 0 < M) (hMρ : Real.log M ≤ ρ) (Q0 : 0 ≤ Q)
    (hW : 4 * 4 ^ L * ((Q + (12 + L) / η) * ρ) ≤ W) (E : (Fin M → Bool) → Prop)
    (hE : miss p E ≤ Real.exp (-((L + 11) * ρ))) (I : Finset (Fin M)) (V : Fin M → Fin r → OddQ)
    (both : ∀ z : Fin r → ZMod 2, z ≠ 0 → ∀ u : ZMod 2, W ≤ #{i ∈ I | ∑ l, par (V i l) * z l = u}) :
    Separated I (Q * ρ) (arr (fun _ => L) V) ∧ Good p E ((M : ℝ) ^ 10)⁻¹ (arr (fun _ => L) V) := by
  have sep := initial_separated hL I V both
  have ρ0 : 0 < ρ := by linarith
  have S0 : (Q + (12 + L) / η) * ρ ≤ W / (4 * 4 ^ L) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have q1 : 0 ≤ Q * ρ := by positivity
  have q2 : 0 ≤ (12 + L) / η * ρ := by positivity
  rw [add_mul] at S0
  refine ⟨sep_mono sep (by linarith), ?_⟩
  have sep' := sep_mono sep (show (12 + L) / η * ρ ≤ _ by linarith)
  have v := variance_lower hη p1 p2
  have G := good_of_separated (p := p) (b' := Real.exp (-((L + 11) * ρ))) (by linarith) (by linarith) (Real.exp_pos _) sep' (by
    rw [Real.log_exp, neg_neg]
    calc (L + 11) * ρ * 4 < 8 * (η * (1 / 2)) * ((12 + L) / η * ρ) := by
          have : 8 * (η * (1 / 2)) * ((12 + L) / η * ρ) = 4 * (12 + L) * ρ := by field_simp; ring
          rw [this]; nlinarith
      _ ≤ _ := by gcongr) E
  refine good_mono G ?_
  have g1 : (Fintype.card (Grp fun _ : Fin r => L) : ℝ) ≤ Real.exp (L * ρ) := by
    have e1 : (Fintype.card (Grp fun _ : Fin r => L) : ℝ) = (2 ^ L) ^ r := by
      rw [Fintype.card_pi]; simp [ZMod.card]
    rw [e1, ← pow_mul]
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ (L * r) ≤ Real.exp 1 ^ (L * r) := by gcongr
      _ = Real.exp (L * r) := by rw [← Real.exp_natCast_mul]; push_cast; rw [mul_one]
      _ ≤ _ := by gcongr
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have g2 : Real.exp (-(10 * ρ)) ≤ ((M : ℝ) ^ 10)⁻¹ := by
    rw [Real.exp_neg]
    gcongr
    calc (M : ℝ) ^ 10 = Real.exp (Real.log M) ^ 10 := by rw [Real.exp_log M0]
      _ = Real.exp (10 * Real.log M) := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := by gcongr
  refine le_trans ?_ g2
  calc _ ≤ Real.exp (L * ρ) * Real.exp (-((L + 11) * ρ)) + Real.exp (L * ρ) * Real.exp (-((L + 11) * ρ)) := by
        have := miss_nonneg (M := M) (p := p) (by linarith) (by linarith) E
        gcongr
    _ = 2 * Real.exp (-(11 * ρ)) := by rw [← Real.exp_add, ← two_mul]; congr 2; ring
    _ ≤ Real.exp ρ * Real.exp (-(11 * ρ)) := by gcongr; linarith [Real.add_one_le_exp ρ]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end MarginGood
