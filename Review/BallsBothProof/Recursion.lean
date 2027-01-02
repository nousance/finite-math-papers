module

public import Review.BallsBothProof.Average

@[expose] public section

/-! A weight that penalizes local events, under an admissible law: its mean and the share of the violations. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace BallsRows
open Finset Filter Topology
open BallsAbs (Nb)
open scoped Classical

variable {n d k : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {X₀ : Table n} {W : Table n → ℝ} {α β : ℝ}

/-- The uniform probability of E in the environment. -/
def prEnv (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) (E : Table n → Prop) : ℝ := (#{X ∈ env ρ d X₀ | E X} : ℝ) / #(env ρ d X₀)

/-- The mean of F under W. -/
def ew (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) (W F : Table n → ℝ) : ℝ := ∑ X ∈ env ρ d X₀, W X * F X

lemma off_refl (F : Finset G) (X : Table n) : Off ρ F X X := fun _ _ => rfl
lemma off_symm {F : Finset G} {X Y : Table n} (h : Off ρ F X Y) : Off ρ F Y X := fun i hi => (h i hi).symm
lemma off_trans {F : Finset G} {X Y Z : Table n} (h : Off ρ F X Y) (h' : Off ρ F Y Z) : Off ρ F X Z := fun i hi => (h i hi).trans (h' i hi)

/-- An event on few groups against a function of the other groups. -/
lemma indep (hA : Admissible ρ d X₀ W k α β) {S : Finset G} (hS : #S ≤ k) {E : Table n → Prop} (hE : Only ρ S E) {g : Table n → ℝ} (g0 : ∀ X, 0 ≤ g X)
    (hg : ∀ X Y, Off ρ S X Y → g X = g Y) :
    ew ρ d X₀ W (fun X => if E X then g X else 0) ≤ ((1 + α) * prEnv ρ d X₀ E + β) * ew ρ d X₀ W g := by
  let C : Table n → Finset (Table n) := fun X => (env ρ d X₀).filter fun Y => Off ρ S X Y
  have Ceq : ∀ X Y, Y ∈ C X → C Y = C X := by
    intro X Y hY
    have := (mem_filter.1 hY).2
    ext Z; simp only [C, mem_filter]
    exact and_congr_right fun _ => ⟨fun h => off_trans this h, fun h => off_trans (off_symm this) h⟩
  have self : ∀ X ∈ env ρ d X₀, X ∈ C X := fun X hX => mem_filter.2 ⟨hX, off_refl S X⟩
  have avg : ∀ F : Table n → ℝ, ∑ X ∈ env ρ d X₀, (∑ Y ∈ C X, F Y) / #(C X) = ∑ X ∈ env ρ d X₀, F X := by
    intro F
    have h1 : ∑ X ∈ env ρ d X₀, (∑ Y ∈ C X, F Y) / #(C X) = ∑ X ∈ env ρ d X₀, ∑ Y ∈ C X, F Y / #(C Y) := by
      refine sum_congr rfl fun X _ => ?_
      rw [sum_div]; exact sum_congr rfl fun Y hY => by rw [Ceq X Y hY]
    rw [h1, sum_comm' (t' := env ρ d X₀) (s' := fun X => C X) (by
      intro X Y; simp only [C, mem_filter]
      exact ⟨fun h => ⟨⟨h.1, off_symm h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, off_symm h.1.2⟩⟩)]
    refine sum_congr rfl fun X hX => ?_
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀]
    have : 0 < #(C X) := card_pos.2 ⟨X, self X hX⟩
    positivity
  unfold ew
  rw [← avg, ← avg (fun X => W X * g X), mul_sum]
  refine sum_le_sum fun X hX => ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have e1 : ∑ Y ∈ C X, W Y * (if E Y then g Y else 0) = g X * ∑ Y ∈ C X with E Y, W Y := by
    rw [mul_sum, sum_filter (s := C X) (p := E)]
    refine sum_congr rfl fun Y hY => ?_
    rw [hg X Y (mem_filter.1 hY).2]; split_ifs <;> ring
  have e2 : ∑ Y ∈ C X, W Y * g Y = g X * ∑ Y ∈ C X, W Y := by
    rw [mul_sum]
    exact sum_congr rfl fun Y hY => by rw [hg X Y (mem_filter.1 hY).2]; ring
  have c := (abs_le.1 (hA.close S hS X hX E hE)).2
  have p : 0 < ∑ Y ∈ C X, W Y := sum_pos (fun Y hY => hA.full Y (mem_filter.1 hY).1) ⟨X, self X hX⟩
  have c' : ∑ Y ∈ C X with E Y, W Y ≤ ((1 + α) * prEnv ρ d X₀ E + β) * ∑ Y ∈ C X, W Y := by
    rw [← div_le_iff₀ p]
    have e3 : ∑ Y ∈ C X with E Y, W Y = ∑ Y ∈ env ρ d X₀ with Off ρ S X Y ∧ E Y, W Y := by
      refine sum_congr ?_ fun _ _ => rfl
      ext Y; rw [mem_f, mem_f, mem_f, and_assoc]
    rw [e3]
    have e4 : ∑ Y ∈ C X, W Y = ∑ Y ∈ env ρ d X₀ with Off ρ S X Y, W Y := rfl
    rw [e4]
    unfold prEnv
    linarith
  rw [e1, e2]
  calc _ ≤ g X * (((1 + α) * prEnv ρ d X₀ E + β) * ∑ Y ∈ C X, W Y) := mul_le_mul_of_nonneg_left c' (g0 X)
    _ = _ := by ring

variable {ι : Type} [Fintype ι]

/-- A penalty weight for the families T of indices. A i: the index i is active. B i: it is a violation. -/
structure Weight (ρ : Fin n → Option G) (S : ι → Finset G) (A B : ι → Table n → Prop) (q : Finset ι → Table n → ℝ) (v : ℝ) : Prop where
  pos : ∀ T X, 0 < q T X
  one : ∀ X, q ∅ X = 1
  anti : ∀ T T' X, T ⊆ T' → q T' X ≤ q T X
  inert : ∀ i T X, ¬ A i X → q (insert i T) X = q T X
  out : ∀ i T X Y, (∀ j ∈ T, Disjoint (S i) (S j)) → Off ρ (S i) X Y → q T X = q T Y
  hit : ∀ i T X, i ∈ T → B i X → q T X ≤ v * q (T.filter (· ∉ Nb S i)) X
  sub : ∀ i X, B i X → A i X

variable {S : ι → Finset G} {A B : ι → Table n → Prop} {q : Finset ι → Table n → ℝ} {v δ : ℝ}

structure Rare (ρ : Fin n → Option G) (d : ℕ) (X₀ : Table n) (S : ι → Finset G) (A : ι → Table n → Prop) (k : ℕ) (δ β : ℝ) : Prop where
  small : ∀ i, #(S i) ≤ k
  only : ∀ i, Only ρ (S i) (A i)
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 32
  β0 : 0 ≤ β
  β1 : ∀ i, β ≤ δ * prEnv ρ d X₀ (A i)
  near : ∀ i, ∑ j ∈ Nb S i, prEnv ρ d X₀ (A j) ≤ δ

lemma prEnv_nonneg (E : Table n → Prop) : 0 ≤ prEnv ρ d X₀ E := by unfold prEnv; positivity
lemma nb_self (i : ι) : i ∈ Nb S i := by unfold Nb; simp

lemma ew_nonneg (hA : Admissible ρ d X₀ W k α β) {F : Table n → ℝ} (hF : ∀ X, 0 ≤ F X) : 0 ≤ ew ρ d X₀ W F :=
  sum_nonneg fun X hX => mul_nonneg (hA.full X hX).le (hF X)

lemma ew_mono (hA : Admissible ρ d X₀ W k α β) {F H : Table n → ℝ} (hF : ∀ X, F X ≤ H X) : ew ρ d X₀ W F ≤ ew ρ d X₀ W H :=
  sum_le_sum fun X hX => mul_le_mul_of_nonneg_left (hF X) (hA.full X hX).le

/-- Activity at i costs its probability, whatever the penalty of the nonneighbors. -/
lemma active (hA : Admissible ρ d X₀ W k δ β) (r : Rare ρ d X₀ S A k δ β) (w : Weight ρ S A B q v) (i : ι) (T : Finset ι) :
    ew ρ d X₀ W (fun X => if A i X then q (T.filter (· ∉ Nb S i)) X else 0) ≤ (1 + 2 * δ) * prEnv ρ d X₀ (A i) * ew ρ d X₀ W (q (T.filter (· ∉ Nb S i))) := by
  refine (indep hA (r.small i) (r.only i) (fun X => (w.pos _ X).le) fun X Y h => w.out i _ X Y (fun j hj => ?_) h).trans ?_
  · have := (mem_filter.1 hj).2
    unfold Nb at this
    simp only [mem_filter, mem_univ, true_and, not_or, not_not] at this
    exact this.2
  · refine mul_le_mul_of_nonneg_right ?_ (ew_nonneg hA fun X => (w.pos _ X).le)
    have := r.β1 i; linarith

set_option maxHeartbeats 2000000 in
theorem recursion (hA : Admissible ρ d X₀ W k δ β) (r : Rare ρ d X₀ S A k δ β) (w : Weight ρ S A B q v) : ∀ (m : ℕ) (T : Finset ι), #T ≤ m → ∀ i ∈ T,
    (1 - (1 + 8 * δ) * prEnv ρ d X₀ (A i)) * ew ρ d X₀ W (q (T.erase i)) ≤ ew ρ d X₀ W (q T) ∧
      (1 - 4 * δ) * ew ρ d X₀ W (q (T.filter (· ∉ Nb S i))) ≤ ew ρ d X₀ W (q T) := by
  intro m
  induction m with
  | zero => intro T hT i hi; rw [card_eq_zero.1 (Nat.le_zero.1 hT)] at hi; simp at hi
  | succ m ih =>
    intro T hT i hi
    have hd := r.δ0
    have hd1 := r.δ1
    have p0 : ∀ j, 0 ≤ prEnv ρ d X₀ (A j) := fun j => prEnv_nonneg _
    have pd : ∀ j, prEnv ρ d X₀ (A j) ≤ δ := fun j => (single_le_sum (f := fun j => prEnv ρ d X₀ (A j)) (fun j _ => p0 j) (nb_self j)).trans (r.near j)
    obtain ⟨T', hT'⟩ : ∃ T', T' = T.filter (· ∉ Nb S i) := ⟨_, rfl⟩
    have z0 : 0 ≤ ew ρ d X₀ W (q T') := ew_nonneg hA fun X => (w.pos _ X).le
    -- the neighbors one at a time
    have add : ∀ N : Finset ι, N ⊆ (T.erase i).filter (· ∈ Nb S i) → (1 - 2 * ∑ j ∈ N, prEnv ρ d X₀ (A j)) * ew ρ d X₀ W (q T') ≤ ew ρ d X₀ W (q (T' ∪ N)) := by
      intro N
      induction N using Finset.induction_on with
      | empty => intro _; simp
      | insert j N hj ihN =>
        intro hN
        have h1 := ihN fun x hx => hN (mem_insert_of_mem hx)
        have hjm := mem_filter.1 (hN (mem_insert_self j N))
        have jT : j ∉ T' ∪ N := by
          rw [mem_union, not_or]; refine ⟨fun h => ?_, hj⟩
          rw [hT'] at h; exact (mem_filter.1 h).2 hjm.2
        have sub : T' ∪ insert j N ⊆ T.erase i := by
          refine union_subset (fun x hx => ?_) fun x hx => (mem_filter.1 (hN hx)).1
          rw [hT'] at hx
          obtain ⟨a, b⟩ := mem_filter.1 hx
          exact mem_erase.2 ⟨fun e => b (by rw [e]; exact nb_self i), a⟩
        have cT : #(T' ∪ insert j N) ≤ m := (card_le_card sub).trans (by rw [card_erase_of_mem hi]; omega)
        have h2 := (ih _ cT j (mem_union_right _ (mem_insert_self j N))).1
        have e : (T' ∪ insert j N).erase j = T' ∪ N := by rw [union_insert, erase_insert jT]
        rw [e] at h2
        rw [sum_insert hj]
        have h3 : 0 ≤ ew ρ d X₀ W (q (T' ∪ N)) := ew_nonneg hA fun X => (w.pos _ X).le
        have h4 := pd j
        have h5 := p0 j
        have h6 : 0 ≤ ∑ j ∈ N, prEnv ρ d X₀ (A j) := sum_nonneg fun j _ => p0 j
        have h7 : (1 - 2 * prEnv ρ d X₀ (A j)) * ew ρ d X₀ W (q (T' ∪ N)) ≤ ew ρ d X₀ W (q (T' ∪ insert j N)) := by
          refine le_trans (mul_le_mul_of_nonneg_right ?_ h3) h2
          nlinarith
        have h8 : (1 - 2 * prEnv ρ d X₀ (A j)) * ((1 - 2 * ∑ j ∈ N, prEnv ρ d X₀ (A j)) * ew ρ d X₀ W (q T')) ≤ (1 - 2 * prEnv ρ d X₀ (A j)) * ew ρ d X₀ W (q (T' ∪ N)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        nlinarith [mul_nonneg (mul_nonneg h5 h6) z0]
    have full : T' ∪ (T.erase i).filter (· ∈ Nb S i) = T.erase i := by
      ext x; rw [hT']; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact ⟨fun e => b (by rw [e]; exact nb_self i), a⟩
        · exact a
      · rintro ⟨a, b⟩
        by_cases c : x ∈ Nb S i
        · exact Or.inr ⟨⟨a, b⟩, c⟩
        · exact Or.inl ⟨b, c⟩
    have a1 := add _ (Subset.refl _)
    rw [full] at a1
    have s1 : ∑ j ∈ (T.erase i).filter (· ∈ Nb S i), prEnv ρ d X₀ (A j) ≤ δ :=
      (sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.1 hx).2) fun j _ _ => p0 j).trans (r.near i)
    have a2 : (1 - 2 * δ) * ew ρ d X₀ W (q T') ≤ ew ρ d X₀ W (q (T.erase i)) := le_trans (mul_le_mul_of_nonneg_right (by linarith) z0) a1
    -- adding i
    have a3 : ew ρ d X₀ W (q (T.erase i)) - ew ρ d X₀ W (fun X => if A i X then q T' X else 0) ≤ ew ρ d X₀ W (q T) := by
      unfold ew
      rw [← sum_sub_distrib]
      refine sum_le_sum fun X hX => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hA.full X hX).le
      beta_reduce
      by_cases h : A i X
      · rw [ite_eq_left h]
        have h1 := w.anti T' (T.erase i) X (by rw [← full]; exact subset_union_left)
        linarith [w.pos T X]
      · rw [ite_eq_right h, sub_zero, ← w.inert i (T.erase i) X h, insert_erase hi]
    have a4 := active hA r w i T
    rw [← hT'] at a4 ⊢
    have pi := p0 i
    have pi1 := pd i
    have z1 : 0 ≤ ew ρ d X₀ W (q (T.erase i)) := ew_nonneg hA fun X => (w.pos _ X).le
    have a5 : ew ρ d X₀ W (q T') ≤ (1 + 4 * δ) * ew ρ d X₀ W (q (T.erase i)) := by
      have b1 : 1 ≤ (1 + 4 * δ) * (1 - 2 * δ) := by nlinarith
      calc _ ≤ ((1 + 4 * δ) * (1 - 2 * δ)) * ew ρ d X₀ W (q T') := le_mul_of_one_le_left z0 b1
        _ = (1 + 4 * δ) * ((1 - 2 * δ) * ew ρ d X₀ W (q T')) := by ring
        _ ≤ _ := by gcongr
    have a6 : (1 + 2 * δ) * prEnv ρ d X₀ (A i) * ew ρ d X₀ W (q T') ≤ (1 + 8 * δ) * prEnv ρ d X₀ (A i) * ew ρ d X₀ W (q (T.erase i)) := by
      calc _ ≤ (1 + 2 * δ) * prEnv ρ d X₀ (A i) * ((1 + 4 * δ) * ew ρ d X₀ W (q (T.erase i))) := by gcongr
        _ = ((1 + 2 * δ) * (1 + 4 * δ)) * prEnv ρ d X₀ (A i) * ew ρ d X₀ W (q (T.erase i)) := by ring
        _ ≤ _ := by gcongr; nlinarith
    refine ⟨by linarith, ?_⟩
    have a7 : (1 + 2 * δ) * prEnv ρ d X₀ (A i) * ew ρ d X₀ W (q T') ≤ (1 + 2 * δ) * δ * ew ρ d X₀ W (q T') := by gcongr
    have a8 : 2 * δ * δ * ew ρ d X₀ W (q T') ≤ δ * ew ρ d X₀ W (q T') := by gcongr; nlinarith
    nlinarith

/-- The mean of the weight. -/
theorem weight_lower (hA : Admissible ρ d X₀ W k δ β) (r : Rare ρ d X₀ S A k δ β) (w : Weight ρ S A B q v) (T : Finset ι) :
    Real.exp (-((1 + 32 * δ) * ∑ i ∈ T, prEnv ρ d X₀ (A i))) ≤ ew ρ d X₀ W (q T) := by
  have hd := r.δ0
  have hd1 := r.δ1
  induction T using Finset.induction_on with
  | empty =>
    have : ew ρ d X₀ W (q ∅) = 1 := by unfold ew; simp only [w.one, mul_one]; exact hA.one
    rw [this]; simp
  | insert i T hi ih =>
    have h1 := (recursion hA r w _ (insert i T) le_rfl i (mem_insert_self i T)).1
    rw [erase_insert hi] at h1
    refine le_trans ?_ h1
    rw [sum_insert hi]
    obtain ⟨p, hp⟩ : ∃ p, p = prEnv ρ d X₀ (A i) := ⟨_, rfl⟩
    have p0 : 0 ≤ p := by rw [hp]; exact prEnv_nonneg _
    have pd : p ≤ δ := by
      rw [hp]
      exact (single_le_sum (f := fun j => prEnv ρ d X₀ (A j)) (fun j _ => prEnv_nonneg _) (nb_self i)).trans (r.near i)
    rw [← hp]
    have e : Real.exp (-((1 + 32 * δ) * p)) ≤ 1 - (1 + 8 * δ) * p := by
      have y1 : (1 + 8 * δ) * p < 1 := by nlinarith
      refine le_trans ?_ (BallsAbs.one_sub_exp y1)
      rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ (by linarith)]
      have b1 : (1 + 8 * δ) * p ≤ 2 * δ := by nlinarith
      have b2 : 1 + 8 * δ ≤ (1 + 32 * δ) * (1 - 2 * δ) := by nlinarith
      have b3 : (1 + 8 * δ) * p ≤ (1 + 32 * δ) * (1 - 2 * δ) * p := mul_le_mul_of_nonneg_right b2 p0
      have b4 : (1 + 32 * δ) * p * (1 - 2 * δ) ≤ (1 + 32 * δ) * p * (1 - (1 + 8 * δ) * p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    calc _ = Real.exp (-((1 + 32 * δ) * p)) * Real.exp (-((1 + 32 * δ) * ∑ i ∈ T, prEnv ρ d X₀ (A i))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul e ih (Real.exp_pos _).le (le_trans (Real.exp_pos _).le e)

/-- The share of the violations at one index. -/
theorem violation (hA : Admissible ρ d X₀ W k δ β) (r : Rare ρ d X₀ S A k δ β) (w : Weight ρ S A B q v) (hv : 0 ≤ v) (T : Finset ι) {i : ι} (hi : i ∈ T) :
    ew ρ d X₀ W (fun X => if B i X then q T X else 0) ≤ 2 * v * prEnv ρ d X₀ (A i) * ew ρ d X₀ W (q T) := by
  have hd := r.δ0
  have hd1 := r.δ1
  have h1 := active hA r w i T
  have h2 := (recursion hA r w _ T le_rfl i hi).2
  have p0 : 0 ≤ prEnv ρ d X₀ (A i) := prEnv_nonneg _
  have z0 : 0 ≤ ew ρ d X₀ W (q (T.filter (· ∉ Nb S i))) := ew_nonneg hA fun X => (w.pos _ X).le
  have h3 : ew ρ d X₀ W (fun X => if B i X then q T X else 0) ≤ v * ew ρ d X₀ W (fun X => if A i X then q (T.filter (· ∉ Nb S i)) X else 0) := by
    unfold ew; rw [mul_sum]
    refine sum_le_sum fun X hX => ?_
    have := (hA.full X hX).le
    beta_reduce
    by_cases b : B i X
    · rw [ite_eq_left b, ite_eq_left (w.sub i X b)]
      calc _ ≤ W X * (v * q (T.filter (· ∉ Nb S i)) X) := mul_le_mul_of_nonneg_left (w.hit i T X hi b) this
        _ = _ := by ring
    · rw [ite_eq_right b, mul_zero]
      refine mul_nonneg hv (mul_nonneg this ?_)
      split_ifs
      · exact (w.pos _ X).le
      · exact le_rfl
  have h4 : (1 + 2 * δ) * ew ρ d X₀ W (q (T.filter (· ∉ Nb S i))) ≤ 2 * ew ρ d X₀ W (q T) := by nlinarith
  calc _ ≤ v * ((1 + 2 * δ) * prEnv ρ d X₀ (A i) * ew ρ d X₀ W (q (T.filter (· ∉ Nb S i)))) := h3.trans (mul_le_mul_of_nonneg_left h1 hv)
    _ = v * prEnv ρ d X₀ (A i) * ((1 + 2 * δ) * ew ρ d X₀ W (q (T.filter (· ∉ Nb S i)))) := by ring
    _ ≤ v * prEnv ρ d X₀ (A i) * (2 * ew ρ d X₀ W (q T)) := by gcongr
    _ = _ := by ring

end BallsRows
