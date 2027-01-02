module

public import Review.BallsShapeProof.Final
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-! The two-block table and its many neighbors of small rank. -/

noncomputable section
namespace BallsBlk
open Finset Module
open scoped Classical
open BallsFill

variable {n r q : ℕ}

abbrev Ro (r q : ℕ) := Bool × Fin r × Fin (2 * q)
abbrev Co (r q : ℕ) := Bool × Fin (2 * (r * q))
abbrev Ch (r q : ℕ) := (Bool × Fin r → Finset (Fin (2 * q))) × (Fin r × Bool → Finset (Fin (2 * (r * q))))

def flip (P : Ch r q) (x : Ro r q) (c : Co r q) : Prop := x.2.2 ∈ P.1 (x.1, x.2.1) ∧ c.2 ∈ P.2 (x.2.1, c.1)

/-- Two diagonal blocks of ones, with the chosen rectangles turned over. -/
def tab (P : Ch r q) (x : Ro r q) (c : Co r q) : Bool := decide ((x.1 = c.1) ↔ ¬ flip P x c)

def choices (r q : ℕ) : Finset (Ch r q) :=
  (Fintype.piFinset fun _ => powersetCard q univ) ×ˢ (Fintype.piFinset fun _ => powersetCard (r * q) univ)

lemma mem_choices {P : Ch r q} : P ∈ choices r q ↔ (∀ s, #(P.1 s) = q) ∧ ∀ s, #(P.2 s) = r * q := by
  simp [choices, mem_powersetCard]

lemma card_choices : #(choices r q) = ((2 * q).choose q) ^ (2 * r) * ((2 * (r * q)).choose (r * q)) ^ (2 * r) := by
  unfold choices
  rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp [mul_comm]

lemma card_not {m : ℕ} (A : Finset (Fin m)) : #{x | x ∉ A} = m - #A := by
  have : (univ.filter fun x => x ∉ A) = Aᶜ := by ext; simp
  rw [this, card_compl, Fintype.card_fin]

lemma row_sum {P : Ch r q} (hP : P ∈ choices r q) (x : Ro r q) : #{c | tab P x c = true} = 2 * (r * q) := by
  obtain ⟨_, h2⟩ := mem_choices.1 hP
  obtain ⟨s, a, y⟩ := x
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.card_filter, ← Finset.card_filter]
  have e1 := h2 (a, true)
  have e2 := h2 (a, false)
  have n1 := card_not (P.2 (a, true))
  have n2 := card_not (P.2 (a, false))
  by_cases hy : y ∈ P.1 (s, a) <;> cases s <;> simp [tab, flip, hy, e1, e2, n1, n2] <;> omega

lemma col_sum {P : Ch r q} (hP : P ∈ choices r q) (c : Co r q) : #{x | tab P x c = true} = 2 * (r * q) := by
  obtain ⟨h1, _⟩ := mem_choices.1 hP
  obtain ⟨t, z⟩ := c
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  have : ∀ a : Fin r, (∑ y, if tab P (true, a, y) (t, z) = true then 1 else 0) + (∑ y, if tab P (false, a, y) (t, z) = true then 1 else 0) = 2 * q := by
    intro a
    rw [← Finset.card_filter, ← Finset.card_filter]
    have e1 := h1 (true, a)
    have e2 := h1 (false, a)
    have n1 := card_not (P.1 (true, a))
    have n2 := card_not (P.1 (false, a))
    by_cases hy : z ∈ P.2 (a, t) <;> cases t <;> simp [tab, flip, hy, e1, e2, n1, n2] <;> omega
  rw [Finset.sum_congr rfl fun a _ => this a]
  simp; ring

lemma count_comp {T : Type} [Fintype T] (e : Fin n ≃ T) (p : T → Prop) [DecidablePred p] : #{j | p (e j)} = #{c | p c} :=
  Finset.card_bij' (fun j _ => e j) (fun c _ => e.symm c) (by simp) (by simp) (by simp) (by simp)

def table (eR : Fin n ≃ Ro r q) (eC : Fin n ≃ Co r q) (P : Ch r q) : Table n := fun i j => tab P (eR i) (eC j)

lemma table_regular (eR : Fin n ≃ Ro r q) (eC : Fin n ≃ Co r q) {P : Ch r q} (hP : P ∈ choices r q) : Regular (table eR eC P) (2 * (r * q)) :=
  ⟨fun i => (count_comp eC fun c => tab P (eR i) c = true).trans (row_sum hP _),
    fun j => (count_comp eR fun x => tab P x (eC j) = true).trans (col_sum hP _)⟩

def base : Ro r q → Co r q → Bool := fun x c => decide (x.1 = c.1)

lemma base_regular (eR : Fin n ≃ Ro r q) (eC : Fin n ≃ Co r q) : Regular (fun i j => base (eR i) (eC j) : Table n) (2 * (r * q)) := by
  refine ⟨fun i => (count_comp eC fun c => base (eR i) c = true).trans ?_, fun j => (count_comp eR fun x => base x (eC j) = true).trans ?_⟩
  · rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    generalize (eR i) = x
    rcases x with ⟨s, _⟩
    cases s <;> simp [base]
  · rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    generalize (eC j) = x
    rcases x with ⟨s, _⟩
    cases s <;> simp [base] <;> ring

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma dec_congr (p : Prop) (h1 h2 : Decidable p) : (if @decide p h1 = true then (1 : ℝ) else 0) = if @decide p h2 = true then (1 : ℝ) else 0 := by
  cases Subsingleton.elim h1 h2; rfl

lemma entry (s t : Bool) (A B : Prop) (a : Fin r) : ((if decide (s = t ↔ ¬ (A ∧ B)) = true then (1 : ℝ) else 0) - if decide (s = t) = true then (1 : ℝ) else 0) =
    (if a = a ∧ A then sg s else 0) * (if B then - sg t else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> cases s <;> cases t <;> simp [hA, hB, sg]

lemma rank_le (eR : Fin n ≃ Ro r q) (eC : Fin n ≃ Co r q) (P : Ch r q) :
    (difference (table eR eC P) (fun i j => base (eR i) (eC j))).rank ≤ r := by
  have h : difference (table eR eC P) (fun i j => base (eR i) (eC j)) =
      (Matrix.of fun (i : Fin n) (a : Fin r) => if (eR i).2.1 = a ∧ (eR i).2.2 ∈ P.1 ((eR i).1, a) then sg (eR i).1 else 0) *
        (Matrix.of fun (a : Fin r) (j : Fin n) => if (eC j).2 ∈ P.2 (a, (eC j).1) then - sg (eC j).1 else 0) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (eR i).2.1]
    · simp only [difference, Matrix.of_apply, table, tab, base, flip]
      convert entry (eR i).1 (eC j).1 ((eR i).2.2 ∈ P.1 ((eR i).1, (eR i).2.1)) ((eC j).2 ∈ P.2 ((eR i).2.1, (eC j).1)) (eR i).2.1
      · exact dec_congr _ _ _
      · exact dec_congr _ _ _
      · simp
    · intro a _ ha
      simp only [Matrix.of_apply]
      rw [ite_eq_right (fun h => ha h.1.symm), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

lemma flip_iff {P Q : Ch r q} {x : Ro r q} {c : Co r q} (h : tab P x c = tab Q x c) : flip P x c ↔ flip Q x c := by
  unfold tab at h
  have := decide_eq_decide.1 h
  tauto

lemma table_inj (hr : 1 ≤ r) (hq : 1 ≤ q) (eR : Fin n ≃ Ro r q) (eC : Fin n ≃ Co r q) : Set.InjOn (table eR eC) (choices r q : Set (Ch r q)) := by
  intro P hP Q hQ h
  have key : ∀ x c, flip P x c ↔ flip Q x c := fun x c => by
    have := congrFun (congrFun h (eR.symm x)) (eC.symm c)
    simp only [table, Equiv.apply_symm_apply] at this
    exact flip_iff this
  have hrq : 1 ≤ r * q := Nat.mul_pos hr hq
  have half : ∀ P Q : Ch r q, P ∈ choices r q → (∀ x c, flip P x c ↔ flip Q x c) → (∀ s, P.1 s ⊆ Q.1 s) ∧ ∀ s, P.2 s ⊆ Q.2 s := by
    intro P Q hP key
    obtain ⟨h1, h2⟩ := mem_choices.1 hP
    constructor
    · rintro ⟨s, a⟩ y hy
      obtain ⟨z, hz⟩ : (P.2 (a, true)).Nonempty := card_pos.1 (by rw [h2]; omega)
      exact ((key (s, a, y) (true, z)).1 ⟨hy, hz⟩).1
    · rintro ⟨a, t⟩ z hz
      obtain ⟨y, hy⟩ : (P.1 (true, a)).Nonempty := card_pos.1 (by rw [h1]; omega)
      exact ((key (true, a, y) (t, z)).1 ⟨hy, hz⟩).2
  obtain ⟨a1, a2⟩ := half P Q (mem_coe.1 hP) key
  obtain ⟨b1, b2⟩ := half Q P (mem_coe.1 hQ) (fun x c => (key x c).symm)
  exact Prod.ext (funext fun s => (a1 s).antisymm (b1 s)) (funext fun s => (a2 s).antisymm (b2 s))

lemma central (m : ℕ) (N : ℝ) (hN : (2 * m + 1 : ℝ) ≤ N) : (2 : ℝ) ^ (2 * m) / N ≤ (2 * m).choose m := by
  have h1 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 : (4 : ℝ) ^ m ≤ (2 * m + 1) * (2 * m).choose m := by exact_mod_cast h1
  have hpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  rw [div_le_iff₀ hpos, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) ((2 * m).choose m))
  linarith

theorem many (r : ℕ) (hr : 1 ≤ r) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → 4 * r ∣ n → ∃ X : Table n, Regular X (n / 2) ∧
    Real.exp ((r + 1) * n * Real.log 2 - C * Real.log n) ≤ #(BallsShape.ball r (n / 2) X) := by
  refine ⟨8 * r, fun n hn hdvd => ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  have hd : n / 2 = 2 * (r * q) := by
    rw [hq, show 4 * r * q = 2 * (2 * (r * q)) by ring]; exact Nat.mul_div_cancel_left _ (by norm_num)
  have eR : Fin n ≃ Ro r q := Fintype.equivOfCardEq (by simp [hq]; ring)
  have eC : Fin n ≃ Co r q := Fintype.equivOfCardEq (by simp [hq]; ring)
  refine ⟨fun i j => base (eR i) (eC j), by rw [hd]; exact base_regular eR eC, ?_⟩
  rw [hd]
  have h1 : #(choices r q) ≤ #(BallsShape.ball r (2 * (r * q)) (fun i j => base (eR i) (eC j) : Table n)) :=
    Finset.card_le_card_of_injOn (table eR eC) (fun P hP => mem_coe.2 (mem_filter.2 ⟨mem_tables.2 (table_regular eR eC (mem_coe.1 hP)), rank_le eR eC P⟩))
      (table_inj hr hq1 eR eC)
  refine le_trans ?_ (by exact_mod_cast h1 : (#(choices r q) : ℝ) ≤ _)
  rw [card_choices]
  push_cast
  have hnR : (n : ℝ) = 4 * r * q := by exact_mod_cast hq
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hrq : (q : ℝ) ≤ r * q := le_mul_of_one_le_left (by linarith) hr'
  have hn4 : (2 : ℝ) ≤ n := by rw [hnR]; nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have c1 := central q ((n : ℝ) ^ 2) (by rw [hnR]; nlinarith)
  have c2 := central (r * q) ((n : ℝ) ^ 2) (by rw [hnR]; push_cast; nlinarith)
  have c3 := mul_le_mul (pow_le_pow_left₀ (by positivity) c1 (2 * r)) (pow_le_pow_left₀ (by positivity) c2 (2 * r)) (by positivity) (by positivity)
  refine le_trans (le_of_eq ?_) c3
  rw [Real.exp_sub]
  have e1 : Real.exp ((r + 1) * n * Real.log 2) = (2 : ℝ) ^ ((r + 1) * n) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ ((r + 1) * n) by positivity), Real.log_pow]; push_cast; rfl
  have e2 : Real.exp (8 * r * Real.log n) = (n : ℝ) ^ (8 * r) := by
    rw [← Real.exp_log (show (0 : ℝ) < (n : ℝ) ^ (8 * r) by positivity), Real.log_pow]; push_cast; rfl
  rw [e1, e2, div_pow, div_pow, div_mul_div_comm, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  · congr 1; rw [hq]; ring
  · congr 1; ring

/-! ### The union of the fibers -/

lemma choose_half (r t : ℕ) : (r + 1).choose t ≤ 2 ^ r := by
  cases t with
  | zero => simp [Nat.one_le_two_pow]
  | succ t =>
    rw [Nat.choose_succ_succ]
    have h := Nat.sum_range_choose r
    rw [← h]
    by_cases ht : t + 1 ≤ r
    · rw [← Finset.sum_pair (f := fun m => r.choose m) (show t ≠ t + 1 by omega)]
      exact Finset.sum_le_sum_of_subset (by intro x; simp; omega)
    · rw [Nat.choose_eq_zero_of_lt (show r < t + 1 by omega), add_zero]
      by_cases h2 : t ≤ r
      · exact Finset.single_le_sum (f := fun m => r.choose m) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

lemma fiber_half {d : ℕ} {X : Table n} (hX : Regular X d) {I : Finset (Fin n)} (hI : #I = r + 1) : #(rowFiber d I X) ≤ 2 ^ (r * n) := by
  rw [fiber_card hX]
  refine (card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod (g := fun _ => 2 ^ r) fun j _ => ?_).trans (by simp [pow_mul])
  rw [card_words, Fintype.card_coe, hI]; exact choose_half r _

theorem union_small {d : ℕ} {X : Table n} (hX : Regular X d) :
    #((BallsShape.ball r d X).filter fun Y => ∃ I : Finset (Fin n), #I = r + 1 ∧ (Y ∈ rowFiber d I X ∨ Y ∈ colFiber d I X)) ≤
      2 * n.choose (r + 1) * 2 ^ (r * n) := by
  have h1 : ((BallsShape.ball r d X).filter fun Y => ∃ I : Finset (Fin n), #I = r + 1 ∧ (Y ∈ rowFiber d I X ∨ Y ∈ colFiber d I X)) ⊆
      (powersetCard (r + 1) univ).biUnion fun I => rowFiber d I X ∪ colFiber d I X := by
    intro Y hY
    obtain ⟨_, I, hI, h⟩ := mem_filter.1 hY
    exact mem_biUnion.2 ⟨I, mem_powersetCard.2 ⟨subset_univ _, hI⟩, mem_union.2 h⟩
  refine (Finset.card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (2 * 2 ^ (r * n)) fun I hI => ?_).trans (le_of_eq ?_))
  · have hI := (mem_powersetCard.1 hI).2
    have a := fiber_half hX hI
    have b := fiber_half (regular_transpose hX) hI
    rw [← colFiber_card] at b
    exact (card_union_le _ _).trans (by omega)
  · rw [card_powersetCard, card_univ, Fintype.card_fin]; ring

end BallsBlk
