module

public import Review.BallsSliceProof.Covar
public import Review.BallsSliceProof.Law

@[expose] public section

/-! # Words with given totals and row sums, as cells -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsSlice
open Finset MeasureTheory
open BallsNormal (lam chi lam_pos lam_sum orthogonal res coef Nonaffine gauss)
open scoped Classical

variable {S Γ : Type} [Fintype S] {r : S → Γ}

def likes (r : S → Γ) : Setoid (Finset S) := ⟨Like r, Like.refl, Like.symm, Like.trans⟩
def Cl (r : S → Γ) : Type := Quotient (likes r)
instance : Fintype (Cl r) := inferInstanceAs (Fintype (Quotient (likes r)))
def kd (r : S → Γ) (x : Finset S) : Cl r := Quotient.mk (likes r) x
lemma kd_rep (c : Cl r) : ∃ y, kd r y = c := Quotient.exists_rep c
lemma kd_eq {x y : Finset S} : kd r x = kd r y ↔ Like r x y := Quotient.eq (r := likes r)

/-- One position in every group. -/
def top (r : S → Γ) (i : S) : S := (⟨i, rfl⟩ : ∃ j, r j = r i).choose
lemma top_group (i : S) : r (top r i) = r i := (⟨i, rfl⟩ : ∃ j, r j = r i).choose_spec
lemma top_same {i j : S} (e : r i = r j) : top r i = top r j := by unfold top; simp only [e]
lemma top_top (i : S) : top r (top r i) = top r i := top_same (top_group i)
def tops (r : S → Γ) : Finset S := {i | top r i = i}
lemma top_mem (i : S) : top r i ∈ tops r := by simp [tops, top_top]

def many (r : S → Γ) (x : Finset S) : ℕ := #{y | Like r x y}
lemma many_pos (x : Finset S) : (0 : ℝ) < many r x := prof_pos r x
lemma many_inv {x y : Finset S} (e : Like r x y) : many r x = many r y := by
  unfold many; congr 1; exact filter_congr fun z _ => ⟨fun a => e.symm.trans a, fun a => e.trans a⟩
def q (r : S → Γ) (x : Finset S) : ℝ := (many r x : ℝ)⁻¹
lemma q_pos (x : Finset S) : 0 < q r x := inv_pos.2 (many_pos x)

lemma like_single {i j : S} (e : r i = r j) : Like r {i} {j} := by
  intro g; rw [filter_singleton, filter_singleton, e]; split_ifs <;> simp

lemma single_like {i : S} {x : Finset S} (e : Like r {i} x) : ∃ j, x = {j} ∧ r j = r i := by
  have c : #x = 1 := (like_card e).trans (card_singleton i)
  obtain ⟨j, rfl⟩ := card_eq_one.1 c
  refine ⟨j, rfl, ?_⟩
  have := e (r i)
  rw [filter_singleton, filter_singleton, ite_eq_left rfl] at this
  by_contra hh
  rw [ite_eq_right hh] at this; simp at this

lemma ref_exists (c : Cl r) : ∃ x, kd r x = c ∧ ∀ i, c = kd r {i} → x = {top r i} := by
  by_cases h : ∃ i, c = kd r {i}
  · obtain ⟨i, rfl⟩ := h
    refine ⟨{top r i}, kd_eq.2 (like_single (top_group i)), fun j hj => ?_⟩
    obtain ⟨k, hk, hk2⟩ := single_like (kd_eq.1 hj)
    rw [singleton_inj] at hk; subst hk
    rw [top_same hk2]
  · obtain ⟨x, rfl⟩ := kd_rep c
    exact ⟨x, rfl, fun i hi => absurd ⟨i, hi⟩ h⟩
def ref (r : S → Γ) (c : Cl r) : Finset S := (ref_exists c).choose
lemma ref_kd (c : Cl r) : kd r (ref r c) = c := (ref_exists c).choose_spec.1
lemma ref_single (i : S) : ref r (kd r {i}) = {top r i} := (ref_exists _).choose_spec.2 i rfl

abbrev Kept (r : S → Γ) := {i : S // i ∉ tops r}
def cons (r : S → Γ) (i : Kept r) (x : Finset S) : ℤ := if i.1 ∈ x then 1 else 0

lemma good : BallsCell.Good (kd r) (ref r) (cons r) (fun i => {i.1}) := by
  refine ⟨ref_kd, fun i j => ?_⟩
  unfold BallsCell.red cons
  rw [ref_single]
  have : i.1 ∉ ({top r j.1} : Finset S) := fun h => i.2 (by rw [mem_singleton.1 h]; exact top_mem _)
  rw [ite_eq_right this, sub_zero]
  simp only [mem_singleton, Subtype.ext_iff]

variable {n d : ℕ}

/-- The words of the environment of y₀ with the row sums d. -/
def fam (r : S → Γ) (d : ℕ) (y₀ : Fin n → Finset S) : Finset (Fin n → Finset S) :=
  {y | (∀ j, Like r (y₀ j) (y j)) ∧ ∀ i, #{j | i ∈ y j} = d}

lemma times_sum (ω : Fin n → Finset S) (F : Finset S → ℝ) : ∑ x, F x * (BallsNormal.times ω x : ℝ) = ∑ j, F (ω j) := by
  rw [← sum_fiberwise univ ω]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul, mul_comm]
  unfold BallsNormal.times; congr!

lemma cons_sum (ω : Fin n → Finset S) (i : Kept r) : ∑ x, cons r i x * (BallsNormal.times ω x : ℤ) = #{j | i.1 ∈ ω j} := by
  have := times_sum ω fun x => if i.1 ∈ x then (1 : ℝ) else 0
  have e : ((∑ x, cons r i x * (BallsNormal.times ω x : ℤ) : ℤ) : ℝ) = ((#{j | i.1 ∈ ω j} : ℤ) : ℝ) := by
    push_cast
    rw [card_filter]; push_cast
    rw [← this]; refine sum_congr rfl fun x _ => ?_
    unfold cons; split_ifs <;> simp
  exact_mod_cast e

/-- The group totals of the row sums. -/
lemma group_sum {y y' : Fin n → Finset S} (e : ∀ j, Like r (y j) (y' j)) (i : S) :
    ∑ k with r k = r i, #{j | k ∈ y j} = ∑ k with r k = r i, #{j | k ∈ y' j} := by
  have : ∀ y : Fin n → Finset S, ∑ k with r k = r i, #{j | k ∈ y j} = ∑ j, #{k ∈ y j | r k = r i} := by
    intro y
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_filter, ← card_filter, filter_filter]; congr 1; ext k; simp [and_comm]
  rw [this, this]; exact sum_congr rfl fun j _ => e j _

lemma fam_iff {y₀ : Fin n → Finset S} (h₀ : ∀ i, #{j | i ∈ y₀ j} = d) (y : Fin n → Finset S) :
    y ∈ fam r d y₀ ↔ (∀ i, ∑ x, cons r i x * (BallsNormal.times y x : ℤ) = (d : ℤ)) ∧ ∀ j, kd r (y j) = kd r (y₀ j) := by
  unfold fam
  simp only [mem_filter, mem_univ, true_and, cons_sum, kd_eq]
  constructor
  · rintro ⟨a, b⟩; exact ⟨fun i => by rw [b], fun j => (a j).symm⟩
  · rintro ⟨a, b⟩
    refine ⟨fun j => (b j).symm, fun i => ?_⟩
    have a' : ∀ i, i ∉ tops r → #{j | i ∈ y j} = d := fun i hi => by exact_mod_cast a ⟨i, hi⟩
    by_cases hi : i ∈ tops r
    swap
    · exact a' i hi
    have g := group_sum (r := r) b i
    simp only [h₀] at g
    have mi : i ∈ (univ.filter fun k => r k = r i) := by simp
    rw [← add_sum_erase _ _ mi, ← add_sum_erase _ (fun _ => d) mi] at g
    have : ∑ k ∈ (univ.filter fun k => r k = r i).erase i, #{j | k ∈ y j} = ∑ k ∈ (univ.filter fun k => r k = r i).erase i, d := by
      refine sum_congr rfl fun k hk => a' k fun hk2 => ?_
      obtain ⟨k1, k2⟩ := mem_erase.1 hk
      refine k1 ?_
      have e1 := (mem_filter.1 hk2).2
      have e2 := (mem_filter.1 hi).2
      rw [← e1, ← e2]; exact top_same (mem_filter.1 k2).2
    rw [this] at g; omega

lemma cond_fam {y₀ : Fin n → Finset S} (h₀ : ∀ i, #{j | i ∈ y₀ j} = d) (E : (Finset S → ℕ) → Prop) :
    BallsCell.cond (fun j => kd r (y₀ j)) (kd r) (q r) (cons r) (fun _ => (d : ℤ)) E = (#{y ∈ fam r d y₀ | E (BallsNormal.times y)} : ℝ) / #(fam r d y₀) := by
  set c : ℝ := ∏ j, q r (y₀ j)
  have c0 : 0 < c := prod_pos fun j _ => q_pos _
  have key : ∀ E : (Finset S → ℕ) → Prop, ∑ ω : Fin n → Finset S with (∀ i, ∑ x, cons r i x * (BallsNormal.times ω x : ℤ) = (d : ℤ)) ∧ E (BallsNormal.times ω),
      BallsCell.chance (fun j => kd r (y₀ j)) (kd r) (q r) ω = c * #{y ∈ fam r d y₀ | E (BallsNormal.times y)} := by
    intro E
    have ch : ∀ ω, BallsCell.chance (fun j => kd r (y₀ j)) (kd r) (q r) ω = if ∀ j, kd r (ω j) = kd r (y₀ j) then c else 0 := by
      intro ω
      unfold BallsCell.chance
      by_cases h : ∀ j, kd r (ω j) = kd r (y₀ j)
      · rw [ite_eq_left h, ite_eq_left h]
        exact prod_congr rfl fun j _ => by unfold q; rw [many_inv (kd_eq.1 (h j))]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [sum_congr rfl fun ω _ => ch ω, ← sum_filter, filter_filter, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr ?_ fun ω hω => rfl
    ext ω; simp only [mem_filter, mem_univ, true_and, fam_iff h₀]; tauto
  have t := key fun _ => True
  simp only [and_true, filter_true] at t
  unfold BallsCell.cond
  dsimp only
  have e : ∀ (a b a' b' : ℝ), a = c * a' → b = c * b' → a / b = a' / b' := by rintro _ _ a' b' rfl rfl; exact mul_div_mul_left _ _ c0.ne'
  refine e _ _ _ _ ?_ ?_
  · convert key E
  · convert t

/-- Means over a class. -/
lemma class_mean {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {F F' : Finset S → ℝ} (inv : Inv r F') (H : ∀ {W : Finset S → ℝ}, Inv r W → ∑ x, lam p x * (W x * F' x) = ∑ x, lam p x * (W x * F x))
    (y : Finset S) : ∑ x with Like r y x, q r x * F x = F' y := by
  have w : Inv r (fun x => if Like r y x then (1 : ℝ) else 0) := fun a b e => by
    change (if _ then _ else _) = if _ then _ else _
    by_cases h : Like r y a
    · rw [ite_eq_left h, ite_eq_left (h.trans e)]
    · rw [ite_eq_right h, ite_eq_right fun h2 => h (h2.trans e.symm)]
  have := H w
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ← sum_filter] at this
  have lc : ∀ x ∈ (univ.filter fun x => Like r y x), lam p x = lam p y := fun x hx => by
    rw [BallsNormal.lam_eq, BallsNormal.lam_eq, like_card (mem_filter.1 hx).2]
  have l0 := lam_pos p0 p1 y
  rw [sum_congr rfl fun x hx => by rw [lc x hx, ← inv _ _ (mem_filter.1 hx).2], sum_const, nsmul_eq_mul,
    sum_congr rfl fun x hx => by rw [lc x hx], ← mul_sum] at this
  have m0 := many_pos (r := r) y
  rw [sum_congr rfl fun x hx => by unfold q; rw [← many_inv (mem_filter.1 hx).2], ← mul_sum]
  have : (many r y : ℝ) * F' y = ∑ x with Like r y x, F x := by
    have h2 : lam p y * (many r y * F' y) = lam p y * ∑ x with Like r y x, F x := by rw [← this]; unfold many; ring
    exact mul_left_cancel₀ l0.ne' h2
  rw [← this]; field_simp

lemma mean_sum (y₀ : Fin n → Finset S) (F : Finset S → ℝ) :
    ∑ x, F x * BallsCell.mean (fun j => kd r (y₀ j)) (kd r) (q r) x = ∑ j, ∑ x with Like r (y₀ j) x, q r x * F x := by
  unfold BallsCell.mean BallsCell.size
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [card_filter]; push_cast
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [kd_eq]; split_ifs <;> simp [mul_comm]

lemma q_sum (c : Cl r) : ∑ x with kd r x = c, q r x = 1 := by
  obtain ⟨y, rfl⟩ := kd_rep c
  have : (univ.filter fun x => kd r x = kd r y) = univ.filter fun x => Like r y x :=
    filter_congr fun x _ => ⟨fun h => (kd_eq.1 h).symm, fun h => (kd_eq.2 h.symm)⟩
  rw [this, sum_congr rfl fun x hx => by unfold q; rw [← many_inv (mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (many_pos y).ne'

end BallsSlice
