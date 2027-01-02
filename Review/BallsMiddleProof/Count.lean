module

public import Review.BallsSwitchProof.Count
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Balanced subsets of a signed set: omitting lines, adding lines, avoiding a matching -/

noncomputable section
namespace BallsMid
open Finset BallsSw
open scoped Classical

variable {γ : Type}

/-- The balanced subsets. -/
def sb (s : γ → Bool) (P : Finset γ) : Finset (Finset γ) := {R ∈ P.powerset | Bal s R}

lemma mem_sb {s : γ → Bool} {P R : Finset γ} : R ∈ sb s P ↔ R ⊆ P ∧ Bal s R := by simp [sb]

lemma card_split (s : γ → Bool) (P : Finset γ) (e : Bool) :
    #{i ∈ P | s i = e} + #{i ∈ P | s i = !e} = #P := by
  rw [← card_filter_add_card_filter_not (s := P) (fun i => s i = e)]
  congr 2; ext i; cases s i <;> cases e <;> simp

lemma sb_card (s : γ → Bool) (P : Finset γ) (e : Bool) :
    #(sb s P) = (#P).choose #{i ∈ P | s i = e} := by
  have h0 : #(sb s P) = (#P).choose #{i ∈ P | s i = false} := by
    rw [← card_powersetCard]
    set T := {i ∈ P | s i = false} with hT
    have hTS : T ⊆ P := filter_subset _ _
    have key (R : Finset γ) (hR : R ⊆ P) : Bal s R ↔ #(symmDiff R T) = #T := by
      have e1 : symmDiff R T = {i ∈ R | s i = true} ∪ (T \ {i ∈ R | s i = false}) := by
        ext i
        have := @hR i
        cases hs : s i <;> simp [mem_symmDiff, hT, hs] <;> tauto
      have d : Disjoint {i ∈ R | s i = true} (T \ {i ∈ R | s i = false}) := by
        rw [disjoint_left]; intro i hi hj
        simp [hT] at hi hj; simp [hi.2] at hj
      have sub : {i ∈ R | s i = false} ⊆ T := filter_subset_filter _ hR
      have := card_le_card sub
      rw [e1, card_union_of_disjoint d, card_sdiff_of_subset sub]
      unfold Bal; omega
    have sdl {A B : Finset γ} (hA : A ⊆ P) (hB : B ⊆ P) : symmDiff A B ⊆ P := by
      intro i hi; rw [mem_symmDiff] at hi; rcases hi with hi | hi
      exacts [hA hi.1, hB hi.1]
    refine card_bij' (fun R _ => symmDiff R T) (fun R _ => symmDiff R T) ?_ ?_ ?_ ?_
    · intro R hR
      rw [mem_sb] at hR
      exact mem_powersetCard.mpr ⟨sdl hR.1 hTS, (key R hR.1).mp hR.2⟩
    · intro R hR
      rw [mem_powersetCard] at hR
      have h : symmDiff R T ⊆ P := sdl hR.1 hTS
      rw [mem_sb, key _ h, symmDiff_symmDiff_cancel_right]
      exact ⟨h, hR.2⟩
    · intro R _; exact symmDiff_symmDiff_cancel_right _ _
    · intro R _; exact symmDiff_symmDiff_cancel_right _ _
  cases e
  · exact h0
  · rw [h0]
    have := card_split s P true
    simp only [Bool.not_true] at this
    rw [← this, Nat.choose_symm_add]

lemma sb_pos (s : γ → Bool) (P : Finset γ) : 0 < #(sb s P) :=
  card_pos.mpr ⟨∅, mem_sb.mpr ⟨empty_subset _, by simp [Bal]⟩⟩

lemma choose_omit {α : ℝ} {m c : ℕ} (hc : α * m ≤ c) (hα1 : α ≤ 1) : ∀ k : ℕ, k + c ≤ m →
    ((m - k).choose c : ℝ) ≤ (1 - α) ^ k * m.choose c := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have ih := ih (by omega)
    obtain ⟨t, ht⟩ : ∃ t, m - k = t + 1 := ⟨m - k - 1, by omega⟩
    rw [show m - (k + 1) = t by omega]
    rw [ht] at ih
    have e := Nat.choose_mul_succ_eq t c
    have e' : (t.choose c : ℝ) * (t + 1) = ((t + 1).choose c : ℝ) * (t + 1 - c) := by
      have : c ≤ t + 1 := by omega
      have := congrArg (Nat.cast (R := ℝ)) e
      push_cast [Nat.cast_sub ‹c ≤ t + 1›] at this; exact this
    have ct : α * (t + 1) ≤ c := by
      rcases le_or_gt α 0 with h0 | h0
      · nlinarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c), (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ h0.le) hc
        have : t + 1 ≤ m := by omega
        exact_mod_cast this
    have pos : (0 : ℝ) < t + 1 := by positivity
    have st : (t.choose c : ℝ) ≤ (1 - α) * (t + 1).choose c := by
      refine le_of_mul_le_mul_right ?_ pos
      rw [e']
      have : (0 : ℝ) ≤ (t + 1).choose c := Nat.cast_nonneg _
      nlinarith
    calc (t.choose c : ℝ) ≤ (1 - α) * (t + 1).choose c := st
      _ ≤ (1 - α) * ((1 - α) ^ k * m.choose c) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by ring

/-- Omitting specified lines of one sign. -/
lemma omission {α : ℝ} (hα1 : α ≤ 1) (s : γ → Bool) {P K : Finset γ} (hK : K ⊆ P) (e : Bool)
    (hs : ∀ i ∈ K, s i = e) (h : α * #P ≤ #{i ∈ P | s i = !e}) :
    (#{R ∈ sb s P | Disjoint R K} : ℝ) ≤ (1 - α) ^ #K * #(sb s P) := by
  have e1 : {R ∈ sb s P | Disjoint R K} = sb s (P \ K) := by
    ext R; simp only [mem_filter, mem_sb, subset_sdiff]; tauto
  have e2 : {i ∈ P \ K | s i = !e} = {i ∈ P | s i = !e} := by
    ext i
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, fun hk => by rw [hs i hk] at c; cases e <;> simp at c⟩, c⟩
  rw [e1, sb_card s (P \ K) (!e), sb_card s P (!e), e2, card_sdiff_of_subset hK]
  refine choose_omit h hα1 _ ?_
  rw [← e2, ← card_sdiff_add_card_eq_card hK, add_comm]
  exact Nat.add_le_add_right (card_filter_le _ _) _

/-- One more line. -/
lemma sb_insert (s : γ → Bool) {P : Finset γ} {v : γ}
    (hP : v ∉ P → #P + 1 ≤ 32 * #{i ∈ P | s i = s v}) :
    #(sb s (insert v P)) ≤ 32 * #(sb s P) := by
  by_cases hv : v ∈ P
  · rw [insert_eq_of_mem hv]; omega
  · have hP := hP hv
    set β := #{i ∈ P | s i = s v}
    have e2 : {i ∈ insert v P | s i = !(s v)} = {i ∈ P | s i = !(s v)} := by
      rw [filter_insert, if_neg (by simp)]
    rw [sb_card s _ (!(s v)), sb_card s P (!(s v)), e2, card_insert_of_notMem hv]
    have hc := card_split s P (s v)
    set c := #{i ∈ P | s i = !(s v)}
    have e := Nat.choose_mul_succ_eq (#P) c
    have hp : 0 < #P + 1 := by omega
    have h1 : β ≤ #P + 1 - c := by omega
    have : (#P + 1).choose c * (#P + 1) ≤ 32 * (#P).choose c * (#P + 1) := by
      calc _ ≤ (#P + 1).choose c * (32 * β) := Nat.mul_le_mul_left _ hP
        _ ≤ (#P + 1).choose c * (32 * (#P + 1 - c)) := by gcongr
        _ = 32 * ((#P + 1).choose c * (#P + 1 - c)) := by ring
        _ = _ := by rw [← e]; ring
    exact Nat.le_of_mul_le_mul_right this hp

/-- Avoiding both ends of every edge of a matching with one pair of signs. -/
lemma matching {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : γ → Bool) {P Q : Finset γ} (e e' : Bool)
    {M : Finset (γ × γ)} (i1 : Set.InjOn Prod.fst (M : Set (γ × γ)))
    (i2 : Set.InjOn Prod.snd (M : Set (γ × γ)))
    (hM : ∀ m ∈ M, m.1 ∈ P ∧ m.2 ∈ Q ∧ s m.1 = e ∧ s m.2 = e')
    (hP : α * #P ≤ #{i ∈ P | s i = !e}) (hQ : α * #Q ≤ #{i ∈ Q | s i = !e'}) :
    (#{p ∈ sb s P ×ˢ sb s Q | ∀ m ∈ M, ¬ (m.1 ∈ p.1 ∧ m.2 ∈ p.2)} : ℝ) ≤
      (1 - α ^ 2) ^ #M * (#(sb s P) * #(sb s Q)) := by
  have a1 : (0 : ℝ) ≤ 1 - α := by linarith
  have st (R : Finset γ) : (#{T ∈ sb s Q | ∀ m ∈ M, ¬ (m.1 ∈ R ∧ m.2 ∈ T)} : ℝ) ≤
      (∏ m ∈ M, ((if m.1 ∉ R then α else 0) + (1 - α))) * #(sb s Q) := by
    have h := omission hα1 s (P := Q) (K := {m ∈ M | m.1 ∈ R}.image Prod.snd) (by
      intro x hx; simp only [mem_image, mem_filter] at hx
      obtain ⟨m, hm, rfl⟩ := hx; exact (hM m hm.1).2.1) e' (by
      intro x hx; simp only [mem_image, mem_filter] at hx
      obtain ⟨m, hm, rfl⟩ := hx; exact (hM m hm.1).2.2.2) hQ
    rw [card_image_of_injOn (i2.mono (by intro x hx; simp at hx ⊢; exact hx.1))] at h
    have e1 : ∏ m ∈ M, ((if m.1 ∉ R then α else 0) + (1 - α)) =
        (1 - α) ^ #{m ∈ M | m.1 ∈ R} := by
      rw [← prod_const, prod_filter]
      refine prod_congr rfl fun m _ => ?_
      by_cases hm : m.1 ∈ R <;> simp [hm]
    rw [e1]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
    intro T hT
    simp only [mem_filter] at hT ⊢
    refine ⟨hT.1, disjoint_left.mpr fun x hx hx' => ?_⟩
    simp only [mem_image, mem_filter] at hx'
    obtain ⟨m, hm, rfl⟩ := hx'
    exact hT.2 m hm.1 ⟨hm.2, hx⟩
  have c1 : (#{p ∈ sb s P ×ˢ sb s Q | ∀ m ∈ M, ¬ (m.1 ∈ p.1 ∧ m.2 ∈ p.2)} : ℝ) =
      ∑ R ∈ sb s P, (#{T ∈ sb s Q | ∀ m ∈ M, ¬ (m.1 ∈ R ∧ m.2 ∈ T)} : ℝ) := by
    rw [card_filter, sum_product]; push_cast
    refine sum_congr rfl fun R _ => ?_
    rw [card_filter]; push_cast; rfl
  have c2 (K : Finset (γ × γ)) (hK : K ∈ M.powerset) :
      ∑ R ∈ sb s P, ∏ m ∈ K, (if m.1 ∉ R then α else 0) ≤
        (∏ m ∈ K, (α * (1 - α))) * #(sb s P) := by
    rw [mem_powerset] at hK
    have h := omission hα1 s (P := P) (K := K.image Prod.fst) (by
      intro x hx; simp only [mem_image] at hx
      obtain ⟨m, hm, rfl⟩ := hx; exact (hM m (hK hm)).1) e (by
      intro x hx; simp only [mem_image] at hx
      obtain ⟨m, hm, rfl⟩ := hx; exact (hM m (hK hm)).2.2.1) hP
    rw [card_image_of_injOn (i1.mono (by exact_mod_cast hK))] at h
    rw [prod_const, mul_pow, mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (pow_nonneg hα0 _))
    rw [card_filter]; push_cast; rw [mul_sum]
    refine sum_congr rfl fun R _ => ?_
    by_cases hd : Disjoint R (K.image Prod.fst)
    · rw [if_pos hd, mul_one, ← prod_const]
      refine prod_congr rfl fun m hm => if_pos fun hR => ?_
      exact disjoint_left.mp hd hR (mem_image_of_mem _ hm)
    · rw [if_neg hd, mul_zero]
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hd
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx'
      exact prod_eq_zero hm (by simp [hx])
  rw [c1]
  calc _ ≤ ∑ R ∈ sb s P, (∏ m ∈ M, ((if m.1 ∉ R then α else 0) + (1 - α))) * #(sb s Q) :=
        sum_le_sum fun R _ => st R
    _ = (∑ K ∈ M.powerset, (∑ R ∈ sb s P, ∏ m ∈ K, (if m.1 ∉ R then α else 0)) *
          ∏ m ∈ M \ K, (1 - α)) * #(sb s Q) := by
        rw [← sum_mul]; congr 1
        simp_rw [prod_add, sum_mul]
        rw [sum_comm]
    _ ≤ (∑ K ∈ M.powerset, ((∏ m ∈ K, (α * (1 - α))) * #(sb s P)) *
          ∏ m ∈ M \ K, (1 - α)) * #(sb s Q) := by
        refine mul_le_mul_of_nonneg_right (sum_le_sum fun K hK => ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right (c2 K hK) (prod_nonneg fun _ _ => a1)
    _ = (∏ m ∈ M, (α * (1 - α) + (1 - α))) * (#(sb s P) * #(sb s Q)) := by
        rw [prod_add, sum_mul, sum_mul]
        refine sum_congr rfl fun K _ => by ring
    _ = _ := by rw [prod_const]; congr 2; ring

end BallsMid
