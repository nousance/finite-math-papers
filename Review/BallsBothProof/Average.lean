module

public import Review.BallsTiltProof.DisjointTilt
public import Review.BallsGroupsProof.Answer
public import Mathlib.Data.Int.CardIntervalMod

@[expose] public section

/-! Averages over the environments, and groups for the rows outside a given set. -/

noncomputable section
namespace BallsRows
open Finset Filter Topology
open scoped Classical

variable {n : ℕ} {G : Type} [Fintype G] {ρ : Fin n → Option G} {d : ℕ}

lemma same_refl (X : Table n) : Same ρ X X := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma same_symm {X Y : Table n} (h : Same ρ X Y) : Same ρ Y X := ⟨fun i hi => (h.1 i hi).symm, fun g j => (h.2 g j).symm⟩
lemma same_trans {X Y Z : Table n} (h : Same ρ X Y) (h' : Same ρ Y Z) : Same ρ X Z := ⟨fun i hi => (h.1 i hi).trans (h'.1 i hi), fun g j => (h.2 g j).trans (h'.2 g j)⟩

lemma env_eq {X Y : Table n} (h : X ∈ env ρ d Y) : env ρ d X = env ρ d Y := by
  have h := (mem_filter.1 h).2
  unfold env
  ext Z; simp only [mem_filter]
  exact and_congr_right fun _ => ⟨fun h' => same_trans h h', fun h' => same_trans (same_symm h) h'⟩

lemma env_self {X : Table n} (h : X ∈ tables n d) : X ∈ env ρ d X := mem_filter.2 ⟨h, same_refl X⟩

/-- The mean over the tables is the mean of the means over the environments. -/
lemma average (ρ : Fin n → Option G) (F : Table n → ℝ) : ∑ X₀ ∈ tables n d, (∑ X ∈ env ρ d X₀, F X) / #(env ρ d X₀) = ∑ X ∈ tables n d, F X := by
  have h1 : ∑ X₀ ∈ tables n d, (∑ X ∈ env ρ d X₀, F X) / #(env ρ d X₀) = ∑ X₀ ∈ tables n d, ∑ X ∈ env ρ d X₀, F X / #(env ρ d X) := by
    refine sum_congr rfl fun X₀ _ => ?_
    rw [sum_div]; exact sum_congr rfl fun X hX => by rw [env_eq hX]
  rw [h1, sum_comm' (t' := tables n d) (s' := fun X => env ρ d X) (by
    intro X Y; unfold env; simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, same_symm h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, same_symm h.1.2⟩⟩)]
  refine sum_congr rfl fun X hX => ?_
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀]
  have : 0 < #(env ρ d X) := card_pos.2 ⟨X, env_self hX⟩
  positivity

/-- The number of tables of S with the property E. -/
def cnt (S : Finset (Table n)) (E : Table n → Prop) : ℝ := #{X ∈ S | E X}

lemma mem_f {S : Finset (Table n)} {E : Table n → Prop} {_ : DecidablePred E} {X : Table n} : X ∈ S.filter E ↔ X ∈ S ∧ E X := mem_filter

lemma sum_ind (S : Finset (Table n)) (E : Table n → Prop) [DecidablePred E] : ∑ X ∈ S, (if E X then (1 : ℝ) else 0) = cnt S E := by
  unfold cnt
  rw [card_filter]; push_cast; congr!

/-- An inequality on all good environments. -/
lemma average_le (ρ : Fin n → Option G) {F H : Table n → ℝ} {c : ℝ} (hF : ∀ X, F X ≤ 1) (hH : ∀ X, 0 ≤ H X) (hc : 0 ≤ c) (good : Table n → Prop)
    (h : ∀ X₀ ∈ tables n d, good X₀ → ∑ X ∈ env ρ d X₀, F X ≤ c * ∑ X ∈ env ρ d X₀, H X) :
    ∑ X ∈ tables n d, F X ≤ c * ∑ X ∈ tables n d, H X + cnt (tables n d) (fun X => ¬ good X) := by
  rw [← average ρ F, ← average ρ H, mul_sum, ← sum_ind, ← sum_add_distrib]
  refine sum_le_sum fun X₀ h₀ => ?_
  have p : (0 : ℝ) < #(env ρ d X₀) := by exact_mod_cast card_pos.2 ⟨X₀, env_self h₀⟩
  have q : 0 ≤ c * ((∑ X ∈ env ρ d X₀, H X) / #(env ρ d X₀)) := mul_nonneg hc (div_nonneg (sum_nonneg fun X _ => hH X) p.le)
  by_cases g : good X₀
  · rw [ite_eq_right (not_not.2 g), add_zero, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h X₀ h₀ g) p.le
  · rw [ite_eq_left g]
    have : (∑ X ∈ env ρ d X₀, F X) / #(env ρ d X₀) ≤ 1 := by
      rw [div_le_one p]
      calc _ ≤ ∑ X ∈ env ρ d X₀, (1 : ℝ) := sum_le_sum fun X _ => hF X
        _ = _ := by simp
    linarith

/-- The rows outside J can be divided into groups of K or K + 1 rows. -/
lemma groups_exist {K : ℕ} (hK : 0 < K) (J : Finset (Fin n)) (hJ : K * K + #J ≤ n) :
    ∃ (q : ℕ) (ρ : Fin n → Option (Fin q)), (∀ g, size ρ g = K ∨ size ρ g = K + 1) ∧ ∀ i, ρ i = none ↔ i ∈ J := by
  obtain ⟨m, hm⟩ : ∃ m, m = #Jᶜ := ⟨_, rfl⟩
  have m1 : K * K ≤ m := by rw [hm, card_compl, Fintype.card_fin]; omega
  obtain ⟨q, hq⟩ : ∃ q, q = m / K := ⟨_, rfl⟩
  have q1 : K ≤ q := by rw [hq]; exact (Nat.le_div_iff_mul_le hK).2 m1
  have q0 : 0 < q := by omega
  let e : {i // i ∈ Jᶜ} ≃ Fin m := Jᶜ.equivFinOfCardEq hm.symm
  let ρ : Fin n → Option (Fin q) := fun i => if h : i ∈ Jᶜ then some ⟨(e ⟨i, h⟩).val % q, Nat.mod_lt _ q0⟩ else none
  refine ⟨q, ρ, fun g => ?_, fun i => ?_⟩
  · have c : size ρ g = #{a : Fin m | a.val % q = g.val} := by
      unfold size
      symm
      refine card_bij (fun a _ => ((e.symm a) : Fin n)) (fun a ha => ?_) (fun a _ b _ hab => ?_) fun i hi => ?_
      · have := (mem_filter.1 ha).2
        simp only [mem_filter, mem_univ, true_and]
        simp only [ρ, (e.symm a).2, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply, this]
      · exact e.symm.injective (Subtype.ext hab)
      · simp only [mem_filter, mem_univ, true_and] at hi
        have := hi
        by_cases h : i ∈ Jᶜ
        · simp only [ρ, h, dite_true, Option.some.injEq] at this
          exact ⟨e ⟨i, h⟩, mem_filter.2 ⟨mem_univ _, by rw [← this]⟩, by simp⟩
        · simp only [ρ, h, dite_false] at this; cases this
    have c2 : #{a : Fin m | a.val % q = g.val} = Nat.count (· ≡ g.val [MOD q]) m := by
      rw [Nat.count_eq_card_filter_range]
      refine card_bij (fun a _ => a.val) (fun a ha => ?_) (fun a _ b _ hab => Fin.ext hab) fun i hi => ?_
      · refine mem_filter.2 ⟨mem_range.2 a.2, ?_⟩
        rw [Nat.ModEq, (mem_filter.1 ha).2, Nat.mod_eq_of_lt g.2]
      · obtain ⟨h1, h2⟩ := mem_filter.1 hi
        rw [Nat.ModEq, Nat.mod_eq_of_lt g.2] at h2
        exact ⟨⟨i, mem_range.1 h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩
    have mq : m / q = K := by
      have h1 := Nat.div_add_mod m K
      have h2 := Nat.mod_lt m hK
      rw [← hq] at h1
      refine Nat.div_eq_of_lt_le ?_ ?_
      · exact (Nat.le_add_right _ _).trans h1.le
      · calc m = K * q + m % K := h1.symm
          _ < K * q + K := by gcongr
          _ ≤ K * q + q := by gcongr
          _ = (K + 1) * q := by ring
    rw [c, c2, Nat.count_modEq_card _ q0, mq]
    split_ifs <;> simp
  · by_cases h : i ∈ Jᶜ
    · simp only [ρ, h, dite_true, reduceCtorEq, false_iff]; exact mem_compl.1 h
    · simp only [ρ, h, dite_false, true_iff]; simpa using h

end BallsRows
