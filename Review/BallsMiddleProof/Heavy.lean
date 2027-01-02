module

public import Review.BallsMiddleProof.Count
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # A sublist in which lines with many conflicts are rarely selected -/

noncomputable section
namespace BallsMid
open Finset
open scoped Classical

variable {γ : Type}

/-- The subsets with a property B that contain no conflict. -/
def ch (B : Finset γ → Prop) (K : γ → γ → Prop) (U : Finset γ) : Finset (Finset γ) :=
  {S ∈ U.powerset | B S ∧ ∀ v ∈ S, ∀ w ∈ S, ¬ K v w}

lemma mem_ch {B : Finset γ → Prop} {K : γ → γ → Prop} {U S : Finset γ} :
    S ∈ ch B K U ↔ S ⊆ U ∧ B S ∧ ∀ v ∈ S, ∀ w ∈ S, ¬ K v w := by simp [ch]

/-- The maximizer of the weighted count. -/
theorem heavy (B : Finset γ → Prop) (K : γ → γ → Prop) (U₀ : Finset γ) {m R b Λ ε : ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hΛ : 0 ≤ Λ) (hε : Real.exp (-(Λ * b)) ≤ ε)
    (hm : (#U₀ : ℝ) ≤ m) : ∃ U ⊆ U₀, (#(ch B K U₀) : ℝ) ≤ Real.exp (9 * Λ) * #(ch B K U) ∧
      (m - #U < 8 * R → ∀ v ∈ U, b * R < #{w ∈ U | K v w} →
        (#{S ∈ ch B K U | v ∈ S} : ℝ) ≤ ε * #(ch B K U)) := by
  let t (U : Finset γ) : ℝ := min ((m - #U) / R) 9
  obtain ⟨U, hU, hmax⟩ := exists_max_image U₀.powerset
    (fun U => (#(ch B K U) : ℝ) * Real.exp (Λ * t U)) ⟨U₀, mem_powerset_self _⟩
  rw [mem_powerset] at hU
  refine ⟨U, hU, ?_, ?_⟩
  · have h := hmax U₀ (mem_powerset_self _)
    have t0 : 0 ≤ t U₀ := le_min (div_nonneg (by linarith) hR.le) (by norm_num)
    have t9 : t U ≤ 9 := min_le_right _ _
    calc (#(ch B K U₀) : ℝ) = #(ch B K U₀) * 1 := (mul_one _).symm
      _ ≤ #(ch B K U₀) * Real.exp (Λ * t U₀) := by
        gcongr; exact Real.one_le_exp (mul_nonneg hΛ t0)
      _ ≤ #(ch B K U) * Real.exp (Λ * t U) := h
      _ ≤ #(ch B K U) * Real.exp (9 * Λ) := by
        have := mul_le_mul_of_nonneg_left t9 hΛ
        rw [mul_comm Λ 9] at this
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  · intro hlt v hv hdeg
    set D := {w ∈ U | K v w} with hD
    have hDU : D ⊆ U := filter_subset _ _
    have h := hmax (U \ D) (mem_powerset.mpr (sdiff_subset.trans hU))
    have c : (#(U \ D) : ℝ) = #U - #D := by
      rw [card_sdiff_of_subset hDU, Nat.cast_sub (card_le_card hDU)]
    have e1 : t U = (m - #U) / R := min_eq_left (by rw [div_le_iff₀ hR]; linarith)
    have e2 : t U + b ≤ t (U \ D) := by
      refine le_min ?_ ?_
      · rw [e1, c, ← sub_nonneg]
        have : (m - (#U - #D)) / R - ((m - #U) / R + b) = (#D - b * R) / R := by field_simp; ring
        rw [this]; exact div_nonneg (by linarith) hR.le
      · have : (m - #U) / R < 8 := by rw [div_lt_iff₀ hR]; linarith
        rw [e1]; linarith
    have inj : #{S ∈ ch B K U | v ∈ S} ≤ #(ch B K (U \ D)) := by
      refine card_le_card fun S hS => ?_
      rw [mem_filter, mem_ch] at hS
      refine mem_ch.mpr ⟨subset_sdiff.mpr ⟨hS.1.1, disjoint_left.mpr fun w hw hw' => ?_⟩, hS.1.2⟩
      exact hS.1.2.2 v hS.2 w hw (mem_filter.mp hw').2
    have h2 : (#(ch B K (U \ D)) : ℝ) * Real.exp (Λ * b) ≤ #(ch B K U) := by
      have p := Real.exp_pos (Λ * t U)
      refine le_of_mul_le_mul_right (le_trans ?_ h) p
      rw [mul_assoc, ← Real.exp_add]
      gcongr; nlinarith
    calc (#{S ∈ ch B K U | v ∈ S} : ℝ) ≤ #(ch B K (U \ D)) := by exact_mod_cast inj
      _ = #(ch B K (U \ D)) * Real.exp (Λ * b) * Real.exp (-(Λ * b)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ #(ch B K U) * ε := by gcongr
      _ = _ := mul_comm _ _

/-- Markov: few sets meet H in more than ε |H| elements. -/
lemma markov {F : Finset (Finset γ)} {H : Finset γ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ v ∈ H, (#{S ∈ F | v ∈ S} : ℝ) ≤ ε / 4 * #F) :
    (#{S ∈ F | ε * #H < #(S ∩ H)} : ℝ) ≤ #F / 4 := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp; positivity
  have p : (0 : ℝ) < ε * #H := mul_pos hε (by exact_mod_cast card_pos.mpr hH)
  refine le_of_mul_le_mul_left ?_ p
  calc ε * #H * #{S ∈ F | ε * #H < #(S ∩ H)}
      = ∑ S ∈ {S ∈ F | ε * #H < #(S ∩ H)}, ε * #H := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ S ∈ {S ∈ F | ε * #H < #(S ∩ H)}, (#(S ∩ H) : ℝ) :=
        sum_le_sum fun S hS => (mem_filter.mp hS).2.le
    _ ≤ ∑ S ∈ F, (#(S ∩ H) : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => Nat.cast_nonneg _
    _ = ∑ v ∈ H, (#{S ∈ F | v ∈ S} : ℝ) := by
        have e (S : Finset γ) : (#(S ∩ H) : ℝ) = ∑ v ∈ H, if v ∈ S then 1 else 0 := by
          rw [inter_comm, ← filter_mem_eq_inter, card_filter]; push_cast; rfl
        simp_rw [e]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [card_filter]; push_cast; rfl
    _ ≤ ∑ v ∈ H, ε / 4 * #F := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- The sets J of (16). -/
def few (ε : ℝ) (H G : Finset γ) : Finset (Finset γ) :=
  {J ∈ H.powerset | (#J : ℝ) ≤ ε * #H ∧ (#(J ∩ G) : ℝ) ≤ ε * #G}

lemma half {F : Finset (Finset γ)} {H G : Finset γ} {ε : ℝ} (hε : 0 < ε) (hG : G ⊆ H)
    (h : ∀ v ∈ H, (#{S ∈ F | v ∈ S} : ℝ) ≤ ε / 4 * #F) :
    (#F : ℝ) ≤ 2 * ∑ J ∈ few ε H G, (#{S ∈ F | S ∩ H = J} : ℝ) := by
  have m1 := markov hε h
  have m2 := markov hε fun v hv => h v (hG hv)
  have cov : #F ≤ #{S ∈ F | ε * #H < #(S ∩ H)} + #{S ∈ F | ε * #G < #(S ∩ G)} +
      #{S ∈ F | S ∩ H ∈ few ε H G} := by
    refine le_trans (card_le_card (fun S hS => ?_)) ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [mem_union, mem_filter, hS, true_and, few, mem_powerset, inter_subset_right]
    have : S ∩ H ∩ G = S ∩ G := by rw [inter_assoc, inter_eq_right.mpr hG]
    rw [this]
    by_cases a : ε * #H < #(S ∩ H)
    · exact Or.inl (Or.inl a)
    by_cases b : ε * #G < #(S ∩ G)
    · exact Or.inl (Or.inr b)
    exact Or.inr ⟨not_lt.mp a, not_lt.mp b⟩
  have fib : #{S ∈ F | S ∩ H ∈ few ε H G} = ∑ J ∈ few ε H G, #{S ∈ F | S ∩ H = J} := by
    refine (card_eq_sum_card_fiberwise (f := fun S => S ∩ H) (t := few ε H G)
      (fun S hS => (mem_filter.mp hS).2)).trans ?_
    refine sum_congr rfl fun J hJ => ?_
    congr 1; ext S; simp only [mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2 ▸ hJ⟩, h.2⟩
  have cov' : (#F : ℝ) ≤ #{S ∈ F | ε * #H < #(S ∩ H)} + #{S ∈ F | ε * #G < #(S ∩ G)} +
      ∑ J ∈ few ε H G, (#{S ∈ F | S ∩ H = J} : ℝ) := by
    rw [fib] at cov; exact_mod_cast cov
  linarith

/-- The entropy of a small part, with a weight. -/
def η (ε : ℝ) : ℝ := 32 * ε - ε * Real.log ε

lemma small_sum (H : Finset γ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∑ J ∈ {J ∈ H.powerset | (#J : ℝ) ≤ ε * #H}, (32 : ℝ) ^ #J ≤ Real.exp (η ε * #H) := by
  have l : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have st (J : Finset γ) (hJ : J ∈ {J ∈ H.powerset | (#J : ℝ) ≤ ε * #H}) :
      (32 : ℝ) ^ #J ≤ (∏ _x ∈ J, 32 * ε) * (∏ _x ∈ H \ J, 1) *
        Real.exp (-(ε * Real.log ε) * #H) := by
    have hJ := (mem_filter.mp hJ).2
    rw [prod_const, prod_const_one, mul_one, mul_pow, mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [← Real.exp_log (pow_pos hε _), Real.log_pow, ← Real.exp_add]
    refine Real.one_le_exp ?_
    nlinarith
  calc _ ≤ ∑ J ∈ H.powerset, (∏ _x ∈ J, 32 * ε) * (∏ _x ∈ H \ J, 1) *
        Real.exp (-(ε * Real.log ε) * #H) :=
        (sum_le_sum st).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun J _ _ => by rw [prod_const, prod_const_one]; positivity)
    _ = (32 * ε + 1) ^ #H * Real.exp (-(ε * Real.log ε) * #H) := by
        rw [← sum_mul, ← prod_add, prod_const]
    _ ≤ Real.exp (32 * ε) ^ #H * Real.exp (-(ε * Real.log ε) * #H) := by
        gcongr; exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; unfold η; ring

end BallsMid
