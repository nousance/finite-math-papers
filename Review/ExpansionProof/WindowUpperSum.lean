module

public import Review.ExpansionProof.WindowUpperPower
public import Review.ExpansionProof.WindowUpperMaximum

@[expose] public section

/-! # Summing all discarded placements by support size -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window.UpperBounds

open Finset Filter Real Core Correction
open scoped Classical

variable {m n s S d : ℕ} {X : ℝ} {sharp : Bool}

def countFactor (S : ℕ) : ℝ := (2:ℝ)^(3^S:ℕ) * 2^S

theorem countFactor_pos (S : ℕ) : 0 < countFactor S := by
  unfold countFactor
  positivity

/-- At most n^s choices of labels up to a factor depending on S. Use
ternary closure throughout, even when the actual zero mass is zero. -/
theorem cardinality (hn : 0 < n) (hm : m ≤ n) (hs : s ≤ S) (A : Finset (Space m))
    (h : ∀ V ∈ A, closed true V ∧ (active V).card = s) :
    (A.card:ℝ) ≤ countFactor S * (n:ℝ)^s := by
  have hc : A.card ≤ 2^(3^S) * 2^S * n^s := by
    calc
      _ ≤ 2^(3^s) * (m+1)^s :=
        card_of_bounded_support true s A (fun V hV => ⟨(h V hV).1, (h V hV).2.le⟩)
      _ ≤ 2^(3^S) * (2*n)^s := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hs))
        (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by
        rw [mul_pow, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))
  unfold countFactor
  exact_mod_cast hc

private theorem fiber_bound (hn : 0 < n) (hm : m ≤ n) (hs : s ≤ S) (hX : 0 ≤ X)
    (A : Finset (Space m)) (f : Space m → ℝ)
    (h : ∀ V ∈ A, closed true V ∧ (active V).card = s ∧ (n:ℝ)^s * |f V| ≤ X) :
    |∑ V ∈ A, f V| ≤ countFactor S * X := by
  have hc := cardinality hn hm hs A fun V hV => ⟨(h V hV).1, (h V hV).2.1⟩
  have hu : ∀ V ∈ A, |f V| ≤ X / (n:ℝ)^s := by
    intro V hV
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (h V hV).2.2
  have hsum := sum_le_card_nsmul A (fun V => |f V|) _ hu
  rw [nsmul_eq_mul] at hsum
  refine (abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ X / (n:ℝ)^s)).trans_eq ?_
  rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]

/-- Apply the placement bound separately to equal-size supports. The
polynomial factor in the per-space hypothesis is thereby cancelled. -/
theorem support_sum (hn : 0 < n) (hm : m ≤ n) (hX : 0 ≤ X)
    (F : Finset (Space m)) (f : Space m → ℝ)
    (h : ∀ V ∈ F, closed true V ∧ (active V).card ≤ S ∧ (n:ℝ)^(active V).card * |f V| ≤ X) :
    |∑ V ∈ F, f V| ≤ ((S+1:ℕ):ℝ) * countFactor S * X := by
  have hmap : ∀ V ∈ F, (active V).card ∈ range (S+1) :=
    fun V hV => mem_range.mpr (Nat.lt_succ_of_le (h V hV).2.1)
  rw [mul_assoc, ← nsmul_eq_mul, ← card_range (S+1), ← sum_const,
    ← sum_fiberwise_of_maps_to hmap]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  refine fiber_bound hn hm (Nat.le_of_lt_succ (mem_range.mp hs)) hX _ f ?_
  intro V hV
  obtain ⟨hV, he⟩ := mem_filter.mp hV
  exact ⟨(h V hV).1, he, he ▸ (h V hV).2.2⟩

def coeffCap (d : ℕ) : ℝ := 1 + (3:ℝ)^(2*d+2)

def eligible (sharp : Bool) (d : ℕ) (V : Space m) : Prop :=
  closed true V ∧ fair V = cutoff d ∧ discarded sharp d (active V).card (gain V)

/-- One scale simultaneously bounds any of the omitted families with
bounded coefficients, in either orientation and with n or n-1 trials. -/
def FamilyBound (sharp : Bool) (d n : ℕ) (ρ δ X : ℝ) : Prop :=
  ∀ {m : ℕ}, m ≤ n → ∀ (F : Finset (Space m)) (f : Space m → ℝ),
    (∀ V ∈ F, eligible sharp d V ∧ |f V| ≤ coeffCap d) →
    ∀ k : ℕ, n-1 ≤ k → k ≤ n → |∑ V ∈ F, f V * power k ρ δ V| ≤ X

theorem families (sharp : Bool) (d : ℕ) (T : ℝ) :
    ∃ C w : ℝ, 0 < C ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      ∃ s : ℕ, ∃ g : ℝ, discarded sharp d s g ∧
        FamilyBound sharp d n ρ δ (C * scale d n ρ s g * exp (slack n ρ)) := by
  let S := 2*d+3
  obtain ⟨K, w, hK, hw, hp⟩ := power_estimate S T
  have hcoef : 0 < coeffCap d := by unfold coeffCap; positivity
  have hcount := countFactor_pos S
  refine ⟨((S+1:ℕ):ℝ) * countFactor S * coeffCap d * K, w, by positivity, hw, ?_⟩
  filter_upwards [hp, eventually_gt_atTop 0] with n hp' hn ρ δ hρ hρ' hδ
  obtain ⟨s, g, hdisc, hmax⟩ := maximum sharp d n hρ
  refine ⟨s, g, hdisc, ?_⟩
  intro m hm F f h k hk hk'
  have hscale : 0 < scale d n ρ s g := by unfold scale cutoff; positivity
  refine (support_sum (S := S) hn hm
    (by positivity : 0 ≤ coeffCap d * (K * scale d n ρ s g * exp (slack n ρ))) F _ ?_).trans_eq ?_
  · intro V hV
    obtain ⟨⟨hc, hf, hd⟩, hα⟩ := h V hV
    have hs : (active V).card ≤ S := support_cap hd
    refine ⟨hc, hs, ?_⟩
    rw [abs_mul, mul_left_comm]
    refine mul_le_mul hα ?_ (by positivity) hcoef.le
    refine (hp' ρ δ hρ hρ' hδ V hs hf k hk hk').trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmax _ _ hd) hK.le) (exp_pos _).le
  · ring

end FiniteMath.Boundary.Expansion.Window.UpperBounds
end
