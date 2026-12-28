module

public import Review.ExpansionProof.WindowDefs

@[expose] public section

/-! # Comparing omitted families with the leading sums

Only linear inequalities in λ = nρ and log n are needed after the common
fair base is cancelled. For large λ we reserve a log error of λ/12 on
each side. At the sharpness example we compare against the eight-label
family after removing the indicated six-label family.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Filter Real Correction

variable {d s n : ℕ} {ρ g : ℝ}

def rate (d : ℕ) : ℝ := if d = 1 then 1 else 1/3

theorem rate_pos (d : ℕ) : 0 < rate d := by unfold rate; split <;> norm_num

theorem rate_le_one (d : ℕ) : rate d ≤ 1 := by unfold rate; split <;> norm_num

theorem scale_pos (d n : ℕ) (ρ : ℝ) (s : ℕ) (g : ℝ) : 0 < scale d n ρ s g := by
  unfold scale cutoff
  positivity

private def exponent (s : ℕ) (g L x : ℝ) : ℝ :=
  (s:ℝ) * L + (g - s) * x

private theorem mono_early {L x : ℝ} {t : ℕ} {f : ℝ}
    (hx : 0 ≤ x) (he : x ≤ L) (hs : s ≤ t) (hg : g ≤ f) :
    exponent s g L x ≤ exponent t f L x := by
  have ht : (s:ℝ) ≤ t := by exact_mod_cast hs
  unfold exponent
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr he),
    mul_nonneg (sub_nonneg.mpr hg) hx]

private theorem mono_late {L x : ℝ} {t : ℕ} {f : ℝ}
    (hx : 0 ≤ x) (he : L ≤ x) (hs : t ≤ s) (hg : g ≤ f) :
    exponent s g L x ≤ exponent t f L x := by
  have ht : (t:ℝ) ≤ s := by exact_mod_cast hs
  unfold exponent
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr he),
    mul_nonneg (sub_nonneg.mpr hg) hx]

/-- Before the last transition, either the middle family or the
maximal-gain family absorbs the short supports. The longer omitted
supports also permit comparison with the largest family. -/
private theorem early {L x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (he : x ≤ L)
    (h : discarded false d s g) :
    ∃ t f, leader d t f ∧ exponent s g L x ≤ exponent t f L x - rate d * L := by
  obtain ⟨_,hone,h⟩ := h
  by_cases h1 : d = 1
  · subst d
    have hs : s ≤ 2*1+2 := by rcases h with h|h <;> omega
    have ha := mono_early hx he hs (hone rfl).le
    refine ⟨2*1+3, 3/2, Or.inr (Or.inl ⟨rfl,rfl⟩), ha.trans ?_⟩
    norm_num [exponent, rate]
    linarith
  have hd2 : 2 ≤ d := by omega
  rcases h with ⟨hs,hg,_⟩|⟨_,hs,hg⟩
  · have ha := mono_early hx he hs hg
    by_cases hm : x ≤ 2*L/3
    · refine ⟨2*d+3, 3/2, Or.inr (Or.inl ⟨rfl,rfl⟩), ha.trans ?_⟩
      simp only [rate, ite_eq_right h1, exponent, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    · refine ⟨2*d+2, 2, Or.inr (Or.inr ⟨by omega,le_rfl,rfl⟩), ha.trans ?_⟩
      simp only [rate, ite_eq_right h1, exponent]
      linarith
  · subst s g
    by_cases hm : x ≤ 2*L/3
    · refine ⟨2*d+4, 0, Or.inl ⟨hd2,rfl,rfl⟩, ?_⟩
      simp only [rate, ite_eq_right h1, exponent, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    · refine ⟨2*d+3, 3/2, Or.inr (Or.inl ⟨rfl,rfl⟩), ?_⟩
      simp only [rate, ite_eq_right h1, exponent]
      linarith

/-- For λ at least log n use the minimal support of the maximal-gain family. -/
private theorem late {L x : ℝ} (hx : 0 ≤ x) (he : L ≤ x)
    (h : discarded false d s g) :
    exponent s g L x + 1/12*x ≤ exponent (d+2) 2 L x - 1/12*x - rate d * L := by
  have hg : g ≤ 3/2 := by rcases h.2.2 with h|h <;> linarith [h.2.1]
  have ha := mono_late hx he h.1 hg
  by_cases h1 : d = 1
  · have hb := mono_late hx he h.1 (h.2.1 h1).le
    simp only [rate, ite_eq_left h1, exponent] at hb ⊢
    linarith
  · simp only [rate, ite_eq_right h1, exponent] at ha ⊢
    linarith

private theorem of_exponents {t : ℕ} {f r : ℝ}
    (h : exponent s g (log n) (n*ρ) + slack n ρ ≤
      exponent t f (log n) (n*ρ) - slack n ρ - r * log n) :
    scale d n ρ s g * exp (slack n ρ) ≤
      scale d n ρ t f * exp (-(slack n ρ)) * exp (-(r * log n)) := by
  unfold scale
  rw [mul_assoc, mul_assoc, mul_assoc, ← exp_add, ← exp_add, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by unfold cutoff; positivity)
  simpa only [sub_eq_add_neg, add_assoc, exponent] using h

theorem compare (hd : 0 < d) (hr : 0 ≤ ρ) (h : discarded false d s g) (n : ℕ) :
    ∃ t f, leader d t f ∧ scale d n ρ s g * exp (slack n ρ) ≤
      scale d n ρ t f * exp (-(slack n ρ)) * exp (-(rate d * log n)) := by
  have hx : 0 ≤ (n:ℝ)*ρ := by positivity
  by_cases he : (n:ℝ)*ρ ≤ log n
  · obtain ⟨t,f,ht,hb⟩ := early hd hx he h
    exact ⟨t,f,ht,of_exponents (by simpa only [slack,ite_eq_left he,add_zero,sub_zero] using hb)⟩
  · refine ⟨d+2,2,Or.inr (Or.inr ⟨le_rfl,by omega,rfl⟩),of_exponents ?_⟩
    simpa only [slack, ite_eq_right he] using late hx (le_of_not_ge he) h

/-- At λ = (2/3)log n, after retaining the exceptional six-label lifts,
every other error loses at least two thirds of a power of n. -/
theorem compare_sharp (h : discarded true 2 s g) (hn : 1 ≤ n)
    (hr : (n:ℝ)*ρ = (2/3)*log n) :
    scale 2 n ρ s g * exp (slack n ρ) ≤
      scale 2 n ρ 7 (3/2) * exp (-(slack n ρ)) * exp (-((2/3) * log n)) := by
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hx : 0 ≤ (n:ℝ)*ρ := by linarith
  have he : (n:ℝ)*ρ ≤ log n := by linarith
  apply of_exponents
  simp only [slack,ite_eq_left he,add_zero,sub_zero]
  rcases h.2.2 with ⟨hs,hg,hg'⟩|⟨_,hs,hg⟩
  · by_cases h6 : s = 6
    · have hb := mono_early hx he (le_of_eq h6) (hg' rfl h6)
      refine hb.trans ?_
      norm_num [exponent]
      linarith
    · have hb := mono_early hx he (show s ≤ 5 by omega) hg
      refine hb.trans ?_
      norm_num [exponent]
      linarith
  · subst s g
    norm_num [exponent]
    linarith

end FiniteMath.Boundary.Expansion.Window
end
