module

public import Review.WalkExtraProof.EqualRow

@[expose] public section

/-!
# Exact values for long lists

Integration by parts gives a recurrence of order two for the lazy probabilities. At
p = 1/22 it runs over integers, so that the claims about particular lengths reduce to
arithmetic of natural numbers.
-/

noncomputable section
namespace FiniteMath.WalkExtra

open Real intervalIntegral
open LazyWalk (signMass lazyMass)

theorem lazy_recurrence (p : ℝ) (n : ℕ) :
    (n+2) * lazyInt p (n+2) = (1-2*p)*(2*n+3) * lazyInt p (n+1) -
      (n+1)*((1-2*p)^2 - 4*p^2) * lazyInt p n := by
  let P : ℝ → ℝ := fun t => 1 - 2*p + 2*p*cos t
  have hP : Continuous P := by unfold P; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun t => 2*p*sin t * P t^(n+1))
      ((P t - (1-2*p)) * P t^(n+1) - (n+1)*(4*p^2 - (P t - (1-2*p))^2)*P t^n) t := by
    have h1 : HasDerivAt P (2*p*(-sin t)) t :=
      ((hasDerivAt_cos t).const_mul (2*p)).const_add (1-2*p)
    have h2 := ((hasDerivAt_sin t).const_mul (2*p)).mul (h1.pow (n+1))
    refine h2.congr_deriv ?_
    have hs := sin_sq_add_cos_sq t
    simp only [P, Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    linear_combination (-(n+1)*4*p^2*(1 - 2*p + 2*p*cos t)^n) * hs
  have hint := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*π) (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [sin_two_pi, sin_zero] at hint
  have he : ∀ t, (P t - (1-2*p)) * P t^(n+1) - (n+1)*(4*p^2 - (P t - (1-2*p))^2)*P t^n =
      (n+2)*P t^(n+2) - (1-2*p)*(2*n+3)*P t^(n+1) + (n+1)*((1-2*p)^2-4*p^2)*P t^n := by
    intro t; ring
  simp only [he] at hint
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
    lazy_circle, lazy_circle, lazy_circle] at hint
  · linarith
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem lazyInt_start (p : ℝ) : lazyInt p 0 = π/2 ∧ lazyInt p 1 = π/2*(1-2*p) := by
  have hs : ∫ ψ in (0:ℝ)..π/2, sin ψ^2 = π/4 := by
    rw [integral_sin_sq]; simp; ring
  constructor
  · simp [lazyInt]
  · simp only [lazyInt, lazy, pow_one]
    rw [integral_sub, integral_const_mul, hs]
    · simp; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem fair_as_lazy (m : ℕ) : fairInt (2*m) = lazyInt (1/4) m := by
  unfold fairInt lazyInt lazy
  refine integral_congr fun x _ => ?_
  simp only [pow_mul, cos_sq']
  ring

theorem fair_recurrence (m : ℕ) : 2*(m+1) * fairInt (2*(m+1)) = (2*m+1) * fairInt (2*m) := by
  rw [fair_as_lazy, fair_as_lazy]
  cases m with
  | zero => rw [(lazyInt_start _).1, (lazyInt_start _).2]; push_cast; ring
  | succ n =>
    have h := lazy_recurrence (1/4) n
    push_cast at h ⊢
    linarith

/-- The scaled values at p = 1/22. -/
def Lazies (n T : ℕ) : Prop := (T:ℝ) = 22^n * lazyMass (1/22) (ones n)

def Fairs (m B : ℕ) : Prop := (B:ℝ) = 484^m * signMass (ones (2*m)) 0

/-- Step the recurrences while testing each length and the last one. -/
def loop (test last : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, _, B => last a B
  | f+1, m, a, b, B =>
    let c := (20*(4*m+3)*b - 396*(2*m+1)*a)/(2*m+2)
    let d := (20*(4*m+5)*c - 396*(2*m+2)*b)/(2*m+3)
    let B' := 242*(2*m+1)*B/(m+1)
    test a B && ((2*m+2)*c + 396*(2*m+1)*a == 20*(4*m+3)*b) &&
      ((2*m+3)*d + 396*(2*m+2)*b == 20*(4*m+5)*c) && ((m+1)*B' == 242*(2*m+1)*B) &&
      loop test last f (m+1) c d B'

theorem lazies_step {n a b c : ℕ} (ha : Lazies n a) (hb : Lazies (n+1) b)
    (h : (n+2)*c + 396*(n+1)*a = 20*(2*n+3)*b) : Lazies (n+2) c := by
  have h' : ((n:ℝ)+2)*c + 396*(n+1)*a = 20*(2*n+3)*b := by exact_mod_cast h
  have hr := lazy_recurrence (1/22) n
  unfold Lazies at *
  rw [ones_lazy] at *
  rw [ha, hb] at h'
  have hn : (0:ℝ) < n+2 := by positivity
  refine mul_left_cancel₀ hn.ne' ?_
  have hr' : (n+2:ℝ) * (22^(n+2) * (2/π * lazyInt (1/22) (n+2))) =
      22^(n+2) * (2/π) * ((n+2) * lazyInt (1/22) (n+2)) := by ring
  rw [hr', hr]
  linear_combination h'

theorem fairs_step {m B C : ℕ} (hB : Fairs m B) (h : (m+1)*C = 242*(2*m+1)*B) :
    Fairs (m+1) C := by
  have h' : ((m:ℝ)+1)*C = 242*(2*m+1)*B := by exact_mod_cast h
  have hr := fair_recurrence m
  unfold Fairs at *
  rw [ones_even] at *
  rw [hB] at h'
  have hn : (0:ℝ) < m+1 := by positivity
  refine mul_left_cancel₀ hn.ne' ?_
  linear_combination h' - 484^(m+1) * (1/π) * hr

theorem loop_sound (test last : ℕ → ℕ → Bool) : ∀ (f m a b B : ℕ),
    Lazies (2*m) a → Lazies (2*m+1) b → Fairs m B → loop test last f m a b B = true →
    (∀ i < f, ∃ T C, Lazies (2*(m+i)) T ∧ Fairs (m+i) C ∧ test T C = true) ∧
      ∃ T C, Lazies (2*(m+f)) T ∧ Fairs (m+f) C ∧ last T C = true
  | 0, m, a, b, B, ha, _, hB, h => ⟨fun i hi => absurd hi (by omega), a, B, ha, hB, h⟩
  | f+1, m, a, b, B, ha, hb, hB, h => by
    simp only [loop, Bool.and_eq_true, beq_iff_eq] at h
    generalize (20*(4*m+3)*b - 396*(2*m+1)*a)/(2*m+2) = c at h
    generalize (20*(4*m+5)*c - 396*(2*m+2)*b)/(2*m+3) = d at h
    generalize 242*(2*m+1)*B/(m+1) = B' at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hc := lazies_step ha hb (c := c) (by rw [h2]; ring)
    have hd := lazies_step hb hc (c := d) (by linarith)
    obtain ⟨i1, i2⟩ := loop_sound test last f (m+1) _ _ _ hc hd (fairs_step hB h4) h5
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases i with _ | i
      · exact ⟨a, B, ha, hB, h1⟩
      · have := i1 i (by omega)
        rwa [show m+1+i = m+(i+1) by ring] at this
    · rwa [show m+1+f = m+(f+1) by ring] at i2

theorem start_values : Lazies 0 1 ∧ Lazies 1 20 ∧ Fairs 0 1 := by
  have h := lazyInt_start (1/22)
  have h0 : fairInt 0 = π/2 := by simp [fairInt]
  unfold Lazies Fairs
  rw [ones_lazy, ones_lazy, h.1, h.2, ones_even, mul_zero, h0]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> norm_num

end FiniteMath.WalkExtra
