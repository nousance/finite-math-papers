module

public import Review.SymmBiasTemplateProof.Minimum

@[expose] public section

/-! # The two optimised costs -/

noncomputable section
namespace FiniteMath.SymmBias

/-- Missing edges of the balanced complete `h`-partite graph on `m` vertices. -/
def missing (m h : ℕ) : ℝ := (m:ℝ)^2/(2*h) - m/2 + ((m%h : ℕ):ℝ)*(h-((m%h : ℕ):ℝ))/(2*h)

/-- The cost with `f` free edges on `n` vertices, the rest being `h`-partite on `m`. -/
def cost (L D : ℝ) (n f : ℝ) (m h : ℕ) : ℝ := L*(n*(n-1)/2 - f) + D*missing m h

def twCost (L D : ℝ) (n t h : ℕ) : ℝ :=
  cost L D n (((t-h : ℕ):ℝ)*((t-h : ℕ)-1)/2) (n-(t-h)) h

def indCost (L D : ℝ) (n t h : ℕ) : ℝ :=
  cost L D n ((((t-h)/2 : ℕ):ℝ)*(((t-h)/2 : ℕ)-1)/2 + ((t-h)/2 : ℕ)*(n-((t-h)/2 : ℕ))) (n-(t-h)/2) h

theorem rem_bounds (m h : ℕ) (hh : 1 ≤ h) :
    0 ≤ ((m%h : ℕ):ℝ)*(h-((m%h : ℕ):ℝ))/(2*h) ∧ ((m%h : ℕ):ℝ)*(h-((m%h : ℕ):ℝ))/(2*h) ≤ h/2 := by
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have h1 : ((m%h : ℕ):ℝ) ≤ h := by exact_mod_cast (Nat.mod_lt m hh).le
  have h2 : (0:ℝ) ≤ ((m%h : ℕ):ℝ) := Nat.cast_nonneg _
  constructor
  · exact div_nonneg (mul_nonneg h2 (by linarith)) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem tw_bounds {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) {n t h : ℕ} (htn : t ≤ n) (h1 : 1 ≤ h)
    (hh : h ≤ t) :
    twCost L D n t h ≤ L*(n*(n-1)/2 - (t:ℝ)^2/2) + (L*t)*h + D*((n:ℝ)-t)^2/2/h + (L+D)*n + L*h^2 ∧
    L*(n*(n-1)/2 - (t:ℝ)^2/2) + (L*t)*h + D*((n:ℝ)-t)^2/2/h - (L+D)*n - L*h^2 ≤ twCost L D n t h ∧
    L*(n*(n-1)/2 - (t:ℝ)^2/2) + (L*t)/2*h - (L+D)*n ≤ twCost L D n t h := by
  have h0 : (0:ℝ) < h := by exact_mod_cast h1
  have ht' : (h:ℝ) ≤ t := by exact_mod_cast hh
  have hn' : (t:ℝ) ≤ n := by exact_mod_cast htn
  have r := rem_bounds (n-(t-h)) h h1
  have c1 : ((t-h : ℕ):ℝ) = t - h := Nat.cast_sub hh
  have c2 : ((n-(t-h) : ℕ):ℝ) = n - (t - h) := by rw [Nat.cast_sub (by omega), c1]
  have e : twCost L D n t h = L*(n*(n-1)/2 - (t:ℝ)^2/2) + (L*t)*h + D*((n:ℝ)-t)^2/2/h
      - L*h^2/2 + L*((t:ℝ)-h)/2 + D*((n:ℝ)-t)/2 +
      D*(((((n-(t-h))%h : ℕ):ℝ)*(h-(((n-(t-h))%h : ℕ):ℝ)))/(2*h)) := by
    unfold twCost cost missing
    rw [c1, c2]
    field_simp
    ring
  have d1 := mul_le_mul_of_nonneg_left r.2 hD
  have d2 := mul_nonneg hD r.1
  have p1 : 0 ≤ L*((t:ℝ)-h) := mul_nonneg hL (by linarith)
  have p2 : 0 ≤ D*((n:ℝ)-t) := mul_nonneg hD (by linarith)
  have p3 : 0 ≤ D*((n:ℝ)-t)^2/2/h := by positivity
  have p4 : 0 ≤ L*(n-((t:ℝ)-h)) := mul_nonneg hL (by linarith)
  have p5 : 0 ≤ D*(t-h) := mul_nonneg hD (by linarith)
  have p6 : 0 ≤ L*(h:ℝ)^2 := by positivity
  have p7 : 0 ≤ L*(h*((t:ℝ)-h)) := mul_nonneg hL (mul_nonneg h0.le (by linarith))
  have p8 : 0 ≤ L*(n:ℝ) := by positivity
  have p9 : 0 ≤ D*(n:ℝ) := by positivity
  have p10 : 0 ≤ D*(t:ℝ) := by positivity
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem ind_bounds {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) {n t h : ℕ} (htn : t ≤ n) (h1 : 1 ≤ h)
    (hh : h ≤ t) :
    indCost L D n t h ≤ L*(n*(n-1)/2 - ((n:ℝ)*t/2-(t:ℝ)^2/8)) + (L*((n:ℝ)/2-t/4))*h +
      D*((n:ℝ)-t/2)^2/2/h + (3*L+3*D)*n + L*h^2 ∧
    L*(n*(n-1)/2 - ((n:ℝ)*t/2-(t:ℝ)^2/8)) + (L*((n:ℝ)/2-t/4))*h +
      D*((n:ℝ)-t/2)^2/2/h - (3*L+3*D)*n - L*h^2 ≤ indCost L D n t h ∧
    L*(n*(n-1)/2 - ((n:ℝ)*t/2-(t:ℝ)^2/8)) + (L*((n:ℝ)/2-t/4))/2*h - (3*L+3*D)*n ≤
      indCost L D n t h := by
  have h0 : (0:ℝ) < h := by exact_mod_cast h1
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have ht' : (h:ℝ) ≤ t := by exact_mod_cast hh
  have hn' : (t:ℝ) ≤ n := by exact_mod_cast htn
  obtain ⟨a, ε, ha, hε, hadef⟩ : ∃ a ε : ℕ, t = h + 2*a + ε ∧ ε ≤ 1 ∧ (t-h)/2 = a :=
    ⟨(t-h)/2, (t-h)%2, by omega, by omega, rfl⟩
  have r := rem_bounds (n-(t-h)/2) h h1
  have c2 : ((n-(t-h)/2 : ℕ):ℝ) = n - a := by rw [Nat.cast_sub (by omega), hadef]
  have ta : (t:ℝ) = h + 2*a + ε := by exact_mod_cast ha
  have e0 : (0:ℝ) ≤ ε := Nat.cast_nonneg _
  have e1 : (ε:ℝ) ≤ 1 := by exact_mod_cast hε
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have e : indCost L D n t h = L*(n*(n-1)/2 - ((n:ℝ)*t/2-(t:ℝ)^2/8)) + (L*((n:ℝ)/2-t/4))*h +
      D*((n:ℝ)-t/2)^2/2/h + (L*((n:ℝ)*ε/2 - ε*(2*t-2*h-ε)/8 + h^2/8 + a/2))
      + D*(((n:ℝ)-t/2)*(h+ε)/(2*h) + (h+ε)^2/(8*h) - (n-a)/2) +
      D*(((((n-(t-h)/2)%h : ℕ):ℝ)*(h-(((n-(t-h)/2)%h : ℕ):ℝ)))/(2*h)) := by
    unfold indCost cost missing
    rw [c2, hadef]
    have : (a:ℝ) = (t-h-ε)/2 := by linarith
    rw [this]
    field_simp
    ring
  have hhn : (h:ℝ) ≤ n := by linarith
  have m0 : 0 ≤ (n:ℝ)-t/2 := by linarith
  -- the terms with `ε`
  have b1 : 0 ≤ ((n:ℝ)-t/2)*(h+ε)/(2*h) := by positivity
  have b2 : ((n:ℝ)-t/2)*(h+ε)/(2*h) ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    have : (h:ℝ)+ε ≤ 2*h := by linarith
    exact mul_le_mul (by linarith) this (by positivity) (by positivity)
  have b3 : 0 ≤ ((h:ℝ)+ε)^2/(8*h) := by positivity
  have b4 : ((h:ℝ)+ε)^2/(8*h) ≤ n := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have k1 : D*(((n:ℝ)-t/2)*(h+ε)/(2*h) + (h+ε)^2/(8*h) - (n-a)/2) ≤ D*(2*n + a/2 - n/2) :=
    mul_le_mul_of_nonneg_left (by linarith) hD
  have k2 : D*(-(n:ℝ)/2) ≤ D*(((n:ℝ)-t/2)*(h+ε)/(2*h) + (h+ε)^2/(8*h) - (n-a)/2) :=
    mul_le_mul_of_nonneg_left (by linarith) hD
  have k3 : L*((n:ℝ)*ε/2 - ε*(2*t-2*h-ε)/8 + h^2/8 + a/2) ≤ L*(3*n + h^2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hL
  have k4 : L*(-(n:ℝ)) ≤ L*((n:ℝ)*ε/2 - ε*(2*t-2*h-ε)/8 + h^2/8 + a/2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hL
  have d1 := mul_le_mul_of_nonneg_left r.2 hD
  have d2 := mul_nonneg hD r.1
  have p1 : D*(a:ℝ) ≤ D*(n/2) := mul_le_mul_of_nonneg_left (by linarith) hD
  have p2 : D*(h:ℝ) ≤ D*n := mul_le_mul_of_nonneg_left hhn hD
  have p3 : 0 ≤ D*((n:ℝ)-t/2)^2/2/h := by positivity
  have p6 : 0 ≤ L*(h:ℝ)^2 := by positivity
  have p7 : 0 ≤ L*((n:ℝ)/2-t/4)*h := mul_nonneg (mul_nonneg hL (by linarith)) h0.le
  have p8 : 0 ≤ L*(n:ℝ) := by positivity
  have p9 : 0 ≤ D*(n:ℝ) := by positivity
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end FiniteMath.SymmBias
