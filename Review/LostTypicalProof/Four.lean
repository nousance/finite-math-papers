module

public import Review.LostTypicalProof.Pole
public import Review.LostTypicalProof.Three

@[expose] public section

/-!
# Proposition 6.4: four random types of three slots
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostTypical
open LostTypes

/-- The signed Vandermonde products of the other three values. -/
def cof (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(u 1 - u 2) * (u 1 - u 3) * (u 2 - u 3), -((u 0 - u 2) * (u 0 - u 3) * (u 2 - u 3)),
    (u 0 - u 1) * (u 0 - u 3) * (u 1 - u 3), -((u 0 - u 1) * (u 0 - u 2) * (u 1 - u 2))]

def lead (u v : Fin 4 → ℝ) : ℝ :=
  cof u 0 * v 0 + cof u 1 * v 1 + cof u 2 * v 2 + cof u 3 * v 3
def shiftLead (u v : Fin 4 → ℝ) : ℝ :=
  cof u 0 * (v 0 * u 0) + cof u 1 * (v 1 * u 1) + cof u 2 * (v 2 * u 2) + cof u 3 * (v 3 * u 3)

theorem quad_eval {ρ : Polynomial ℝ} (h : ρ.natDegree ≤ 2) (x : ℝ) :
    ρ.eval x = ρ.coeff 0 + ρ.coeff 1 * x + ρ.coeff 2 * x^2 := by
  rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]

/-- The curve through four points in general position. -/
theorem exists_pole {u v : Fin 4 → ℝ} (inj : Function.Injective u) (h0 : lead u v ≠ 0)
    (h1 : ∀ j, shiftLead u v - u j * lead u v ≠ 0) :
    ∃ ρ, Pole u v (shiftLead u v / lead u v) ρ := by
  set x₀ := shiftLead u v / lead u v with hx
  have ex : shiftLead u v = x₀ * lead u v := by rw [hx, div_mul_cancel₀ _ h0]
  have off (j : Fin 4) : u j ≠ x₀ := fun k => h1 j (by rw [ex, k]; ring)
  let y (j : Fin 4) : ℝ := (u j - x₀) * v j
  have rel : cof u 0 * y 0 + cof u 1 * y 1 + cof u 2 * y 2 + cof u 3 * y 3 = 0 := by
    have : cof u 0 * y 0 + cof u 1 * y 1 + cof u 2 * y 2 + cof u 3 * y 3 =
        shiftLead u v - x₀ * lead u v := by
      simp only [y, shiftLead, lead]; ring
    rw [this, ex, sub_self]
  obtain ⟨ρ, dρ, eρ⟩ := graph (h := 3) (fun j => u j.castSucc) (fun j => y j.castSucc)
    (inj.comp (Fin.castSucc_injective 3))
  have quad (a b c : ℝ) : cof u 0 * (a + b * u 0 + c * u 0^2) + cof u 1 * (a + b * u 1 + c * u 1^2) +
      cof u 2 * (a + b * u 2 + c * u 2^2) + cof u 3 * (a + b * u 3 + c * u 3^2) = 0 := by
    simp [cof]; ring
  have r0 : ρ.eval (u 0) = y 0 := eρ 0
  have r1 : ρ.eval (u 1) = y 1 := eρ 1
  have r2 : ρ.eval (u 2) = y 2 := eρ 2
  have s3 : cof u 3 ≠ 0 := by
    have a : u 0 - u 1 ≠ 0 := sub_ne_zero.mpr fun e => absurd (inj e) (by decide)
    have b : u 0 - u 2 ≠ 0 := sub_ne_zero.mpr fun e => absurd (inj e) (by decide)
    have c : u 1 - u 2 ≠ 0 := sub_ne_zero.mpr fun e => absurd (inj e) (by decide)
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero a b) c)
  have r3 : ρ.eval (u 3) = y 3 := by
    have q := quad (ρ.coeff 0) (ρ.coeff 1) (ρ.coeff 2)
    simp only [← quad_eval dρ] at q
    rw [r0, r1, r2] at q
    have : cof u 3 * (ρ.eval (u 3) - y 3) = 0 := by linear_combination q - rel
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left s3)
  have on (j : Fin 4) : (u j - x₀) * v j = ρ.eval (u j) := by
    fin_cases j
    · exact r0.symm
    · exact r1.symm
    · exact r2.symm
    · exact r3.symm
  refine ⟨ρ, dρ, fun k => h0 ?_, off, on⟩
  -- if ρ vanished at the pole, v would be affine in u
  have fac (x : ℝ) : ρ.eval x = (x - x₀) * (ρ.coeff 1 + ρ.coeff 2 * x₀ + ρ.coeff 2 * x) := by
    rw [quad_eval dρ] at k ⊢
    linear_combination k
  have ev (j : Fin 4) : v j = (ρ.coeff 1 + ρ.coeff 2 * x₀) + ρ.coeff 2 * u j + 0 * u j^2 := by
    have := on j
    rw [fac] at this
    rw [mul_left_cancel₀ (sub_ne_zero.mpr (off j)) this]; ring
  rw [lead, ev 0, ev 1, ev 2, ev 3]
  exact quad _ _ _

/-- The coordinates of four types. -/
def firsts (p : Fin 4 → Simplex (Fin 3)) (j : Fin 4) : ℝ := place (r := 2) (p j).1 0
def seconds (p : Fin 4 → Simplex (Fin 3)) (j : Fin 4) : ℝ := place (r := 2) (p j).1 1

/-- General position. -/
structure Good (p : Fin 4 → Simplex (Fin 3)) : Prop where
  int : ∀ j, Function.Injective (p j).1 ∧ ∀ i, 0 < (p j).1 i
  inj : Function.Injective (firsts p)
  nz : lead (firsts p) (seconds p) ≠ 0
  off : ∀ j, shiftLead (firsts p) (seconds p) - firsts p j * lead (firsts p) (seconds p) ≠ 0

variable {p : Fin 4 → Simplex (Fin 3)}

theorem Good.ten_or_twelve (G : Good p) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1) :
    size ⊤ (blend ⊤ p w) = 10 ∨ size ⊤ (blend ⊤ p w) = 12 := by
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  obtain ⟨ρ, H⟩ := exists_pole G.inj G.nz G.off
  set x₀ := shiftLead (firsts p) (seconds p) / lead (firsts p) (seconds p)
  by_cases two : (∃ q : Simplex (Fin 3), equation x₀ ρ (place (r := 2) q.1) = 0 ∧
      place (r := 2) q.1 0 < x₀) ∧
      ∃ q : Simplex (Fin 3), equation x₀ ρ (place (r := 2) q.1) = 0 ∧ x₀ < place (r := 2) q.1 0
  · obtain ⟨⟨q₁, c₁, l⟩, q₂, c₂, g⟩ := two
    exact .inr (size_eq (not_eleven p hw tw G.inj H G.int c₁ c₂ l g) (twelve p hw tw G.inj H))
  · left
    refine size_eq (not_nine p hw tw G.inj H G.int) ?_
    rcases not_and_or.mp two with k | k
    · refine ten p hw tw G.inj H one_ne_zero fun q hq => ?_
      rw [one_mul, sub_pos]
      exact lt_of_le_of_ne (not_lt.mp fun l => k ⟨q, hq, l⟩) (H.ne hq).symm
    · refine ten p hw tw G.inj H (σ := -1) (by norm_num) fun q hq => ?_
      have := lt_of_le_of_ne (not_lt.mp fun l => k ⟨q, hq, l⟩) (H.ne hq)
      linarith

/-- Two types on different sides of the pole. -/
theorem Good.is_twelve (G : Good p) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1)
    {i j : Fin 4} (l : firsts p i < shiftLead (firsts p) (seconds p) / lead (firsts p) (seconds p))
    (g : shiftLead (firsts p) (seconds p) / lead (firsts p) (seconds p) < firsts p j) :
    size ⊤ (blend ⊤ p w) = 12 := by
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  obtain ⟨ρ, H⟩ := exists_pole G.inj G.nz G.off
  exact size_eq (not_eleven p hw tw G.inj H G.int (on_curve p hw tw G.inj H i)
    (on_curve p hw tw G.inj H j) l g) (twelve p hw tw G.inj H)

theorem place_three (q : Simplex (Fin 3)) :
    place (r := 2) q.1 0 = q.1 0 * q.1 1 + q.1 0 * q.1 2 + q.1 1 * q.1 2 ∧
    place (r := 2) q.1 1 = q.1 0 * q.1 1 * q.1 2 := by
  have s := q.2.2
  have h := product (b := 3) q.1 1
  have h0 := product (b := 3) q.1 0
  simp only [Fin.prod_univ_three, Fin.sum_univ_three] at h h0
  have c0 := coords_zero q 0 rfl
  have c1 : coords q.1 1 = place (r := 2) q.1 0 := coords_succ (r := 2) q.1 0
  have c2 : coords q.1 2 = place (r := 2) q.1 1 := coords_succ (r := 2) q.1 1
  rw [c0, c1, c2] at h h0
  rw [Fin.sum_univ_three] at s
  norm_num at h h0
  have t : q.1 2 = 1 - q.1 0 - q.1 1 := by linarith
  rw [t] at h h0 ⊢
  constructor <;> linarith

theorem first_le (q : Simplex (Fin 3)) : place (r := 2) q.1 0 ≤ 1/3 := by
  have s := q.2.2
  rw [(place_three q).1]
  rw [Fin.sum_univ_three] at s
  nlinarith [sq_nonneg (q.1 0 - q.1 1), sq_nonneg (q.1 0 - q.1 2), sq_nonneg (q.1 1 - q.1 2)]

/-- The pole lies beyond all types. -/
theorem Good.is_ten (G : Good p) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1)
    (g : 1/3 < shiftLead (firsts p) (seconds p) / lead (firsts p) (seconds p)) :
    size ⊤ (blend ⊤ p w) = 10 := by
  have : IsProbabilityMeasure (blend ⊤ p w) := mix_law _ hw tw
  obtain ⟨ρ, H⟩ := exists_pole G.inj G.nz G.off
  refine size_eq (not_nine p hw tw G.inj H G.int) (ten p hw tw G.inj H (σ := -1) (by norm_num)
    fun q _ => ?_)
  have := first_le q
  linarith

variable {P : Measure (Simplex (Fin 3))}

theorem generic_good [IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin 4 => P), Good p := by
  let u (j : Fin 4) : MvPolynomial (Fin 4 × Fin 2) ℝ := MvPolynomial.X (j, 0)
  let v (j : Fin 4) : MvPolynomial (Fin 4 × Fin 2) ℝ := MvPolynomial.X (j, 1)
  let c0 := (u 1 - u 2) * (u 1 - u 3) * (u 2 - u 3)
  let c1 := -((u 0 - u 2) * (u 0 - u 3) * (u 2 - u 3))
  let c2 := (u 0 - u 1) * (u 0 - u 3) * (u 1 - u 3)
  let c3 := -((u 0 - u 1) * (u 0 - u 2) * (u 1 - u 2))
  let L := c0 * v 0 + c1 * v 1 + c2 * v 2 + c3 * v 3
  let S := c0 * (v 0 * u 0) + c1 * (v 1 * u 1) + c2 * (v 2 * u 2) + c3 * (v 3 * u 3)
  have eL (y : Fin 4 × Fin 2 → ℝ) : MvPolynomial.eval y L =
      lead (fun j => y (j, 0)) fun j => y (j, 1) := by
    simp [L, c0, c1, c2, c3, u, v, lead, cof]
  have eS (y : Fin 4 × Fin 2 → ℝ) (j : Fin 4) : MvPolynomial.eval y (S - u j * L) =
      shiftLead (fun j => y (j, 0)) (fun j => y (j, 1)) -
        y (j, 0) * lead (fun j => y (j, 0)) fun j => y (j, 1) := by
    rw [map_sub, map_mul, eL]
    simp [S, c0, c1, c2, c3, u, v, shiftLead, cof]
  have h1 := generic_place (r := 2) (h := 4) hP (R := L) (by
    intro k
    have := eL fun x => ![![0,1], ![1,0], ![2,0], ![3,0]] x.1 x.2
    rw [k, map_zero] at this
    norm_num [lead, cof] at this)
  have h2 : ∀ᵐ p ∂Measure.pi (fun _ : Fin 4 => P), ∀ j : Fin 4,
      MvPolynomial.eval (fun x : Fin 4 × Fin 2 => place (r := 2) (p x.1).1 x.2) (S - u j * L) ≠ 0 := by
    refine ae_all_iff.mpr fun j => generic_place (r := 2) (h := 4) hP (R := S - u j * L) ?_
    intro k
    by_cases j0 : j = 0
    · subst j0
      have := eS (fun x => ![![0,0], ![1,1], ![2,0], ![3,0]] x.1 x.2) 0
      rw [k, map_zero] at this
      norm_num [lead, shiftLead, cof] at this
    · have := eS (fun x => ![![0,1], ![1,0], ![2,0], ![3,0]] x.1 x.2) j
      rw [k, map_zero] at this
      fin_cases j
      · exact j0 rfl
      · norm_num [lead, shiftLead, cof] at this
      · norm_num [lead, shiftLead, cof] at this
      · norm_num [lead, shiftLead, cof] at this
  filter_upwards [generic_interior (r := 2) (h := 4) hP, generic_first (r := 2) (h := 4) hP 0, h1, h2]
    with p int inj h1 h2
  exact ⟨int, inj, by rw [eL] at h1; exact h1, fun j => by have := h2 j; rw [eS] at this; exact this⟩

theorem four_sizes [prob : IsProbabilityMeasure P] (hP : hasDensity P) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin 4 => P), ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      size ⊤ (blend ⊤ p w) = 10 ∨ size ⊤ (blend ⊤ p w) = 12 := by
  filter_upwards [generic_good hP] with p G w hw tw
  exact G.ten_or_twelve hw tw

end FiniteMath.LostTypical
