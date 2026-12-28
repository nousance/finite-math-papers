module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace FiniteMath.Review.ExpansionIndex.Minimal

/-- Reducing a positive modulus to a divisor can only increase the zero atom. -/
def DivisorAntitone (P : ℕ → ℝ) : Prop :=
  ∀ {r q : ℕ}, 0 < q → r ∣ q → P q ≤ P r

/-- The least offending divisor of q, with the bounds it forces on every proper divisor. -/
def FirstOffender (P : ℕ → ℝ) (α : ℝ) (q q₀ : ℕ) : Prop :=
  1 < q₀ ∧ q₀ ∣ q ∧ max (16 / (q₀ : ℝ)) α < P q₀ ∧
  (∀ r : ℕ, r ∣ q → max (16 / (r : ℝ)) α < P r → q₀ ≤ r) ∧
  (∀ r : ℕ, r ∣ q₀ → r < q₀ → P r ≤ 16 / (r : ℝ) ∧ (r : ℝ) < 16 / α)

/-- The zero atom remains above α at every divisor of q₀. Hence the failure of
the strict test at a proper divisor can only come from the 16/r term. -/
theorem exists_first_offender {P : ℕ → ℝ} (hP : DivisorAntitone P) (h1 : P 1 ≤ 1)
    {q : ℕ} (hq : 0 < q) {α : ℝ} (hα : 0 < α)
    (hbad : max (16 / (q : ℝ)) α < P q) :
    ∃ q₀ : ℕ, FirstOffender P α q q₀ := by
  classical
  have hex : ∃ r : ℕ, r ∣ q ∧ max (16 / (r : ℝ)) α < P r := ⟨q, dvd_refl _, hbad⟩
  let q₀ := Nat.find hex
  have hs : q₀ ∣ q ∧ max (16 / (q₀ : ℝ)) α < P q₀ := Nat.find_spec hex
  have hpos := Nat.pos_of_dvd_of_pos hs.1 hq
  have hne : q₀ ≠ 1 := by
    intro he
    have hh : 16 / (q₀ : ℝ) < P q₀ := (le_max_left _ _).trans_lt hs.2
    rw [he] at hh
    have : 16 / ((1 : ℕ) : ℝ) < 1 := hh.trans_le h1
    norm_num at this
  refine ⟨q₀, Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hpos.ne', hne⟩, hs.1, hs.2,
    fun _ hr hb => Nat.find_min' hex ⟨hr, hb⟩, ?_⟩
  intro r hr hlt
  have hlo : α < P r := ((le_max_right _ _).trans_lt hs.2).trans_le (hP hpos hr)
  have hcap : P r ≤ 16 / (r : ℝ) := by
    apply le_of_not_gt
    intro h
    exact Nat.find_min hex hlt ⟨hr.trans hs.1, max_lt h hlo⟩
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hr hpos)
  refine ⟨hcap, (lt_div_iff₀ hα).mpr ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hrpos).mp (hlo.trans_le hcap)

/-- Remove the entire p-primary factor, for any chosen prime divisor p. -/
theorem coprime_prime_power_factor {q₀ p : ℕ} (hq₀ : 1 < q₀)
    (hp : p.Prime) (hd : p ∣ q₀) :
    ∃ d t : ℕ, q₀ = d * t ∧ 0 < d ∧ d < q₀ ∧ IsPrimePow t ∧ p ∣ t ∧ d.Coprime t := by
  have hn : q₀ ≠ 0 := (zero_lt_one.trans hq₀).ne'
  have he := hp.factorization_pos_of_dvd hn hd
  let t := p ^ q₀.factorization p
  let d := q₀ / t
  have hprod : q₀ = d * t := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self q₀ p).symm
  have hdpos : 0 < d := Nat.ordCompl_pos p hn
  have ht : 1 < t := one_lt_pow₀ hp.one_lt he.ne'
  have hdlt : d < q₀ := (lt_mul_of_one_lt_right hdpos ht).trans_eq hprod.symm
  exact ⟨d, t, hprod, hdpos, hdlt, hp.isPrimePow.pow he.ne',
    dvd_pow_self p he.ne', (Nat.coprime_ordCompl hp hn).symm.pow_right _⟩

/-- Split the least offending modulus into a prime power and a coprime factor d.
Minimality bounds both d and its zero atom. -/
theorem exists_minimal_split {P : ℕ → ℝ} (hP : DivisorAntitone P) (h1 : P 1 ≤ 1)
    {q : ℕ} (hq : 0 < q) {α : ℝ} (hα : 0 < α)
    (hbad : max (16 / (q : ℝ)) α < P q) :
    ∃ d t : ℕ, 0 < d ∧ IsPrimePow t ∧ d.Coprime t ∧ FirstOffender P α q (d * t) ∧
      P d ≤ 16 / (d : ℝ) ∧ (d : ℝ) < 16 / α := by
  obtain ⟨q₀, hfirst⟩ := exists_first_offender hP h1 hq hα hbad
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hfirst.1.ne'
  obtain ⟨d, t, he, hdpos, hdlt, ht, _, hcop⟩ :=
    coprime_prime_power_factor hfirst.1 hp hd
  have hdvd : d ∣ q₀ := ⟨t, he⟩
  have hbound := hfirst.2.2.2.2 d hdvd hdlt
  rw [he] at hfirst
  exact ⟨d, t, hdpos, ht, hcop, hfirst, hbound⟩

/-- The finite index set for the geometric intervals covering probabilities above α. -/
def levelIndices (α : ℝ) : Finset ℕ :=
  Finset.range (⌊Real.log (1 / α) / Real.log (3 / 2)⌋₊ + 1)

/-- Lower endpoint of the interval with index k. -/
def level (α : ℝ) (k : ℕ) : ℝ := α * (3 / 2 : ℝ) ^ k

/-- Every probability in (α, 1] lies in one of the listed half-open intervals. -/
theorem exists_geometric_level {α p : ℝ} (hα : 0 < α) (hp : α < p) (h1 : p ≤ 1) :
    ∃ k ∈ levelIndices α, level α k ≤ p ∧ p < 3 * level α k / 2 := by
  let r : ℝ := 3 / 2
  have hr : 1 < r := by norm_num [r]
  have hrpos := zero_lt_one.trans hr
  have hlr := Real.log_pos hr
  have hratio := div_pos (hα.trans hp) hα
  have hlp := Real.log_nonneg ((one_le_div hα).mpr hp.le)
  let k := ⌊Real.log (p / α) / Real.log r⌋₊
  have hk : k ∈ levelIndices α := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log hratio (div_le_div_of_nonneg_right h1 hα.le)) hlr.le)
  have hlo : r ^ k ≤ p / α := by
    rw [← Real.log_le_log_iff (pow_pos hrpos k) hratio, Real.log_pow]
    exact (le_div_iff₀ hlr).mp (Nat.floor_le (div_nonneg hlp hlr.le))
  have hhi : p / α < r ^ (k + 1) := by
    rw [← Real.log_lt_log_iff hratio (pow_pos hrpos _), Real.log_pow, Nat.cast_add_one]
    exact (div_lt_iff₀ hlr).mp (Nat.lt_floor_add_one _)
  refine ⟨k, hk, ?_, ?_⟩
  · change α * r ^ k ≤ p
    rw [mul_comm]
    exact (le_div_iff₀ hα).mp hlo
  · calc
      p < r ^ (k + 1) * α := (div_lt_iff₀ hα).mp hhi
      _ = 3 * level α k / 2 := by
        rw [pow_succ]
        unfold level r
        ring

/-- For threshold exp(-s) the list has exactly floor(s / log(3/2)) + 1 indices. -/
theorem card_levelIndices_exp_neg (s : ℝ) :
    (levelIndices (Real.exp (-s))).card = ⌊s / Real.log (3 / 2)⌋₊ + 1 := by
  rw [levelIndices, Finset.card_range, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

variable {ι κ Y : Type*} [Fintype ι] [Fintype Y]

/-- A weighted zero atom modulo q for the integral row v against the words x. -/
def modularAtom (μ : Y → ℝ) (x : Y → ι → ℤ) (v : ι → ℤ) (q : ℕ) : ℝ :=
  ∑ y, if (q : ℤ) ∣ (∑ i, v i * x y i) then μ y else 0

/-- The coordinates of v generate one modulo q. -/
def Primitive (v : ι → ℤ) (q : ℕ) : Prop :=
  ∃ c : ι → ℤ, (q : ℤ) ∣ (∑ i, v i * c i) - 1

/-- Every column of A pairs with v to zero modulo q. -/
def Annihilates (v : ι → ℤ) (A : ι → κ → ℤ) (q : ℕ) : Prop :=
  ∀ j, (q : ℤ) ∣ (∑ i, v i * A i j)

variable {v : ι → ℤ} {A : ι → κ → ℤ} {d q : ℕ} {μ : Y → ℝ} {x : Y → ι → ℤ}

/-- A witness generating one still generates one after reduction. -/
theorem primitive_of_dvd (hv : Primitive v q) (hd : d ∣ q) : Primitive v d := by
  obtain ⟨c, hc⟩ := hv
  exact ⟨c, (Int.natCast_dvd_natCast.mpr hd).trans hc⟩

/-- The same integer coefficients annihilate all columns at the smaller modulus. -/
theorem annihilates_of_dvd (hA : Annihilates v A q) (hd : d ∣ q) : Annihilates v A d := by
  exact fun j => (Int.natCast_dvd_natCast.mpr hd).trans (hA j)

/-- Every word passes the test at modulus one. -/
theorem modularAtom_one (μ : Y → ℝ) (x : Y → ι → ℤ) (v : ι → ℤ) :
    modularAtom μ x v 1 = ∑ y, μ y := by
  simp [modularAtom]

/-- Every word counted before reduction is counted afterwards. The weights need
only be nonnegative for this comparison. -/
theorem modularAtom_antitone (hμ : ∀ y, 0 ≤ μ y) (x : Y → ι → ℤ) (v : ι → ℤ) :
    DivisorAntitone (modularAtom μ x v) := by
  intro d q _ hd
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : (q : ℤ) ∣ (∑ i, v i * x y i)
  · have hy' := (Int.natCast_dvd_natCast.mpr hd).trans hy
    rw [ite_eq_left hy, ite_eq_left hy']
  · rw [ite_eq_right hy]
    split
    · exact hμ y
    · exact le_rfl

/-- A primitive annihilator with an excessive zero atom yields a reduced witness
at a listed level. The integer row itself does not change. -/
theorem exists_reduced_witness (hμ : ∀ y, 0 ≤ μ y) (hmass : ∑ y, μ y ≤ 1)
    (hq : 0 < q) (hv : Primitive v q) (hA : Annihilates v A q)
    {α : ℝ} (hα : 0 < α)
    (hbad : max (16 / (q : ℝ)) α < modularAtom μ x v q) :
    ∃ d t : ℕ, ∃ k ∈ levelIndices α,
      0 < d ∧ IsPrimePow t ∧ d.Coprime t ∧
      FirstOffender (modularAtom μ x v) α q (d * t) ∧
      Primitive v (d * t) ∧ Annihilates v A (d * t) ∧
      modularAtom μ x v d ≤ 16 / (d : ℝ) ∧ (d : ℝ) < 16 / α ∧
      level α k ≤ modularAtom μ x v (d * t) ∧
      modularAtom μ x v (d * t) < 3 * level α k / 2 := by
  have hmono : DivisorAntitone (modularAtom μ x v) := modularAtom_antitone hμ x v
  have h1 : modularAtom μ x v 1 ≤ 1 := (modularAtom_one μ x v).trans_le hmass
  obtain ⟨d, t, hd, ht, hcop, hs, hcap, hsize⟩ := exists_minimal_split hmono h1 hq hα hbad
  have hdvd := hs.2.1
  have hlo : α < modularAtom μ x v (d * t) := (le_max_right _ _).trans_lt hs.2.2.1
  have hhi : modularAtom μ x v (d * t) ≤ 1 :=
    (hmono (zero_lt_one.trans hs.1) (one_dvd _)).trans h1
  obtain ⟨k, hk, hinterval⟩ := exists_geometric_level hα hlo hhi
  exact ⟨d, t, k, hk, hd, ht, hcop, hs, primitive_of_dvd hv hdvd, annihilates_of_dvd hA hdvd, hcap, hsize, hinterval⟩

#print axioms exists_first_offender
#print axioms coprime_prime_power_factor
#print axioms exists_minimal_split
#print axioms exists_geometric_level
#print axioms card_levelIndices_exp_neg
#print axioms primitive_of_dvd
#print axioms annihilates_of_dvd
#print axioms modularAtom_one
#print axioms modularAtom_antitone
#print axioms exists_reduced_witness

end FiniteMath.Review.ExpansionIndex.Minimal
end
