module

public import Review.BinaryProductProof.FrontPolytope
public import Review.BinaryProductProof.FrontHanner

@[expose] public section

/-! # The maximal pairs and an explicit bound

The maximal pairs of numbers of vertices and facets are the doubles of the elements of
`F_(d-1)`. The bound on the pairs that `m` steps reach gives an explicit bound for one number in
terms of the other. -/

noncomputable section
namespace SignProjection.Front

open Set
open SignProjection.Polytope

variable {d : ℕ} {K : Set (Space d)}

/-- The pairs of numbers of vertices and facets. -/
def sizes (d : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ K : Set (Space d), TwoLevel K ∧ p = ((vertices K).ncard, (facets K).ncard)}

theorem front_sizes (pos : 1 ≤ d) {a b : ℕ} (h : (a, b) ∈ front (d-1)) :
    (2*a, 2*b) ∈ sizes d := by
  obtain ⟨Q, -, two, hv, hf⟩ := front_hanner pos h
  exact ⟨Q, two, by rw [hv, hf]⟩

/-- The maximal pairs are the doubles of the elements of `F_(d-1)`. -/
theorem maximal_sizes (pos : 1 ≤ d) : {p | Maximal (fun q => q ∈ sizes d) p} =
    {p | ∃ a b, (a, b) ∈ front (d-1) ∧ p = (2*a, 2*b)} := by
  have bound : ∀ q ∈ sizes d, ∃ a b, (a, b) ∈ front (d-1) ∧ q ≤ (2*a, 2*b) := by
    rintro _ ⟨K, two, rfl⟩
    obtain ⟨a, b, h, hv, hf⟩ := polytope_below two pos
    exact ⟨a, b, h, hv, hf⟩
  ext p
  constructor
  · intro h
    obtain ⟨a, b, hab, le⟩ := bound p h.prop
    exact ⟨a, b, hab, le_antisymm le (h.le_of_ge (front_sizes pos hab) le)⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨front_sizes pos hab, fun q hq le => ?_⟩
    obtain ⟨a', b', hab', le'⟩ := bound q hq
    have le2 : (2*a, 2*b) ≤ (2*a', 2*b') := le.trans le'
    have l1 : 2*a ≤ 2*a' := le2.1
    have l2 : 2*b ≤ 2*b' := le2.2
    have eq := antichain hab (q := (a', b')) ⟨by change a ≤ a'; omega, by change b ≤ b'; omega⟩
      ⟨_, hab', le_rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact le'

/-- (stepbound) as a bound for the first number. -/
theorem Reach.explicit {m a b : ℕ} (h : Reach m a b) {v f : ℕ} (hv : v ≤ 2*a) (hf : f ≤ 2*b) :
    (v : ℝ) ≤ 2^m + (2 : ℝ)^(2*((m+1 : ℕ) : ℤ)-1-⌈(f : ℝ)/2⌉) := by
  have bound : (2 : ℝ)*a*2^b ≤ 2^m*2^b + 2*2^(2*m) := by exact_mod_cast h.bound
  have ceil : ⌈(f : ℝ)/2⌉ ≤ (b : ℤ) := by
    rw [Int.ceil_le]
    have : (f : ℝ) ≤ 2*b := by exact_mod_cast hf
    push_cast; linarith
  have power : (2 : ℝ)^(2*((m+1 : ℕ) : ℤ)-1-(b : ℤ)) * 2^b = 2*2^(2*m) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_one_add₀ two_ne_zero]
    congr 1; push_cast; ring
  have mono : (2 : ℝ)^(2*((m+1 : ℕ) : ℤ)-1-(b : ℤ)) ≤
      (2 : ℝ)^(2*((m+1 : ℕ) : ℤ)-1-⌈(f : ℝ)/2⌉) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  have two : (0 : ℝ) < 2^b := by positivity
  have first : (2 : ℝ)*a ≤ 2^m + (2 : ℝ)^(2*((m+1 : ℕ) : ℤ)-1-(b : ℤ)) := by
    refine le_of_mul_le_mul_right ?_ two
    rw [add_mul, power]; exact bound
  have : (v : ℝ) ≤ 2*a := by exact_mod_cast hv
  linarith

/-- Corollary 13. -/
theorem explicit_bound (two : TwoLevel K) (pos : 1 ≤ d) :
    ((vertices K).ncard : ℝ) ≤
      2^(d-1) + (2 : ℝ)^(2*(d : ℤ)-1-⌈((facets K).ncard : ℝ)/2⌉) ∧
    ((facets K).ncard : ℝ) ≤
      2^(d-1) + (2 : ℝ)^(2*(d : ℤ)-1-⌈((vertices K).ncard : ℝ)/2⌉) := by
  obtain ⟨a, b, h, hv, hf⟩ := polytope_below two pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' pos
  exact ⟨(front_reach h).explicit hv hf, (front_reach (front_swap h)).explicit hf hv⟩

theorem Reach.doubles {m a b : ℕ} (h : Reach m a b) (k : ℕ) : Reach (m+k) (2^k*a) (b+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := ih.double
    rwa [show 2*(2^k*a) = 2^(k+1)*a by ring] at this

/-- The pairs that attain the explicit bound. -/
theorem reach_sharp {d j : ℕ} (hj : j + 2 ≤ d) :
    Reach (d-1) (2^(d-2) + 2^(d-2-j)) (d+j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have := ((Reach.zero.doubles j).succ).doubles k
  convert this using 1
  · omega
  · rw [show j+2+k-2 = k+j by omega, show k+j-j = k by omega, pow_add]; ring
  · ring

theorem sharp_sizes {d j : ℕ} (hd : 2 ≤ d) (hj : j ≤ d-2) :
    (2^(d-1) + 2^(d-1-j), 2*(d+j)) ∈ sizes d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  obtain ⟨Q, hQ, hv, hf⟩ := (reach_sharp (d := m+1) (j := j) (by omega)).hanner
  refine ⟨Q, hQ.twoLevel.2.1, ?_⟩
  rw [hv, hf]
  refine Prod.ext ?_ rfl
  change 2^(m+1-1) + 2^(m+1-1-j) = 2*(2^(m+1-2) + 2^(m+1-2-j))
  rw [show m+1-1-j = (m+1-2-j)+1 by omega, show m+1-1 = (m+1-2)+1 by omega, pow_succ, pow_succ]
  ring

end SignProjection.Front
