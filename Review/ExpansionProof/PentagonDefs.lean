module

public import Review.ExpansionProof.CoreHalf

@[expose] public section

/-!
# A five-input chart with one full output and two triples

After one orientation for each input and output the three rows are
all unsigned sums. The two proper supports determine the shape.
-/

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset Function
open scoped Classical

variable {m : ℕ} {V : Space m}

structure Pentagon (P : Chart V 5) where
  p : Fin m
  q : Fin m
  r : Fin m
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  pivots : P.pivots = {p,q,r}
  full : support (P.form p) = univ
  left : (support (P.form q)).card = 3
  right : (support (P.form r)).card = 3
  distinct : support (P.form q) ≠ support (P.form r)
  a : Fin 5 → Bool
  b : Fin m → Bool
  orient : ∀ i ∈ P.pivots, ∀ j, coeff (P.form i) j =
    if j ∈ support (P.form i) then sign (b i) * sign (a j) else 0

namespace Pentagon

variable {P : Chart V 5} (D : Pentagon P)

theorem form_apply (i : Fin m) (hi : i ∈ P.pivots) (x : Fin 5 → ℝ) :
    P.form i x = sign (D.b i) * ∑ j ∈ support (P.form i), sign (D.a j) * x j := by
  rw [form_sum,mul_sum]
  symm
  apply sum_subset_zero_on_sdiff (subset_univ _)
  · intro j hj
    have hz : coeff (P.form i) j = 0 := by simpa using (mem_sdiff.mp hj).2
    exact mul_eq_zero_of_right _ hz
  · intro j hj
    change _ = x j * coeff (P.form i) j
    simp only [D.orient i hi,hj,ite_true]
    ring

include D in
theorem labels : m = 8 := by
  have h := P.card_pivots
  rw [D.pivots] at h
  have hp := D.pq
  have hq := D.pr
  have hr := D.qr
  simp [hp,hq,hr] at h
  omega

end Pentagon
end FiniteMath.Boundary.Core
end
