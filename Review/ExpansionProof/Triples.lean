module

public import Review.ExpansionProof.Place
public import Review.ExpansionProof.TriplesCodes

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

namespace Triples

variable {m k : ℕ}

/-! # Counting defect-three spaces by their nonsingleton blocks -/

/-- Count actual allowed spaces, independently of all choices of block
names, representatives and absolute block signs. -/
def systems (m : ℕ) (p : Multiset ℕ) : Finset (Space m) :=
  (planes m 3).filter fun V => ∃ (k : ℕ) (C : SignedCopy m k),
    k + 3 = m ∧ C.space = V ∧ profile C = p

theorem sum_profile (C : SignedCopy m k) : (profile C).sum = (active C.space).card :=
  (card_active C).symm

theorem systems_eq (m : ℕ) {p : Multiset ℕ}
    (hp : p = {4} ∨ p = {3, 2} ∨ p = {2, 2, 2}) :
    systems m p = (planes m 3).filter (fun V => (active V).card = p.sum) := by
  ext V
  rw [systems, mem_filter, mem_filter]
  refine and_congr_right fun hV => ⟨?_, ?_⟩
  · rintro ⟨_, C, -, rfl, rfl⟩
    exact (sum_profile C).symm
  · obtain ⟨k, C, hd, rfl⟩ := mem_three_iff.mp hV
    intro ha
    refine ⟨k, C, hd, rfl, ?_⟩
    rcases classify C hd with ⟨hs, he, -⟩|⟨hs, he, -⟩|⟨hs, he, -⟩ <;>
      rcases hp with rfl|rfl|rfl <;> simp [hs, he] at ha ⊢

theorem support_count (m s : ℕ) :
    ((planes m 3).filter (fun V => (active V).card = s)).card = (full s).card * m.choose s :=
  (card_planes_active m 3 s).trans (Nat.mul_comm ..)

/-- Counts of the three block profiles on an arbitrary set of labels. -/
theorem counts (m : ℕ) :
    (systems m {4}).card = 8 * m.choose 4 ∧
    (systems m {3, 2}).card = 80 * m.choose 5 ∧
    (systems m {2, 2, 2}).card = 120 * m.choose 6 := by
  rw [systems_eq m (p := {4}) (.inl rfl), systems_eq m (p := {3, 2}) (.inr (.inl rfl)),
    systems_eq m (p := {2, 2, 2}) (.inr (.inr rfl))]
  norm_num [support_count, four, five, six]

theorem sum_by_support (m : ℕ) (f : ℕ → ℝ) :
    (∑ V ∈ planes m 3, f (predCount V)) =
      ((planes m 3).filter (fun V => (active V).card = 4)).card * f 7 +
      ((planes m 3).filter (fun V => (active V).card = 5)).card * f 10 +
      ((planes m 3).filter (fun V => (active V).card = 6)).card * f 13 := by
  have hf (V) (hV : V ∈ planes m 3) : f (predCount V) =
      (if (active V).card = 4 then f 7 else 0) +
      (if (active V).card = 5 then f 10 else 0) +
      (if (active V).card = 6 then f 13 else 0) := by
    obtain ⟨k, C, hd, rfl⟩ := mem_three_iff.mp hV
    rcases classify C hd with ⟨hs, -, he⟩|⟨hs, -, he⟩|⟨hs, -, he⟩ <;> simp [hs, he]
  rw [sum_congr rfl hf, sum_add_distrib, sum_add_distrib]
  simp only [← sum_filter, sum_const, nsmul_eq_mul]

end Triples

/-- The signed systems at exact defect three, grouped by their number of
incident closed planes. The same sum specializes to either correction. -/
theorem triple_sum (m : ℕ) (f : ℕ → ℝ) :
    (∑ V ∈ planes m 3, f (predCount V)) =
      (8 : ℝ) * m.choose 4 * f 7 + 80 * m.choose 5 * f 10 + 120 * m.choose 6 * f 13 := by
  rw [Triples.sum_by_support]
  norm_num [Triples.support_count, Triples.four, Triples.five, Triples.six]

end FiniteMath.Boundary.Expansion.Sixth
end
