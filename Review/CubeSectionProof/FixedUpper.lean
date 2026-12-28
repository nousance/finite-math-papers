module

public import Review.CubeSectionProof.FixedCode

@[expose] public section
/-!
# Fixed-density upper bound with the sharp degree

For every real threshold α above 2^(−d−1), the cardinality is bounded
by a constant times (k+1)^(2^d−1). Translations are permitted.
-/
noncomputable section
namespace CubeSections
open Finset Unary
open scoped Classical

/-- All affine section sizes at or above a fixed density. -/
def upperTail (k : ℕ) (α : ℝ) := {n ∈ sizes k | α * 2^k ≤ (n:ℝ)}

def allowance (d r : ℕ) := headLimit (2^(d+1)) + 2^headLimit (2^(d+1))*r

lemma dense_description {ι J : Type*} [DecidableEq ι] {s : Finset ι}
    (a : J → ι → ℝ) (b : J → ℝ) {d r : ℕ}
    (hd : Dense d r #s #(solutions s a b)) :
    Description #s (allowance d r) d #(solutions s a b) := by
  have h : 2^#s ≤ 2^(d+1)*#(solutions s a b) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos r)
    have h' := (Nat.mul_le_mul_left (2^#s) (Nat.le_add_right (2^r) (2^(d+1)))).trans hd.le
    rwa [mul_comm (2^r) _,← mul_assoc] at h'
  obtain ⟨X,hx,hc,hu⟩ := bounded_head a s b h
  rw [split_count hx] at hd ⊢
  have eq : #s = #X+#(s \ X) := (card_sdiff_add_card_eq_card hx).symm.trans (add_comm _ _)
  have ht : Dense d r (#X+#(s \ X)) (∑ x ∈ X.powerset, #(solutions (s \ X) a (shift a b x))) :=
    by rwa [← eq]
  have he := describe hu ht (H := allowance d r)
    (Nat.add_le_add hc (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc)))
  rwa [← eq] at he

theorem fixed_integer_bound (k d r : ℕ) :
    {n ∈ sizes k | Dense d r k n}.ncard ≤
      Description.constant (allowance d r) d * (k+1)^(2^d-1) := by
  have hs : {n ∈ sizes k | Dense d r k n} ⊆
      (Description.book k (allowance d r) d : Set ℕ) := by
    rintro n ⟨⟨m,V,o,hv,rfl⟩,hd⟩
    obtain ⟨I,f,e,t,h,hI⟩ := project V
    obtain ⟨a,b,he⟩ := coordinates V o e t h
    have hk : #(univ : Finset I) = k := by rw [card_univ,hI,hv]
    rw [he,← hk] at hd ⊢
    exact Description.mem_book (dense_description a b hd)
  exact (Set.ncard_le_ncard hs).trans (by rw [Set.ncard_coe_finset]; exact Description.book_bound ..)

lemma threshold {α : ℝ} {d : ℕ} (h : 1 < α*2^(d+1)) :
    ∃ r, ∀ (k n : ℕ), α * 2^k ≤ (n:ℝ) → Dense d r k n := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((2:ℝ)^(d+1)/(α*2^(d+1)-1)) (by norm_num : (1:ℝ)<2)
  have hp := (div_lt_iff₀ (by linarith : 0 < α*2^(d+1)-1)).mp hr
  refine ⟨r,fun k n hn => ?_⟩
  have hd : (2:ℝ)^k * (2^r+2^(d+1)) < 2^(d+1)*(2^r*n) := by
    have h1 := mul_lt_mul_of_pos_left hp (by positivity : (0:ℝ) < 2^k)
    have h2 := mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ 2^(d+1)*2^r)
    linarith
  unfold Unary.Dense
  exact_mod_cast hd

theorem fixed_upper {α : ℝ} {d : ℕ} (h : 1 < α*2^(d+1)) :
    ∃ C : ℕ, ∀ k, (upperTail k α).ncard ≤ C * (k+1)^(2^d-1) := by
  obtain ⟨r,hr⟩ := threshold h
  refine ⟨Description.constant (allowance d r) d,fun k => ?_⟩
  apply le_trans _ (fixed_integer_bound k d r)
  apply Set.ncard_le_ncard _ ((finite_sizes k).subset (Set.sep_subset ..))
  exact fun _ hn => ⟨hn.1,hr _ _ hn.2⟩

end CubeSections
