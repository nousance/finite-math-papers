module

public import Review.CliqueCountProof.CliqueSchedule

@[expose] public section
/-!
# Correcting the higher digits

A single vertex contributes any one power up through 2^m.
Two suffice for 2^(m+1). Binary expansion then pays one per
intervening place with no effect on the lower residue.
-/
noncomputable section
namespace CliqueCounts
namespace Attaches

variable {m b w d : ℕ}

private lemma powers (h : b+w = m+1) (hd : d < 2^(w+1)) :
    ∃ k ≤ w+2, Attaches m k (2^b*d) := by
  induction w generalizing b d with
  | zero =>
    rw [Nat.add_zero] at h
    rw [h]
    have : d = 0 ∨ d = 1 := by norm_num at hd; omega
    rcases this with rfl|rfl
    · exact ⟨0,by omega,by simpa using zero m⟩
    · have one := single (le_refl m)
      exact ⟨2,by omega,by simpa [pow_succ,mul_two] using one.add one⟩
  | succ w ih =>
    have ht : d/2 < 2^(w+1) := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rw [← pow_succ]; exact hd)
    obtain ⟨k,hk,at'⟩ := ih (b := b+1) (by omega) ht
    have eq : 2^b*d = 2^(b+1)*(d/2) + 2^b*(d%2) := by
      rw [pow_succ,mul_assoc,← Nat.mul_add,add_comm (2*(d/2)),Nat.mod_add_div]
    rw [eq]
    rcases (show d%2 = 0 ∨ d%2 = 1 by omega) with h0|h1
    · exact ⟨k,by omega,by simpa [h0]⟩
    · exact ⟨k+1,by omega,by simpa [h1] using at'.add (single (show b ≤ m by omega))⟩

theorem correct (h : b ≤ m+1) (hd : d < 2^(m+2)) (hm : 2^b ∣ d) :
    ∃ k ≤ m+1-b+2, Attaches m k d := by
  obtain ⟨x,rfl⟩ := hm
  have hw : b+(m+1-b) = m+1 := Nat.add_sub_of_le h
  apply powers hw
  apply (Nat.mul_lt_mul_left (Nat.two_pow_pos b)).mp
  rwa [← pow_add,← add_assoc,hw]

end Attaches

theorem simple_count {z y : ℕ} (hy : 2^z ≤ y) (hu : y < 2^(z+1)) :
    ∃ v ≤ 2*z+3, y ∈ spectrum v := by
  have h : y-2^z < 2^(z+2) := (Nat.sub_le _ _).trans_lt
    (hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨k,hk,part⟩ := Attaches.correct (Nat.zero_le _) h (by simp)
  exact ⟨z+k,by omega,by simpa [Nat.add_sub_of_le hy] using part.mem⟩

end CliqueCounts
