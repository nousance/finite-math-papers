module

public import Review.ExpansionProof.TripodSupports

@[expose] public section

/-!
# Relative orientation of the last triple

In the second arrangement the third output uses the two noncommon
inputs of the first pair. Exchange on a common input of that pair.
The second output then has opposite relative signs on the two
noncommon inputs. The unchanged third output must align with it.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Module Finset Function
open scoped Classical

variable {m : ℕ} {V : Space m} (P : Chart V 5) {p q r : Fin m}

/-- Enforced minus sign in the 123,124,(3,-4,5) arrangement. -/
theorem opposite_relative_signs (hp : p ∈ P.pivots) (hq : q ∈ P.pivots) (hpq : p ≠ q)
    (ht : ∀ (Q : Chart V 5) i j, ternary (coeff (Q.form i) j))
    (f : Equiv.Perm (Fin 5)) (hA : support (P.form p) = {f 0,f 1,f 2})
    (hB : support (P.form q) = {f 0,f 1,f 3}) (hD : support (P.form r) = {f 2,f 3,f 4})
    {u v : Bool} (hu : coeff (P.form q) (f 0) = sign u * coeff (P.form p) (f 0))
    (hv : coeff (P.form r) (f 2) = sign v * coeff (P.form p) (f 2)) :
    sign v * coeff (P.form r) (f 3) = -(sign u * coeff (P.form q) (f 3)) := by
  have ha : coeff (P.form p) (f 0) ≠ 0 := mem_support.mp (by simp [hA])
  have hc : coeff (P.form p) (f 2) ≠ 0 := mem_support.mp (by simp [hA])
  have hd : coeff (P.form q) (f 3) ≠ 0 := mem_support.mp (by simp [hB])
  have hrc : coeff (P.form r) (f 2) ≠ 0 := mem_support.mp (by simp [hD])
  have hrd : coeff (P.form r) (f 3) ≠ 0 := mem_support.mp (by simp [hD])
  have hpd : coeff (P.form p) (f 3) = 0 := by
    simpa using (show f 3 ∉ support (P.form p) by simp [hA])
  have hqc : coeff (P.form q) (f 2) = 0 := by
    simpa using (show f 2 ∉ support (P.form q) by simp [hB])
  have hra : coeff (P.form r) (f 0) = 0 := by
    simpa using (show f 0 ∉ support (P.form r) by simp [hD])
  obtain ⟨Q,hj,hidx,-,hQ⟩ := P.exchange hp ha
  have hq' : q ∈ Q.pivots := by
    rw [Q.mem_pivots]
    intro j
    by_cases h : j = f 0
    · rwa [h,hj]
    · rw [hidx j h]
      exact P.mem_pivots.mp hq j
  have hca : f 2 ≠ f 0 := f.injective.ne (by decide)
  have hda : f 3 ≠ f 0 := f.injective.ne (by decide)
  have hqc' : coeff (Q.form q) (f 2) = -(sign u * coeff (P.form p) (f 2)) := by
    rw [hQ q _ hca,hqc,hu,mul_left_comm (_ / _) (sign u),div_mul_cancel₀ _ ha,zero_sub]
  have hqd' : coeff (Q.form q) (f 3) = coeff (P.form q) (f 3) := by
    rw [hQ q _ hda,hpd,zero_div,zero_mul,sub_zero]
  have hrc' : coeff (Q.form r) (f 2) = coeff (P.form r) (f 2) := by
    rw [hQ r _ hca,hra,mul_zero,sub_zero]
  have hrd' : coeff (Q.form r) (f 3) = coeff (P.form r) (f 3) := by
    rw [hQ r _ hda,hra,mul_zero,sub_zero]
  obtain ⟨w,hw⟩ := Q.aligned hq' r ht
  have hc' := hw (f 2) (by rw [hqc']; exact neg_ne_zero.mpr (mul_ne_zero (sign_ne_zero _) hc))
    (by rwa [hrc'])
  have hd' := hw (f 3) (by rwa [hqd']) (by rwa [hrd'])
  rw [hrc',hqc',hv] at hc'
  rw [hrd',hqd'] at hd'
  have he : sign v = -(sign w * sign u) := by
    apply mul_right_cancel₀ hc
    rw [hc',mul_neg,neg_mul,mul_assoc]
  rw [hd',he]
  calc
    _ = -(sign u * coeff (P.form q) (f 3) * (sign w * sign w)) := by ring
    _ = _ := by rw [sign_mul_self,mul_one]

end FiniteMath.Boundary.Core.Chart
end
