module

public import Review.CliqueCountProof.CliquePackets

@[expose] public section
/-!
# A single maximizing resolution controls all the trailing intervals
-/
noncomputable section
namespace CliqueCounts.Window
open Finset
open scoped Classical

/-- A quadratic term prices the loss of resolution. A maximizer gives
a bound for each threshold B+t places below it, even if the maximizer
is an endpoint of the allowed range. -/
theorem select {B K D T P : ℕ} (hB : 0 < B) (ht : T ≤ B*K)
    (gap : 2*B*D+P^2 < T^2) (H : ℕ → ℕ) (hH : ∀ m, H m ≤ D) :
    ∃ m ≤ T, P ≤ m ∧ ∀ t, H (m-(B+t)) ≤ H m + (m+K*t) := by
  let f := fun m => 2*B*H m + m^2
  obtain ⟨m,hm,hi⟩ := exists_max_image (range (T+1)) f
    ⟨T,mem_range.mpr (by omega)⟩
  have le : m ≤ T := Nat.le_of_lt_succ (mem_range.mp hm)
  refine ⟨m,le,?_,?_⟩
  · have h := hi T (mem_range.mpr (by omega))
    have z := Nat.mul_le_mul_left (2*B) (hH m)
    unfold f at h
    nlinarith
  · intro t
    have h : f (m-(B+t)) ≤ f m := hi _ (mem_range.mpr (by omega))
    have sq : m^2 ≤ (m-(B+t))^2 + 2*B*(m+K*t) := by
      have e : m ≤ (m-(B+t)) + (B+t) := by omega
      have ht' := Nat.mul_le_mul_right t (le.trans ht)
      nlinarith [Nat.mul_le_mul_left m e, Nat.mul_le_mul_left (m-(B+t)) e,
        Nat.mul_le_mul_right (B+t) (Nat.sub_le m (B+t))]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*B by omega)
    rw [mul_add]
    unfold f at h
    omega

variable {V : Type*} [Fintype V]

def Near (G : SimpleGraph V) (C : Finset V) (a m B K : ℕ) : Prop :=
  ∀ t, #{v ∈ active G C (2^(a+m)) | 2^(a+(m-(B+t))) < #(missed G C v)} ≤ m+K*t

theorem select_resolution {G : SimpleGraph V} {C : Finset V} {B K D T P a : ℕ}
    (hB : 0 < B) (ht : T ≤ B*K) (gap : 2*B*D+P^2 < T^2)
    (hh : #(expensive G C (2^a)) ≤ D) :
    ∃ m ≤ T, P ≤ m ∧ Near G C a m B K := by
  let H := fun m => #(expensive G C (2^(a+m)))
  have le (m : ℕ) : H m ≤ D :=
    (card_le_card (expensive_anti G C (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right a m)))).trans hh
  obtain ⟨m,hm,hp,h⟩ := select hB ht gap H le
  refine ⟨m,hm,hp,fun t => ?_⟩
  let A := expensive G C (2^(a+m))
  let L := expensive G C (2^(a+(m-(B+t))))
  have sub : A ⊆ L := expensive_anti G C (Nat.pow_le_pow_right (by decide) (by omega))
  apply le_trans (b := #(L \ A))
  · apply card_le_card
    intro v hv
    obtain ⟨ha,hd⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hd⟩,(mem_sdiff.mp ha).2⟩
  · have e : #(L \ A) + H m = H (m-(B+t)) := card_sdiff_add_card_eq_card sub
    have := h t
    omega

end CliqueCounts.Window
