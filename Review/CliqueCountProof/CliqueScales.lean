module

public import Review.CliqueCountProof.CliqueCode

@[expose] public section
/-!
# Finding a scale with a short description

At threshold q, charge the vertices missing more than q members of C
and add the total missing incidences on the other vertices divided by q.
The proof uses only integers, clearing denominators at each step.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

def mass (G : SimpleGraph V) (C : Finset V) (q : ℕ) :=
  ∑ v ∈ active G C q, #(missed G C v)

def middle (G : SimpleGraph V) (C : Finset V) (p q : ℕ) :=
  active G C q \ active G C p

lemma active_mono (G : SimpleGraph V) (C : Finset V) {p q : ℕ} (h : p ≤ q) :
    active G C p ⊆ active G C q := by
  intro v hv
  obtain ⟨hv,hd⟩ := mem_active.mp hv
  exact mem_active.mpr ⟨hv,hd.trans h⟩

lemma expensive_anti (G : SimpleGraph V) (C : Finset V) {p q : ℕ} (h : p ≤ q) :
    expensive G C q ⊆ expensive G C p := by
  intro v hv
  obtain ⟨hv,hd⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,h.trans_lt hd⟩

lemma mass_bound (G : SimpleGraph V) (C : Finset V) (p : ℕ) :
    mass G C p ≤ #(Cᶜ) * p := by
  apply le_trans (sum_le_card_nsmul _ _ p (fun v hv => (mem_active.mp hv).2))
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

private lemma step_bounds (G : SimpleGraph V) (C : Finset V) {p q : ℕ} (h : p ≤ q) :
    #(expensive G C p) = #(expensive G C q) + #(middle G C p q) ∧
    mass G C q ≤ mass G C p + #(middle G C p q) * q := by
  have sub := active_mono G C h
  constructor
  · have aux (r : ℕ) : #(active G C r) + #(expensive G C r) = #(Cᶜ) :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have hh := card_sdiff_add_card_eq_card sub
    have := aux p
    have := aux q
    unfold middle
    omega
  · have hb := sum_le_card_nsmul (middle G C p q) (fun v => #(missed G C v)) q
      (fun v hv => (mem_active.mp (mem_sdiff.mp hv).1).2)
    rw [smul_eq_mul] at hb
    unfold mass
    rw [← sum_sdiff sub,add_comm]
    exact Nat.add_le_add_left hb _

/-- Every failure consumes a fixed amount of the total charge, whether
the reason is too many middle vertices or too many small incidences. -/
private lemma step_arithmetic {p R a K m M t u e f : ℕ}
    (hr : 1 ≤ R) (ha : 0 < a) (hroom : K*m*a+1 ≤ R)
    (ht : t = u + M) (he : f ≤ e + M * (p*R))
    (fail : ¬ (M ≤ m ∧ e ≤ p*R / a)) :
    (K*m+(K+1)*u)*(p*R)+f ≤ ((K+1)*t*p+e)*R := by
  have pay : K*m*(p*R)+e ≤ K*M*(p*R)+e*R := by
    by_cases hm : M ≤ m
    · have hlarge := (Nat.div_lt_iff_lt_mul ha).mp (lt_of_not_ge (fun hh => fail ⟨hm,hh⟩))
      calc
        _ ≤ K*m*(e*a)+e := Nat.add_le_add_right (Nat.mul_le_mul_left _ hlarge.le) _
        _ = e*(K*m*a+1) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ hroom).trans (Nat.le_add_left _ _)
    · exact Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_of_not_ge hm)))
        (Nat.le_mul_of_pos_right _ hr)
  calc
    _ ≤ (K*m+(K+1)*u)*(p*R) + (e + M*(p*R)) := Nat.add_le_add_left he _
    _ = K*m*(p*R)+e+((K+1)*u+M)*(p*R) := by ring
    _ ≤ K*M*(p*R)+e*R+((K+1)*u+M)*(p*R) := Nat.add_le_add_right pay _
    _ = _ := by rw [ht]; ring

theorem find_scale (G : SimpleGraph V) (C : Finset V) (p : ℕ → ℕ) (m : ℕ → ℕ)
    (R a K t : ℕ) (hr : 1 ≤ R) (ha : 0 < a) (hp : 0 < p 0)
    (seq : ∀ i, p (i+1) = p i * R)
    (room : ∀ i < t, K*m i*a+1 ≤ R)
    (total : (K+1)*#(expensive G C (p 0)) + #(Cᶜ) < K * ∑ i ∈ range t, m i) :
    ∃ i < t, #(middle G C (p i) (p (i+1))) ≤ m i ∧
      mass G C (p i) ≤ p (i+1) / a := by
  let B := (K+1)*#(expensive G C (p 0)) + #(Cᶜ)
  by_contra hn
  have pot (i : ℕ) (hi : i ≤ t) :
      (K * (∑ j ∈ range i, m j) + (K+1)*#(expensive G C (p i))) * p i + mass G C (p i)
        ≤ B*p i := by
    induction i with
    | zero =>
      dsimp only [B]
      rw [sum_range_zero,mul_zero,zero_add,add_mul _ (#(Cᶜ))]
      exact Nat.add_le_add_left (mass_bound G C _) _
    | succ i ih =>
      have inc : p i ≤ p (i+1) := by rw [seq]; exact Nat.le_mul_of_pos_right _ hr
      obtain ⟨drop,grow⟩ := step_bounds G C inc
      have fail : ¬ (#(middle G C (p i) (p (i+1))) ≤ m i ∧ mass G C (p i) ≤ p (i+1) / a) :=
        fun h => hn ⟨i,hi,h⟩
      have step := step_arithmetic (p := p i) hr ha (room i hi) drop
        (show mass G C (p (i+1)) ≤ mass G C (p i) + #(middle G C (p i) (p (i+1))) * (p i*R)
          by rw [← seq]; exact grow) (by rw [← seq]; exact fail)
      rw [← seq i] at step
      have prev := Nat.mul_le_mul_right R (ih (by omega))
      rw [mul_assoc B,← seq] at prev
      refine le_trans ?_ prev
      rw [sum_range_succ,mul_add K,add_assoc (K * _),add_mul,add_assoc]
      refine (Nat.add_le_add_left step _).trans (le_of_eq ?_)
      rw [seq i]
      ring
  have pos (i : ℕ) : 0 < p i := by
    induction i with
    | zero => exact hp
    | succ i ih => rw [seq]; exact Nat.mul_pos ih hr
  have final := pot t le_rfl
  have unpaid : B * p t < (K * ∑ i ∈ range t, m i) * p t :=
    Nat.mul_lt_mul_of_pos_right total (pos t)
  rw [add_mul] at final
  omega

end CliqueCounts
