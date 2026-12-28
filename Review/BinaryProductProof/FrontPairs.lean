module

public import Review.BinaryProductProof.FrontDefs

@[expose] public section

/-! # The sets `F_m`

They are finite, their elements are not comparable, reversing the pairs maps them to
themselves, and both steps preserve the pairs below them. Every element comes from `(1, 1)` by
`m` steps. For small `m` the sets are computed. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

/-! ## The order -/

/-- The pairs from which the maximal ones are taken. -/
def Step (m : ℕ) (q : ℕ × ℕ) : Prop :=
  ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))

theorem mem_front {m : ℕ} {p : ℕ × ℕ} : p ∈ front (m+1) ↔ Maximal (Step m) p := Iff.rfl

theorem step_finite {m : ℕ} (h : (front m).Finite) : {q | Step m q}.Finite := by
  refine ((h.image fun p => (2*p.1, p.2+1)).union (h.image fun p => (p.1+1, 2*p.2))).subset ?_
  rintro q ⟨a, b, hab, rfl | rfl⟩
  · exact .inl ⟨(a, b), hab, rfl⟩
  · exact .inr ⟨(a, b), hab, rfl⟩

theorem front_finite : ∀ m : ℕ, (front m).Finite
  | 0 => finite_singleton _
  | m + 1 => (step_finite (front_finite m)).subset fun _ h => (mem_front.1 h).prop

theorem Step.below {m : ℕ} {q : ℕ × ℕ} (h : Step m q) : Below (m+1) q := by
  obtain ⟨p, le, hp⟩ := (step_finite (front_finite m)).exists_le_maximal h
  exact ⟨p, hp, le⟩

/-- (antichain), l. 574. -/
theorem antichain {m : ℕ} {p q : ℕ × ℕ} (hp : p ∈ front m) (le : p ≤ q) (hq : Below m q) :
    q = p := by
  obtain ⟨r, hr, qr⟩ := hq
  cases m with
  | zero =>
    rw [show p = (1, 1) from hp] at le ⊢
    rw [show r = (1, 1) from hr] at qr
    exact le_antisymm qr le
  | succ m => exact le_antisymm (qr.trans ((mem_front.1 hp).2 (mem_front.1 hr).1 (le.trans qr))) le

/-- (frontstep), l. 576. -/
theorem Below.double {m a b : ℕ} (h : Below m (a, b)) : Below (m+1) (2*a, b+1) := by
  obtain ⟨⟨a', b'⟩, hq, le⟩ := h
  obtain ⟨p, hp, le'⟩ := Step.below ⟨a', b', hq, .inl rfl⟩
  have h1 : a ≤ a' := le.1
  have h2 : b ≤ b' := le.2
  exact ⟨p, hp, le_trans (Prod.mk_le_mk.2 ⟨by omega, by omega⟩) le'⟩

theorem Below.succ {m a b : ℕ} (h : Below m (a, b)) : Below (m+1) (a+1, 2*b) := by
  obtain ⟨⟨a', b'⟩, hq, le⟩ := h
  obtain ⟨p, hp, le'⟩ := Step.below ⟨a', b', hq, .inr rfl⟩
  have h1 : a ≤ a' := le.1
  have h2 : b ≤ b' := le.2
  exact ⟨p, hp, le_trans (Prod.mk_le_mk.2 ⟨by omega, by omega⟩) le'⟩

theorem front_swap {m a b : ℕ} (h : (a, b) ∈ front m) : (b, a) ∈ front m := by
  induction m generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (a, b) = (1, 1) from h)
    exact h
  | succ m ih =>
    have swap : ∀ a b, Step m (a, b) → Step m (b, a) := by
      rintro a b ⟨a', b', hab, e | e⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      · exact ⟨b', a', ih hab, .inr rfl⟩
      · exact ⟨b', a', ih hab, .inl rfl⟩
    refine ⟨swap _ _ (mem_front.1 h).prop, fun ⟨c, d⟩ hq le => ?_⟩
    have : (d, c) ≤ (a, b) := (mem_front.1 h).2 (swap _ _ hq) ⟨le.2, le.1⟩
    exact ⟨this.2, this.1⟩

theorem below_swap {m a b : ℕ} (h : Below m (a, b)) : Below m (b, a) := by
  obtain ⟨⟨a', b'⟩, hq, le⟩ := h
  exact ⟨(b', a'), front_swap hq, le.2, le.1⟩

theorem Below.mono {m : ℕ} {p q : ℕ × ℕ} (h : Below m q) (le : p ≤ q) : Below m p := by
  obtain ⟨r, hr, le'⟩ := h
  exact ⟨r, hr, le.trans le'⟩

theorem Below.cases {m a b : ℕ} (h : Below (m+1) (a, b)) :
    ∃ a' b', (a', b') ∈ front m ∧ ((a ≤ 2*a' ∧ b ≤ b'+1) ∨ (a ≤ a'+1 ∧ b ≤ 2*b')) := by
  obtain ⟨p, hp, le⟩ := h
  obtain ⟨a', b', hab, rfl | rfl⟩ := (mem_front.1 hp).prop
  · exact ⟨a', b', hab, .inl ⟨le.1, le.2⟩⟩
  · exact ⟨a', b', hab, .inr ⟨le.1, le.2⟩⟩

/-! ## Steps from `(1, 1)` -/

theorem front_reach {m a b : ℕ} (h : (a, b) ∈ front m) : Reach m a b := by
  induction m generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (a, b) = (1, 1) from h)
    exact .zero
  | succ m ih =>
    obtain ⟨a', b', hab, e | e⟩ := (mem_front.1 h).prop <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    · exact (ih hab).double
    · exact (ih hab).succ

/-- The name `Reach.below` is taken by Lean. -/
theorem Reach.le_front {m a b : ℕ} (h : Reach m a b) : Below m (a, b) := by
  induction h with
  | zero => exact ⟨(1, 1), rfl, le_rfl⟩
  | double _ ih => exact ih.double
  | succ _ ih => exact ih.succ

theorem Reach.swap {m a b : ℕ} (h : Reach m a b) : Reach m b a := by
  induction h with
  | zero => exact .zero
  | double _ ih => exact ih.succ
  | succ _ ih => exact ih.double

theorem Reach.lower {m a b : ℕ} (h : Reach m a b) : m + 1 ≤ b := by
  induction h with
  | zero => exact le_rfl
  | double _ ih => omega
  | succ _ ih => omega

/-- (stepbound), l. 734, multiplied by two. -/
theorem Reach.bound {m a b : ℕ} (h : Reach m a b) : 2*a*2^b ≤ 2^m*2^b + 2*2^(2*m) := by
  induction h with
  | zero => norm_num
  | @double m a b _ ih =>
    calc 2*(2*a)*2^(b+1) = 4*(2*a*2^b) := by ring
      _ ≤ 4*(2^m*2^b + 2*2^(2*m)) := by gcongr
      _ = _ := by ring
  | @succ m a b r ih =>
    have low := r.lower
    have key : (2^b - 2*2^m : ℤ)*((2^m-2)*2^b - 4*2^m) ≥ 0 := by
      rcases r with _ | r | r
      · norm_num
      all_goals rename_i m a b
      · rcases m with _ | m
        · cases r; norm_num
        · have h1 : (4 : ℤ) ≤ 2^(m+1+1) := by
            rw [pow_succ, pow_succ]; linarith [one_le_pow₀ (n := m) (one_le_two (α := ℤ))]
          have h2 : (2*2^(m+1+1) : ℤ) ≤ 2^(b+1) := by
            rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two low
          exact mul_nonneg (by linarith) (by nlinarith)
      · rcases m with _ | m
        · cases r; norm_num
        · have h1 : (4 : ℤ) ≤ 2^(m+1+1) := by
            rw [pow_succ, pow_succ]; linarith [one_le_pow₀ (n := m) (one_le_two (α := ℤ))]
          have h2 : (2*2^(m+1+1) : ℤ) ≤ 2^(2*b) := by
            rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two low
          exact mul_nonneg (by linarith) (by nlinarith)
    have ih' : (2*a*2^b : ℤ) ≤ 2^m*2^b + 2*(2^m)^2 := by
      rw [← pow_mul, mul_comm m 2]; exact_mod_cast ih
    have pos : (0 : ℤ) < 2^b := by positivity
    have goal : (2*(a+1)*2^(2*b) : ℤ) ≤ 2^(m+1)*2^(2*b) + 2*2^(2*(m+1)) := by
      rw [show (2 : ℤ)^(2*b) = (2^b)^2 by rw [← pow_mul, mul_comm],
        show (2 : ℤ)^(2*(m+1)) = 4*(2^m)^2 by rw [← pow_mul, mul_comm m 2]; ring,
        show (2 : ℤ)^(m+1) = 2*2^m from pow_succ' 2 m]
      generalize (2 : ℤ)^m = x at *
      generalize (2 : ℤ)^b = y at *
      linarith [mul_le_mul_of_nonneg_right ih' pos.le]
    exact_mod_cast goal

/-! ## Small dimensions -/

def both (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image (fun p => (2*p.1, p.2+1)) ∪ S.image (fun p => (p.1+1, 2*p.2))

/-- `F_m` as a finite set that can be computed. -/
def table : ℕ → Finset (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => (both (table m)).filter fun p => ∀ q ∈ both (table m), p ≤ q → q ≤ p

theorem mem_both {S : Finset (ℕ × ℕ)} {q : ℕ × ℕ} : q ∈ both S ↔
    ∃ a b, (a, b) ∈ S ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b)) := by
  simp only [both, Finset.mem_union, Finset.mem_image, Prod.exists]
  constructor
  · rintro (⟨a, b, h, rfl⟩ | ⟨a, b, h, rfl⟩)
    · exact ⟨a, b, h, .inl rfl⟩
    · exact ⟨a, b, h, .inr rfl⟩
  · rintro ⟨a, b, h, rfl | rfl⟩
    · exact .inl ⟨a, b, h, rfl⟩
    · exact .inr ⟨a, b, h, rfl⟩

theorem front_table : ∀ m, front m = ↑(table m)
  | 0 => by simp [front, table]
  | m + 1 => by
    ext p
    have key : ∀ q : ℕ × ℕ, (∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) ↔
        q ∈ both (table m) := fun q => by rw [front_table m, mem_both]; rfl
    simp only [front, mem_ofPred_eq, key, Maximal, table, Finset.coe_filter]

/-- The doubles of `F_m`, from a computed list. -/
theorem front_double {m : ℕ} (T : Finset (ℕ × ℕ))
    (h : (table m).image (fun p => (2*p.1, 2*p.2)) = T) :
    {p | ∃ a b, (a, b) ∈ front m ∧ p = (2*a, 2*b)} = ↑T := by
  rw [front_table, ← h]
  ext p
  simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a, b, h, e⟩ => ⟨a, b, h, e.symm⟩, fun ⟨a, b, h, e⟩ => ⟨a, b, h, e.symm⟩⟩

/-- Two sets with at most `2^(m-1)` elements each lie below `F_m` for `1 ≤ m ≤ 4`. -/
theorem below_half {m : ℕ} (pos : 1 ≤ m) (le : m ≤ 4) : Below m (2^(m-1), 2^(m-1)) := by
  have key : Below m (2^(m-1), 2^(m-1)) ↔ ∃ q ∈ table m, (2^(m-1), 2^(m-1)) ≤ q := by
    rw [Below, front_table]; rfl
  rw [key]
  interval_cases m <;> decide +kernel

end SignProjection.Front
