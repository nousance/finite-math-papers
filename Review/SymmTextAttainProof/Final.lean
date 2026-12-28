module

public import Review.SymmTextAttainProof.Hubs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-! # Attainment in Proposition 9.1, for alphabets containing zero -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix
open scoped Classical

variable {K : Type} [Field K]

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- Matrices with `Aᵀ = εA`, strict upper entries in the sets `A i j`, diagonal entries in `D i`. -/
def Admissible {n : ℕ} (ε : K) (A : Fin n → Fin n → Finset K) (D : Fin n → Finset K) :
    Set (Matrix (Fin n) (Fin n) K) :=
  {M | Mᵀ = ε • M ∧ (∀ i j, i < j → M i j ∈ A i j) ∧ ∀ i, M i i ∈ D i}

theorem admissible_finite {n : ℕ} (ε : K) (A : Fin n → Fin n → Finset K) (D : Fin n → Finset K) :
    (Admissible ε A D).Finite := by
  let B : Fin n → Fin n → Finset K := fun i j =>
    if i < j then A i j else if j < i then (A j i).image (ε * ·) else D i
  refine ((grid B).finite_toSet.subset fun M hM => ?_ : Set.Finite (α := Fin n → Fin n → K) (Admissible ε A D))
  obtain ⟨h1, h2, h3⟩ := hM
  refine mem_coe.2 (mem_grid.2 fun i j => ?_)
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [B, h, if_true]; exact h2 i j h
  · simp only [B, lt_irrefl, if_false]; exact h3 i
  · simp only [B, h, h.not_gt, if_true, if_false]
    refine mem_image.2 ⟨_, h2 j i h, ?_⟩
    exact (congrFun (congrFun h1 j) i).symm

def full {n : ℕ} (ε : K) (A : Fin n → Fin n → Finset K) : Fin n → Fin n → Finset K := fun i j =>
  if i < j then A i j else if j < i then (A j i).image (ε * ·) else {0}

theorem full_fair {n a : ℕ} {ε : K} (hε : ε*ε = 1) {A : Fin n → Fin n → Finset K}
    (hA : ∀ i j, i < j → (A i j).card = a ∧ 0 ∈ A i j) : Fair ε a (full ε A) := by
  have inj : Function.Injective (ε * ·) := fun x y h => by
    have : ε * (ε*x) = ε * (ε*y) := congrArg _ h
    simpa [← mul_assoc, hε] using this
  constructor
  · intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · simp only [full, h, if_true]; exact (hA i j h).1
    · simp only [full, h, h.not_gt, if_true, if_false]; rw [card_image_of_injective _ inj]; exact (hA j i h).1
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [full, h, if_true]; exact (hA i j h).2
    · simp [full]
    · simp only [full, h, h.not_gt, if_true, if_false]; exact mem_image.2 ⟨0, (hA j i h).2, mul_zero _⟩
  · intro i; simp [full]
  · intro i j x hx
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [full, h, if_true] at hx
      simp only [full, h, h.not_gt, if_true, if_false]; exact mem_image_of_mem _ hx
    · simp [full] at hx ⊢; simp [hx]
    · simp only [full, h, h.not_gt, if_true, if_false] at hx
      simp only [full, h, if_true]
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      rwa [← mul_assoc, hε, one_mul]

theorem ranked_le {n a s : ℕ} {ε : K} {A : Fin n → Fin n → Finset K}
    {D : Fin n → Finset K} (hD : ∀ i, 0 ∈ D i) (S : Set (Matrix (Fin n) (Fin n) K))
    (hS : ∀ M ∈ Admissible ε A D, M.rank = s → M ∈ S) (fin : S.Finite) :
    (ranked ε (full ε A) s).card ≤ S.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun M => Matrix.of M) (fun M hM => ?_) (fun _ _ _ _ h => h) fin
  obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hM)
  obtain ⟨h3, h4⟩ := mem_fam.1 h1
  refine hS _ ⟨?_, fun i j h => ?_, fun i => ?_⟩ h2
  · ext i j; simpa using h4 i j
  · have := h3 i j; simp only [full, h, if_true] at this; exact this
  · have := h3 i i; simp only [full, lt_irrefl, if_false, mem_singleton] at this
    rw [of_apply, this]; exact hD i

theorem lower_real {a : ℕ} (ha : 2 ≤ a) {x : ℝ} {p q N : ℕ} (h : a^p ≤ a^q * N) (hx : x ≤ p - q) :
    (a:ℝ)^x ≤ N := by
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have a0 : (0:ℝ) < a := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le a1 hx).trans ?_
  rw [Real.rpow_sub a0, div_le_iff₀ (by positivity), Real.rpow_natCast, Real.rpow_natCast, mul_comm]
  exact_mod_cast h

theorem ranked_lower [CharZero K] {n t : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) {ε : K} (hε : ε*ε = 1)
    (hp : ε = 1 ∨ Even t) {a : ℕ} (ha : 2 ≤ a) {A : Fin n → Fin n → Finset K} (hA : Fair ε a A) :
    (a:ℝ)^(lead n t - 3*n) ≤ (ranked ε A t).card := by
  have nt : (t:ℝ) ≤ n := by exact_mod_cast htn
  have t2 : (2:ℝ) ≤ t := by exact_mod_cast ht
  rcases le_total ((t:ℝ)^2/2) (n*t/2 - (t:ℝ)^2/8) with h | h
  · rw [lead, max_eq_right h]
    obtain ⟨h', e⟩ := Nat.even_or_odd' t
    rcases e with e | e
    · have k := low_even (n := n) (h := h') (by omega) hε ha hA
      rw [← e] at k
      have k' : a^(h'.choose 2 + h'*(n-h')) ≤ a^h' * (ranked ε A t).card := by
        rw [pow_add]; exact k.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _))
      refine lower_real ha k' ?_
      have e' : (t:ℝ) = 2*h' := by exact_mod_cast e
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two, Nat.cast_sub (by omega), e']
      have : (0:ℝ) ≤ h' := Nat.cast_nonneg _
      nlinarith
    · rcases hp with rfl | hp
      swap
      · rw [e] at hp; exact absurd hp (by simp)
      obtain ⟨m, rfl⟩ : ∃ m, h' = m+1 := ⟨h'-1, by omega⟩
      have e1 : t = 2*m+3 := by omega
      have k := low_odd (n := n) (h := m) (by omega) ha hA
      rw [← e1] at k
      have k' : a^(m.choose 2 + m*(n-3-m)) ≤ a^m * (ranked 1 A t).card := by
        rw [pow_add]; exact k.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _))
      refine lower_real ha k' ?_
      have e' : (t:ℝ) = 2*m+3 := by exact_mod_cast e1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two, Nat.cast_sub (by omega), Nat.cast_sub (by omega), e']
      have : (0:ℝ) ≤ m := Nat.cast_nonneg _
      push_cast
      nlinarith
  · rw [lead, max_eq_left h]
    have k := high_nat ht htn hε hp ha hA
    have k' : a^(t.choose 2) ≤ a^(2*t) * (ranked ε A t).card := by
      refine k.trans (Nat.mul_le_mul_right _ ?_)
      rw [pow_mul, sq]; exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ha) _
    refine lower_real ha k' ?_
    rw [Nat.cast_choose_two]; push_cast
    nlinarith

theorem lead_pred {n t : ℝ} (ht : 1 ≤ t) (hn : t ≤ n) : lead n t ≤ lead n (t-1) + n := by
  unfold lead
  rw [← max_add_add_right]
  exact max_le_max (by nlinarith) (by nlinarith)

/-- The lower half of the second part of Proposition 9.1. The loss is at most `4n` in the
exponent, for every field of characteristic zero, every `a ≥ 2` and all position-dependent sets. -/
theorem attained [CharZero K] {n t a : ℕ} (ha : 2 ≤ a) (ht : 2 ≤ t) (htn : t ≤ n) (ε : K)
    (hε : ε = 1 ∨ ε = -1) (A : Fin n → Fin n → Finset K) (D : Fin n → Finset K)
    (hA : ∀ i j, i < j → (A i j).card = a ∧ 0 ∈ A i j) (hD : ∀ i, 0 ∈ D i) :
    (ε = 1 ∨ Even t → (a:ℝ)^(lead n t - 4*n) ≤ {M ∈ Admissible ε A D | M.rank = t}.ncard) ∧
    (a:ℝ)^(lead n t - 4*n) ≤ {M ∈ Admissible ε A D | M.rank ≤ t}.ncard := by
  have hεε : ε*ε = 1 := by rcases hε with rfl | rfl <;> simp
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have fair := full_fair hεε hA
  have fin : ∀ P : Matrix (Fin n) (Fin n) K → Prop, {M ∈ Admissible ε A D | P M}.Finite := fun P =>
    (admissible_finite ε A D).subset fun _ h => h.1
  constructor
  · intro hp
    refine (Real.rpow_le_rpow_of_exponent_le a1 (by linarith)).trans
      ((ranked_lower ht htn hεε hp ha fair).trans ?_)
    exact_mod_cast ranked_le (s := t) (a := a) hD {M ∈ Admissible ε A D | M.rank = t} (fun M h1 h2 => ⟨h1, h2⟩) (fin _)
  · by_cases hp : ε = 1 ∨ Even t
    · refine (Real.rpow_le_rpow_of_exponent_le a1 (by linarith)).trans
        ((ranked_lower ht htn hεε hp ha fair).trans ?_)
      exact_mod_cast ranked_le (s := t) (a := a) hD {M ∈ Admissible ε A D | M.rank ≤ t} (fun M h1 h2 => ⟨h1, h2.le⟩) (fin _)
    · push Not at hp
      have odd : Odd t := hp.2
      obtain ⟨m, rfl⟩ := odd
      have e := lead_pred (t := ((2*m+1 : ℕ):ℝ)) (n := n) (by exact_mod_cast (by omega : 1 ≤ 2*m+1)) (by exact_mod_cast htn)
      have e2 : ((2*m+1 : ℕ):ℝ) - 1 = ((2*m : ℕ):ℝ) := by push_cast; ring
      rw [e2] at e
      refine (Real.rpow_le_rpow_of_exponent_le a1 (by linarith)).trans
        ((ranked_lower (t := 2*m) (by omega) (by omega) hεε (.inr (even_two_mul m)) ha fair).trans ?_)
      exact_mod_cast ranked_le (s := 2*m) (a := a) hD {M ∈ Admissible ε A D | M.rank ≤ 2*m+1} (fun M h1 h2 => ⟨h1, by omega⟩) (fin _)

theorem add_rank {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : (A+B).rank ≤ A.rank + B.rank := by
  have e : A + B = (fromCols A B) * (fromRows 1 1 : Matrix (Fin n ⊕ Fin n) (Fin n) K) := by
    rw [fromCols_mul_fromRows]; simp
  have e2 : fromCols A B = (fromCols 1 1 : Matrix (Fin n) (Fin n ⊕ Fin n) K) * fromBlocks A 0 0 B := by
    rw [fromCols_mul_fromBlocks]; simp
  rw [e, ← SymmBias.rank_diagonal_blocks]
  refine (rank_mul_le_left _ _).trans ?_
  rw [e2]; exact rank_mul_le_right _ _

/-- A common alphabet without zero, free symmetric model: shift one letter to zero. -/
theorem shifted [CharZero K] {n t a : ℕ} (ha : 2 ≤ a) (ht : 2 ≤ t) (htn : t ≤ n)
    (Γ : Finset K) (hΓ : Γ.card = a) :
    (a:ℝ)^(lead n t - 5*n) ≤ {M ∈ Admissible 1 (fun _ _ : Fin n => Γ) (fun _ => Γ) | M.rank ≤ t}.ncard := by
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have nt : (t:ℝ) ≤ n := by exact_mod_cast htn
  obtain ⟨g, hg⟩ : Γ.Nonempty := card_pos.1 (by omega)
  have fin : {M ∈ Admissible 1 (fun _ _ : Fin n => Γ) (fun _ => Γ) | M.rank ≤ t}.Finite :=
    (admissible_finite _ _ _).subset fun _ h => h.1
  let J : Matrix (Fin n) (Fin n) K := Matrix.of fun _ _ => g
  have rJ : J.rank ≤ 1 := by
    have : J = vecMulVec (fun _ => g) fun _ => 1 := by ext i j; simp [J, vecMulVec_apply]
    rw [this]; exact rank_vecMulVec_le _ _
  rcases Nat.lt_or_ge t 3 with h | h
  · obtain rfl : t = 2 := by omega
    have : 0 < {M ∈ Admissible 1 (fun _ _ : Fin n => Γ) (fun _ => Γ) | M.rank ≤ 2}.ncard :=
      (Set.ncard_pos fin).2 ⟨J, ⟨by ext i j; simp [J], fun _ _ _ => hg, fun _ => hg⟩, rJ.trans one_le_two⟩
    refine (Real.rpow_le_one_of_one_le_of_nonpos a1 ?_).trans (by exact_mod_cast this)
    unfold lead
    push_cast at nt ⊢
    have := max_le (show (2:ℝ)^2/2 ≤ 5*n by linarith) (show (n:ℝ)*2/2 - 2^2/8 ≤ 5*n by linarith)
    linarith
  · have inj : Function.Injective (· - g) := sub_left_injective
    have k := (attained ha (t := t-1) (by omega) (by omega) 1 (.inl rfl) (fun _ _ : Fin n => Γ.image (· - g))
      (fun _ => Γ.image (· - g)) (fun _ _ _ => ⟨by rw [card_image_of_injective _ inj, hΓ],
        mem_image.2 ⟨g, hg, sub_self g⟩⟩) fun _ => mem_image.2 ⟨g, hg, sub_self g⟩).2
    have h3 : (3:ℝ) ≤ t := by exact_mod_cast h
    have e := lead_pred (t := (t:ℝ)) (n := n) (by linarith) nt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at k
    refine (Real.rpow_le_rpow_of_exponent_le a1 (by linarith)).trans (k.trans ?_)
    have back : ∀ x, x ∈ Γ.image (· - g) → x + g ∈ Γ := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; simpa using hy
    refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn (fun M => M + J) ?_ (fun _ _ _ _ h => add_right_cancel h) fin)
    rintro M ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨?_, fun i j hij => back _ (h2 i j hij), fun i => back _ (h3 i)⟩, ?_⟩
    · rw [transpose_add, h1]; ext i j; simp [J]
    · exact (add_rank _ _).trans (by omega)

end FiniteMath.SymmText
