module

public import FiniteMath.Corank.Lift

@[expose] public section

/-!
# Support of dyadic kernel vectors

Successive doubling reduces a nonzero dyadic kernel vector to a nonzero
vector killed by two. Its nonzero coordinates are all equal, so each row
of the binary matrix meets its support an even number of times. This
produces a nonzero mod-two kernel vector with no larger support.
-/

noncomputable section
namespace Reduction
open Matrix Finset SignRank

variable {n k J : ℕ} {W : Square n} {τ : ℝ}

section Descent

/-- Doubling keeps the kernel equation and can only shrink the support. -/
theorem descend {R : Type*} [CommRing R] {m b : ℕ} {M : Matrix (Fin m) (Fin n) R}
    {v : Fin n → R} (hv : v ≠ 0) (hM : M *ᵥ v = 0) (hb : (2^b : ℕ) • v = 0) :
    ∃ w : Fin n → R, w ≠ 0 ∧ M *ᵥ w = 0 ∧ (2 : ℕ) • w = 0 ∧
      ∀ i, w i ≠ 0 → v i ≠ 0 := by
  induction b generalizing v with
  | zero =>
    rw [pow_zero, one_smul] at hb
    exact (hv hb).elim
  | succ b ih =>
    by_cases h : (2 : ℕ) • v = 0
    · exact ⟨v, hv, hM, h, fun _ hi => hi⟩
    rw [pow_succ, mul_smul] at hb
    obtain ⟨w, hw, hMw, h2, hs⟩ := ih h (by rw [mulVec_smul, hM, smul_zero]) hb
    refine ⟨w, hw, hMw, h2, fun i hi he => hs i hi ?_⟩
    rw [Pi.smul_apply, he, smul_zero]

private lemma unique_two {N : ℕ} [NeZero N] {a b : ZMod N}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : (2 : ℕ) • a = 0) (hb' : (2 : ℕ) • b = 0) : a = b := by
  let : NeZero a := ⟨ha⟩
  let : NeZero b := ⟨hb⟩
  have h := ZMod.val_neg_of_ne_zero a
  have g := ZMod.val_neg_of_ne_zero b
  rw [two_nsmul] at ha' hb'
  rw [neg_eq_iff_add_eq_zero.mpr ha'] at h
  rw [neg_eq_iff_add_eq_zero.mpr hb'] at g
  apply ZMod.val_injective N
  have haN := a.val_lt
  have hbN := b.val_lt
  omega

private lemma row_sum {R : Type*} [Semiring R] [DecidableEq R] (W : Square n)
    (v : Fin n → R) (a : R) (he : ∀ i, v i ≠ 0 → v i = a) (i : Fin n) :
    (Lift.bits R W *ᵥ v) i = #{j | W i j ∧ v j ≠ 0} • a := by
  rw [← sum_const, sum_filter]
  change (∑ j, (if W i j then (1 : R) else 0) * v j) = _
  refine sum_congr rfl fun j _ => ?_
  by_cases hv : v j = 0
  · simp [hv]
  cases hw : W i j
  · simp
  · simpa [hv] using he j hv

/-- The mod-two indicator of the support of a nonzero order-two vector
is a kernel vector with exactly that support. -/
theorem order_two {v : Fin n → ZMod (2^J)} (hv : v ≠ 0)
    (hM : Lift.bits (ZMod (2^J)) W *ᵥ v = 0) (h2 : (2 : ℕ) • v = 0) :
    ∃ w : Sparse.Vec n, w ≠ 0 ∧ Sparse.Kills W w ∧ ∀ i, w i ≠ 0 ↔ v i ≠ 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
  have hp' : v p ≠ 0 := hp
  have htwo (i : Fin n) : (2 : ℕ) • v i = 0 := congrFun h2 i
  have he (i : Fin n) (hi : v i ≠ 0) : v i = v p := unique_two hi hp' (htwo i) (htwo p)
  have hord : addOrderOf (v p) = 2 := addOrderOf_eq_prime (htwo p) hp'
  let w : Sparse.Vec n := fun i => if v i ≠ 0 then 1 else 0
  have hs (i : Fin n) : w i ≠ 0 ↔ v i ≠ 0 := by simp [w]
  have hw (i : Fin n) (hi : w i ≠ 0) : w i = 1 := ite_eq_left ((hs i).mp hi)
  refine ⟨w, Function.ne_iff.mpr ⟨p, (hs p).mpr hp'⟩, ?_, hs⟩
  unfold Sparse.Kills
  funext i
  have h : (Lift.bits (ZMod (2^J)) W *ᵥ v) i = 0 := congrFun hM i
  rw [row_sum W v (v p) he, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord] at h
  change (Lift.bits (ZMod 2) W *ᵥ w) i = 0
  rw [row_sum W w 1 hw, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff]
  simpa only [hs] using h

/-- A binary kernel vector supported on a subset of the original support. -/
theorem subset_kernel {v : Fin n → ZMod (2^J)} (hv : v ≠ 0)
    (hM : Lift.bits (ZMod (2^J)) W *ᵥ v = 0) :
    ∃ w : Sparse.Vec n, w ≠ 0 ∧ Sparse.Kills W w ∧ ∀ i, w i ≠ 0 → v i ≠ 0 := by
  have hJ : (2^J : ℕ) • v = 0 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  obtain ⟨u, hu, hMu, h2, hs⟩ := descend hv hM hJ
  obtain ⟨w, hw, hMw, he⟩ := order_two hu hMu h2
  exact ⟨w, hw, hMw, fun i hi => hs i ((he i).mp hi)⟩

theorem support_bound (h : ∀ w ∈ Sparse.short n τ, ¬ Sparse.Kills W w)
    {v : Fin n → ZMod (2^J)} (hv : v ≠ 0) (hM : Lift.bits (ZMod (2^J)) W *ᵥ v = 0) :
    τ * n < (#{i | v i ≠ 0} : ℝ) := by
  obtain ⟨w, hw, hMw, hs⟩ := subset_kernel hv hM
  have hle : Sparse.weight w ≤ #{i | v i ≠ 0} :=
    card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hs i (mem_filter.mp hi).2⟩
  by_contra! he
  exact h w (Sparse.mem_short.mpr ⟨hw, (Nat.cast_le.mpr hle).trans he⟩) hMw

end Descent

section Projection

/-- Omitting k coordinates can lose at most k elements of the support. -/
lemma omitted {A : Type*} [Zero A] [DecidableEq A] (v : Fin n → A)
    (ρ : Fin (n-k) → Fin n) (hρ : Function.Injective ρ) :
    #{i | v i ≠ 0} ≤ #{i | v (ρ i) ≠ 0} + k := by
  have hz : #{i | v (ρ i) = 0} ≤ #{i | v i = 0} := by
    rw [← card_image_of_injective _ hρ]
    refine card_le_card fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  have h := card_filter_add_card_filter_not (s := univ) (fun i => v i = 0)
  have h' := card_filter_add_card_filter_not (s := univ) (fun i => v (ρ i) = 0)
  rw [card_univ, Fintype.card_fin] at h h'
  change #{i | ¬ v i = 0} ≤ #{i | ¬ v (ρ i) = 0} + k
  omega

theorem projected_support_bound (h : ∀ w ∈ Sparse.short n τ, ¬ Sparse.Kills W w)
    (hτ : 0 ≤ τ) (hk : (k : ℝ) ≤ τ / 2 * n) {v : Fin n → ZMod (2^J)}
    (hv : v ≠ 0) (hM : Lift.bits (ZMod (2^J)) W *ᵥ v = 0)
    (ρ : Fin (n-k) → Fin n) (hρ : Function.Injective ρ) :
    τ / 2 * ((n-k : ℕ) : ℝ) ≤ (#{i | v (ρ i) ≠ 0} : ℝ) := by
  have hlo := support_bound h hv hM
  have hhi := (Nat.cast_le (α := ℝ)).mpr (omitted v ρ hρ)
  rw [Nat.cast_add] at hhi
  have hdim : τ / 2 * ((n-k : ℕ) : ℝ) ≤ τ / 2 * n :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  linarith

/-- Density of each nonzero graph support among the nonpivot coordinates.
The conclusion is in the form used for sampling the middle block. -/
theorem rest_support_bound (S : Corner.Positions n k)
    (h : ∀ w ∈ Sparse.short n τ, ¬ Sparse.Kills W w)
    (hτ : 0 ≤ τ) (hk : (k : ℝ) ≤ τ / 2 * n) {v : Fin n → ZMod (2^J)}
    (hv : v ≠ 0) (hM : Lift.bits (ZMod (2^J)) W *ᵥ v = 0) :
    τ / 2 * Fintype.card (Fin (n-k)) ≤ (#{i | v (Corner.rest S i) ≠ 0} : ℝ) := by
  rw [Fintype.card_fin]
  apply projected_support_bound h hτ hk hv hM
  unfold Corner.rest
  exact (S.valᶜ.orderEmbOfFin (show S.valᶜ.card = n-k by
    rw [card_compl, Fintype.card_fin, S.property])).injective

end Projection

/-- Realize the prescribed permutation of the nonpivot coordinates in
the three-block order. Its first m images form the middle block. -/
theorem ordering {a m : ℕ} (I : Corner.Positions n k) (σ : Equiv.Perm (Fin (n-k)))
    (hm : m ≤ n-k) (he : n-k = a + m + m) (hk : k ≤ n) :
    ∃ E : Fin n ≃ Fin k ⊕ Fin a ⊕ Fin m ⊕ Fin m,
      (∀ i, E.symm (.inl i) = Corner.pick I i) ∧
      ∀ j : Fin m, E.symm (.inr (.inr (.inl j))) = Corner.rest I (σ (Fin.castLE hm j)) := by
  let e : Fin a ⊕ Fin m ⊕ Fin m ≃ Fin (n-k) :=
    (Equiv.sumComm (Fin a) (Fin m ⊕ Fin m)).trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin a))).trans
        (finSumFinEquiv.trans (finCongr (by omega))))
  let f : Fin k ⊕ Fin a ⊕ Fin m ⊕ Fin m → Fin n :=
    Sum.elim (Corner.pick I) (fun s => Corner.rest I (σ (e s)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · intro i
      rcases Corner.cover I i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨.inl j, rfl⟩
      · exact ⟨.inr (e.symm (σ.symm j)), by simp [f]⟩
    · simp only [Fintype.card_sum, Fintype.card_fin]
      omega
  refine ⟨(Equiv.ofBijective f hf).symm, fun i => rfl, fun j => ?_⟩
  have hj : e (.inr (.inl j)) = Fin.castLE hm j := by
    apply Fin.ext
    rfl
  exact congrArg (fun i => Corner.rest I (σ i)) hj

end Reduction
