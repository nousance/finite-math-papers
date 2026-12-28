module

public import Review.BinaryProductProof.FrontDefs

@[expose] public section

/-! # Two orders of the pairs of indices

The lexicographic and the colexicographic order of the pairs are given by the sums of integer
weights. For two families of zero-one functions that belong to one zero-one matrix, the graph
of one family for a weight and the graph of the other for the opposite weight have no common
edge. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

/-! ## The weights -/

private theorem pow_sum {i j k l : ℕ} (h : i < j) (h' : k < l)
    (e : (2 : ℤ)^i + 2^j = 2^k + 2^l) : i = k ∧ j = l := by
  have mono : ∀ {a b : ℕ}, a ≤ b → (2 : ℤ)^a ≤ 2^b := fun h => pow_le_pow_right₀ (by norm_num) h
  have pos : ∀ a : ℕ, (0 : ℤ) < 2^a := fun a => by positivity
  have big : ∀ {a b c d : ℕ}, a < b → b < d → (2 : ℤ)^a + 2^b < 2^c + 2^d := by
    intro a b c d hab hbd
    have h1 := mono (Nat.succ_le_of_lt hbd)
    have h2 := mono hab.le
    have h3 := pos c
    have h4 : (2 : ℤ)^a < 2^b := pow_lt_pow_right₀ (by norm_num) hab
    rw [pow_succ] at h1
    linarith
  have jl : j = l := by
    rcases lt_trichotomy j l with g | g | g
    · exact absurd e (big h g).ne
    · exact g
    · exact absurd e (big h' g).ne'
  refine ⟨?_, jl⟩
  subst jl
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast add_right_cancel e)

theorem lex_weight (m : ℕ) : Weight (lex m) where
  mono i j h := by
    have : m-1-j.val < m-1-i.val := by have := j.isLt; have : i.val < j.val := h; omega
    exact neg_lt_neg (pow_lt_pow_right₀ (by norm_num) this)
  sums i j k l h h' e := by
    have hj := j.isLt
    have hl := l.isLt
    have h : i.val < j.val := h
    have h' : k.val < l.val := h'
    have := pow_sum (i := m-1-j.val) (j := m-1-i.val) (k := m-1-l.val) (l := m-1-k.val)
      (by omega) (by omega) (by simp only [lex] at e; linarith)
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem colex_weight (m : ℕ) : Weight (colex m) where
  mono i j h := pow_lt_pow_right₀ (by norm_num) h
  sums i j k l h h' e := by
    have := pow_sum (i := i.val) (j := j.val) (k := k.val) (l := l.val) h h' e
    exact ⟨Fin.ext this.1, Fin.ext this.2⟩

/-! ## The two graphs -/

private theorem form_of {X : Type} {S : Set (X → ℝ)} {f : X → ℝ} (h : f ∉ Submodule.span ℝ S) :
    ∃ F : (X → ℝ) →ₗ[ℝ] ℝ, F f ≠ 0 ∧ ∀ g ∈ S, F g = 0 := by
  obtain ⟨F, hF, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨F, hF, fun g hg => ?_⟩
  have : F g ∈ (Submodule.span ℝ S).map F := ⟨g, Submodule.subset_span hg, rfl⟩
  rwa [hS, Submodule.mem_bot] at this

theorem two_orders {m : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {M : X → Y → ℝ}
    (bin : ∀ x y, M x y * M x y = M x y) {p : Fin m → X → ℝ} {q : Fin m → Y → ℝ}
    (binp : ∀ i, p i * p i = p i) (binq : ∀ i, q i * q i = q i) {C : Fin m → Fin m → ℝ}
    (upper : ∀ k l, l < k → C k l = 0) (diag : ∀ k, C k k = 1)
    (eval : ∀ x y, M x y = ∑ k, ∑ l, C k l * p k x * q l y) {w : Fin m → ℤ} (hw : Weight w)
    (i j : Fin m) : ¬ ((graph w p).Adj i j ∧ (graph (-w) q).Adj i j) := by
  rintro ⟨hp, hq⟩
  wlog lt : i < j generalizing i j
  · exact this j i hp.symm hq.symm (lt_of_le_of_ne (not_lt.1 lt) hp.1.symm)
  obtain ⟨F, Fij, hF⟩ := form_of hp.2
  obtain ⟨G, Gij, hG⟩ := form_of hq.2
  have F1 : ∀ k, F (p k) = 0 := fun k => hF _ (.inl (.inr ⟨k, rfl⟩))
  have G1 : ∀ k, G (q k) = 0 := fun k => hG _ (.inl (.inr ⟨k, rfl⟩))
  have F2 : ∀ k l, F (p k * p l) ≠ 0 → k ≠ l ∧ w i + w j ≤ w k + w l := by
    intro k l h
    have ne : k ≠ l := fun e => h (by rw [e, binp, F1])
    exact ⟨ne, not_lt.1 fun lt => h (hF _ (.inr ⟨k, l, ne, lt, rfl⟩))⟩
  have G2 : ∀ k l, G (q k * q l) ≠ 0 → k ≠ l ∧ w k + w l ≤ w i + w j := by
    intro k l h
    have ne : k ≠ l := fun e => h (by rw [e, binq, G1])
    refine ⟨ne, not_lt.1 fun lt => h (hG _ (.inr ⟨k, l, ne, ?_, rfl⟩))⟩
    simp only [Pi.neg_apply]; linarith
  have C1 : ∀ k l, C k l ≠ 0 → k ≤ l := fun k l h => not_lt.1 fun lt => h (upper k l lt)
  -- the matrix as one sum
  have eval' : ∀ x y, M x y = ∑ s : Fin m × Fin m, C s.1 s.2 * p s.1 x * q s.2 y := by
    intro x y; rw [eval, Fintype.sum_prod_type]
  have first : F (fun x => G fun y => M x y) = 0 := by
    have : (fun x => G fun y => M x y) = 0 := by
      funext x
      have : (fun y => M x y) = ∑ s : Fin m × Fin m, (C s.1 s.2 * p s.1 x) • q s.2 := by
        funext y; simp [eval', Finset.sum_apply]
      rw [this, map_sum]
      exact Finset.sum_eq_zero fun s _ => by rw [map_smul, G1, smul_zero]
    rw [this, map_zero]
  let c : (Fin m × Fin m) × (Fin m × Fin m) → ℝ := fun s =>
    C s.1.1 s.1.2 * C s.2.1 s.2.2 * (F (p s.1.1 * p s.2.1) * G (q s.1.2 * q s.2.2))
  have second : F (fun x => G fun y => M x y) = ∑ s, c s := by
    have in1 : ∀ x, (G fun y => M x y) = ∑ s : (Fin m × Fin m) × (Fin m × Fin m),
        (C s.1.1 s.1.2 * C s.2.1 s.2.2 * G (q s.1.2 * q s.2.2)) * (p s.1.1 * p s.2.1) x := by
      intro x
      have : (fun y => M x y) = ∑ s : (Fin m × Fin m) × (Fin m × Fin m),
          (C s.1.1 s.1.2 * C s.2.1 s.2.2 * (p s.1.1 * p s.2.1) x) • (q s.1.2 * q s.2.2) := by
        funext y
        simp only [Finset.sum_apply]
        rw [Fintype.sum_prod_type, ← bin, eval', Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, smul_eq_mul]; ring
    have : (fun x => G fun y => M x y) = ∑ s : (Fin m × Fin m) × (Fin m × Fin m),
        (C s.1.1 s.1.2 * C s.2.1 s.2.2 * G (q s.1.2 * q s.2.2)) • (p s.1.1 * p s.2.1) := by
      funext x
      simp only [in1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun s _ => rfl
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, smul_eq_mul]; simp only [c]; ring
  -- only two terms are not zero
  have terms : ∀ s, c s ≠ 0 → s = ((i, i), (j, j)) ∨ s = ((j, j), (i, i)) := by
    rintro ⟨⟨k, l⟩, ⟨k', l'⟩⟩ h
    simp only [c, mul_ne_zero_iff] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have a1 := C1 _ _ h1
    have a2 := C1 _ _ h2
    obtain ⟨ne, a3⟩ := F2 _ _ h3
    obtain ⟨-, a4⟩ := G2 _ _ h4
    have b1 := hw.mono.monotone a1
    have b2 := hw.mono.monotone a2
    have e1 : k = l := hw.mono.injective (by linarith)
    have e2 : k' = l' := hw.mono.injective (by linarith)
    subst e1 e2
    rcases lt_or_gt_of_ne ne with g | g
    · obtain ⟨rfl, rfl⟩ := hw.sums _ _ _ _ lt g (by linarith)
      exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := hw.sums _ _ _ _ lt g (by linarith)
      exact .inr rfl
  have sum : ∑ s, c s = c ((i, i), (j, j)) + c ((j, j), (i, i)) := by
    refine Fintype.sum_eq_add _ _ (fun h => lt.ne (congrArg (fun s => s.1.1) h)) fun s hs => ?_
    by_contra h
    exact (terms s h).elim hs.1 hs.2
  rw [second, sum] at first
  simp only [c, diag, mul_comm (p j), mul_comm (q j)] at first
  exact mul_ne_zero Fij Gij (by linarith)

end SignProjection.Front
