module

public import Review.SymmTextAttainProof.Nonsing

@[expose] public section

/-! # Hubs with free incident entries -/

noncomputable section
namespace FiniteMath.SymmText
open Finset Matrix Module
open scoped Classical

variable {K : Type} [Field K]

theorem fam_card {ε : K} (hε : ε*ε = 1) {a : ℕ} : ∀ (h : ℕ) (A : Fin h → Fin h → Finset K), Fair ε a A →
    a^(h.choose 2) ≤ (fam ε A).card := by
  intro h
  induction h with
  | zero =>
    intro A _
    simp only [Nat.choose_zero_succ, pow_zero]
    exact card_pos.2 ⟨fun i => i.elim0, mem_fam.2 ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ h ih =>
    intro A hA
    set e : Fin h ⊕ Fin 1 ≃ Fin (h+1) := finSumFinEquiv with he
    have ne : ∀ i k, e (.inl i) ≠ e (.inr k) := fun i k h => by simpa using e.injective h
    have h1 := ih _ (hA.pull (Fin.castAdd 1) (Fin.castAdd_injective h 1))
    have h2 := fib (fam ε fun i j => A (Fin.castAdd 1 i) (Fin.castAdd 1 j))
      (fun _ => grid fun i k => A (e (.inl i)) (e (.inr k))) (fam ε A)
      (fun P Q => glue e ε P Q fun _ _ => 0) (a^h) 1
      (fun _ _ => by rw [grid_card fun i k => hA.card _ _ (ne i k)]; simp)
      (fun P hP Q hQ => glue_mem e hε hA hP hQ (mem_fam.2 ⟨fun _ _ => hA.zero _ _, fun _ _ => by simp⟩))
      (fun P Q P' Q' h => ⟨(glue_inj e h).1, (glue_inj e h).2.1⟩)
    have : (h+1).choose 2 = h.choose 2 + h := by
      rw [Nat.choose_succ_succ' h 1, Nat.choose_one_right, add_comm]
    rw [this, pow_add]
    calc _ ≤ _ := Nat.mul_le_mul_right _ h1
      _ ≤ _ := h2
      _ = _ := one_mul _

/-- Most rectangles have independent rows. -/
theorem many_rows {a r : ℕ} (ha : 2 ≤ a) : ∀ h : ℕ, h ≤ r → ∀ A : Fin h → Fin r → Finset K,
    (∀ i j, (A i j).card = a ∧ 0 ∈ A i j) →
    a^(h*r) ≤ 2^h * ((grid A).filter fun Q => LinearIndependent K Q).card := by
  intro h
  induction h with
  | zero =>
    intro _ A _
    simp only [zero_mul, pow_zero, one_mul]
    exact card_pos.2 ⟨fun i => i.elim0, mem_filter.2 ⟨mem_grid.2 fun i => i.elim0, linearIndependent_empty_type⟩⟩
  | succ h ih =>
    intro hr A hA
    have h1 := ih (by omega) (fun i j => A i.succ j) fun i j => hA _ _
    have h2 := fib ((grid fun i j => A (Fin.succ i) j).filter fun Q => LinearIndependent K Q)
      (fun Q => (Fintype.piFinset (A 0)).filter fun y => y ∉ Submodule.span K (Set.range Q))
      ((grid A).filter fun Q => LinearIndependent K Q)
      (fun Q y => (Fin.cons y Q : Fin (h+1) → Fin r → K)) (a^r) 2 ?_ ?_ ?_
    · calc a^((h+1)*r) = a^(h*r) * a^r := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h1
        _ = 2^h * (_ * a^r) := by ring
        _ ≤ 2^h * _ := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
    · intro Q hQ
      obtain ⟨w, w0, hw⟩ : ∃ w : Fin r → K, w ≠ 0 ∧ ∀ i, w ⬝ᵥ Q i = 0 := by
        have : LinearMap.ker (Matrix.of Q).mulVecLin ≠ ⊥ :=
          LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
        obtain ⟨w, hw, w0⟩ := (Submodule.ne_bot_iff _).1 this
        refine ⟨w, w0, fun i => ?_⟩
        rw [dotProduct_comm]
        exact congrFun (LinearMap.mem_ker.1 hw) i
      have h3 := hyper (A 0) (fun j => ⟨(hA 0 j).2, exists_mem_ne (by rw [(hA 0 j).1]; omega) 0⟩) w w0 0
      have h4 : (Fintype.piFinset (A 0)).card = a^r := by simp [Fintype.card_piFinset, hA]
      rw [h4] at h3
      refine h3.trans (Nat.mul_le_mul_left _ (card_le_card fun y hy => ?_))
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨y1, fun hs => y2 ?_⟩
      have le : Submodule.span K (Set.range Q) ≤ LinearMap.ker (dotProductBilin K K w) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hw i
      exact le hs
    · intro Q hQ y hy
      obtain ⟨q1, q2⟩ := mem_filter.1 hQ
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨mem_grid.2 fun i j => ?_, linearIndependent_finCons.2 ⟨q2, y2⟩⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Fintype.mem_piFinset.1 y1 j
      · exact mem_grid.1 q1 i j
    · intro Q y Q' y' e
      obtain ⟨e1, e2⟩ := Fin.cons_injective2 e
      exact ⟨e2, e1⟩

/-- `h` free hubs against an empty graph have rank `2h`. -/
theorem hub_rank {h r : ℕ} {ε : K} (hε : ε*ε = 1) (P : Matrix (Fin h) (Fin h) K) (Q : Matrix (Fin h) (Fin r) K)
    (hQ : LinearIndependent K fun i => Q i) : (fromBlocks P Q (ε • Qᵀ) 0).rank = 2*h := by
  have rQ : Q.rank = h := by
    have := Matrix.rank_eq_finrank_span_row Q
    rw [this]; exact (finrank_span_eq_card hQ).trans (Fintype.card_fin h)
  refine le_antisymm ?_ ?_
  · have e : fromBlocks P Q (ε • Qᵀ) 0 = fromBlocks (1 : Matrix (Fin h) (Fin h) K) 0 0 (ε • Qᵀ) *
        fromBlocks P Q 1 0 := by
      rw [fromBlocks_multiply]; simp
    rw [e]
    refine (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans ?_)
    simp; omega
  · obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin r) (Fin h) K, Q * G = 1 := by
      have : Function.Surjective Q.mulVec := mulVec_surjective_iff_rank_eq_card.2 (by simpa using rQ)
      choose g hg using fun k : Fin h => this (Pi.single k 1)
      refine ⟨Matrix.of fun i k => g k i, ?_⟩
      ext i k
      have := congrFun (hg k) i
      rw [Matrix.one_apply, ← Pi.single_apply, ← this]; rfl
    have hG' : Gᵀ * Qᵀ = 1 := by rw [← transpose_mul, hG, transpose_one]
    have e : fromBlocks (1 : Matrix (Fin h) (Fin h) K) 0 0 Gᵀ * fromBlocks P Q (ε • Qᵀ) 0 * fromBlocks 1 0 0 G =
        fromBlocks P 1 (ε • 1) 0 := by
      rw [fromBlocks_multiply, fromBlocks_multiply]; simp [hG, hG']
    have u : IsUnit (fromBlocks P 1 (ε • 1) 0 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) := by
      refine IsUnit.of_mul_eq_one (fromBlocks 0 (ε • 1) 1 (-(ε • P))) ?_
      rw [fromBlocks_multiply, ← fromBlocks_one]
      simp [smul_smul, hε]
    have h1 := rank_of_isUnit _ u
    rw [← e] at h1
    calc 2*h = Fintype.card (Fin h ⊕ Fin h) := by simp; omega
      _ = _ := h1.symm
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

def ranked {m : ℕ} (ε : K) (A : Fin m → Fin m → Finset K) (s : ℕ) : Finset (Fin m → Fin m → K) :=
  (fam ε A).filter fun M => (Matrix.of M).rank = s

theorem hubs {h r : ℕ} (hr : h ≤ r) {ε : K} (hε : ε*ε = 1) {a : ℕ} (ha : 2 ≤ a)
    {A : Fin (h+r) → Fin (h+r) → Finset K} (hA : Fair ε a A) :
    a^(h.choose 2) * a^(h*r) ≤ 2^h * (ranked ε A (2*h)).card := by
  set e : Fin h ⊕ Fin r ≃ Fin (h+r) := finSumFinEquiv with he
  have ne : ∀ i k, e (.inl i) ≠ e (.inr k) := fun i k h => by simpa using e.injective h
  have h1 := fam_card hε h _ (hA.pull (Fin.castAdd r) (Fin.castAdd_injective h r))
  refine (Nat.mul_le_mul_right _ h1).trans (fib _
    (fun _ => (grid fun i k => A (e (.inl i)) (e (.inr k))).filter fun Q => LinearIndependent K Q) _
    (fun P Q => glue e ε P Q fun _ _ => 0) _ _ ?_ ?_ ?_)
  · intro _ _
    exact many_rows ha h hr _ fun i k => ⟨hA.card _ _ (ne i k), hA.zero _ _⟩
  · intro P hP Q hQ
    obtain ⟨q1, q2⟩ := mem_filter.1 hQ
    refine mem_filter.2 ⟨glue_mem e hε hA hP q1 (mem_fam.2 ⟨fun _ _ => hA.zero _ _, fun _ _ => by simp⟩), ?_⟩
    rw [glue_rank]
    exact hub_rank hε _ (Matrix.of Q) q2
  · exact fun P Q P' Q' h => ⟨(glue_inj e h).1, (glue_inj e h).2.1⟩

/-- Adding a fixed diagonal block. -/
theorem add_block {k r s ρ : ℕ} {ε : K} (hε : ε*ε = 1) {a : ℕ}
    {A : Fin (k+r) → Fin (k+r) → Finset K} (hA : Fair ε a A) (R : Fin r → Fin r → K)
    (hR : R ∈ ranked ε (fun i j => A (Fin.natAdd k i) (Fin.natAdd k j)) ρ) :
    (ranked ε (fun i j => A (Fin.castAdd r i) (Fin.castAdd r j)) s).card ≤ (ranked ε A (s+ρ)).card := by
  set e : Fin k ⊕ Fin r ≃ Fin (k+r) := finSumFinEquiv with he
  obtain ⟨r1, r2⟩ := mem_filter.1 hR
  refine card_le_card_of_injOn (fun P => glue e ε P (fun _ _ => 0) R) (fun P hP => ?_)
    fun P _ P' _ h => (glue_inj e h).1
  obtain ⟨p1, p2⟩ := mem_filter.1 (mem_coe.1 hP)
  refine mem_coe.2 (mem_filter.2 ⟨glue_mem e hε hA p1 (mem_grid.2 fun _ _ => hA.zero _ _) r1, ?_⟩)
  rw [glue_rank]
  have z : (Matrix.of fun (_ : Fin k) (_ : Fin r) => (0:K)) = 0 := rfl
  rw [z, transpose_zero, smul_zero, SymmBias.rank_diagonal_blocks, p2, r2]

theorem high_nat [CharZero K] {n t : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) {ε : K} (hε : ε*ε = 1) (hp : ε = 1 ∨ Even t)
    {a : ℕ} (ha : 2 ≤ a) {A : Fin n → Fin n → Finset K} (hA : Fair ε a A) :
    a^(t.choose 2) ≤ (2*a)^t * (ranked ε A t).card := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le htn
  refine (many_units hε ha t ht hp _ (hA.pull (Fin.castAdd r) (Fin.castAdd_injective t r))).trans
    (Nat.mul_le_mul_left _ ?_)
  refine le_trans (card_le_card fun M hM => ?_) (add_block (s := t) (ρ := 0) hε hA (fun _ _ => 0) ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hM
    exact mem_filter.2 ⟨h1, (rank_of_isUnit _ h2).trans (Fintype.card_fin t)⟩
  · refine mem_filter.2 ⟨mem_fam.2 ⟨fun _ _ => hA.zero _ _, fun _ _ => by simp⟩, ?_⟩
    have z : (Matrix.of fun (_ : Fin r) (_ : Fin r) => (0:K)) = 0 := rfl
    rw [z, rank_zero]

theorem low_even {n h : ℕ} (hn : 2*h ≤ n) {ε : K} (hε : ε*ε = 1) {a : ℕ} (ha : 2 ≤ a)
    {A : Fin n → Fin n → Finset K} (hA : Fair ε a A) :
    a^(h.choose 2) * a^(h*(n-h)) ≤ 2^h * (ranked ε A (2*h)).card := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show h ≤ n by omega)
  rw [Nat.add_sub_cancel_left]
  exact hubs (by omega) hε ha hA

theorem low_odd [CharZero K] {n h : ℕ} (hn : 2*h+3 ≤ n) {a : ℕ} (ha : 2 ≤ a)
    {A : Fin n → Fin n → Finset K} (hA : Fair 1 a A) :
    a^(h.choose 2) * a^(h*(n-3-h)) ≤ 2^h * (ranked 1 A (2*h+3)).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n-3, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨R, r1, r2⟩ := three ha (hA.pull (Fin.natAdd m) (Fin.natAdd_injective 3 m))
  refine (low_even (by omega) (mul_one 1) ha (hA.pull (Fin.castAdd 3) (Fin.castAdd_injective m 3))).trans
    (Nat.mul_le_mul_left _ (add_block (mul_one 1) hA R (mem_filter.2 ⟨r1, ?_⟩)))
  exact (rank_of_isUnit _ r2).trans (Fintype.card_fin 3)

end FiniteMath.SymmText
