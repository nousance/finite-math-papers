module

public import Review.LawEveryProof.Kernel
public import Review.LawEveryProof.Maximal
public import FiniteMath.Corank.Block
public import FiniteMath.Corank.Reduction

@[expose] public section

/-!
# Small coranks: a middle block for every choice of pivots

The first two paragraphs of "Proof of the bound without sparse kernel vectors", with the display (46). Every matrix
of corank at least `k` over `ℚ_q` without sparse kernel vectors modulo `q` has sorted pivots and a parameterization
`V` (Lemma "Lifting the kernel"). For a random ordering of the other positions, with probability at least one half
the first `m` of them, the middle block, meet at least `τ m / 8` nonzero entries of every `V z` with `z ≠ 0` killed
by `q^L` (Lemma "Two estimates for random choices", first part). Then the product of the character sums over the
middle block is at most `q^(-A k)`. Averaging with the weights of the matrix law fixes one ordering at the cost of a
factor two, and the union over the sorted pivot sets costs at most `n^k`.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset Matrix Equiv
open scoped Classical

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ} {p η δ τ : ℝ} {n k : ℕ}

/-- The rank over `ℚ_q` is at most `n - k`. -/
def LowRank (x : ι → ℤ_[q]) (k : ℕ) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  (X.map fun s => (x s : ℚ_[q])).rank + k ≤ n

/-- No nonzero vector over `F_q` of weight at most `τ n` lies in the kernel modulo `q`. -/
def NoSparse (x : ι → ℤ_[q]) (τ : ℝ) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  ∀ u : Fin n → ZMod q, u ≠ 0 → (X.map fun s => PadicInt.toZMod (x s)) *ᵥ u = 0 →
    τ * n < (#{j | u j ≠ 0} : ℝ)

/-- The event for one layout: the matrix kills a parameterization with the pivots of the layout, and every nonzero
parameter killed by `q^L` has a small product of character sums over the middle block. -/
def Eligible (w : ι → ℝ) (x : ι → ℤ_[q]) (S : Scale q p η δ τ n k) (E : Layout S)
    (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  ∃ V : Host (q ^ S.J) k →+ (Fin n → ZMod (q ^ S.J)), (∀ z i, V z (E.symm (.inl i)) = z i) ∧ Kills S.J x X V ∧
    ∀ z : Host (q ^ S.J) k, z ≠ 0 → (q ^ S.L : ℕ) • z = 0 →
      ∏ i, phase w (coeff S.J x) (V z (E.symm (.inr (.inr (.inl i))))) ≤ 1 / (q : ℝ) ^ (S.A * k)

omit [Fact q.Prime] in
theorem Scale.middle_le (S : Scale q p η δ τ n k) : S.m ≤ n - k := by
  have := S.hsize
  omega

/-- Double counting with the weights of the matrix law: if every matrix of `Q` lies in at least half of the
events, then one event has at least half the mass of `Q`. -/
lemma mass_average (hw : ∀ s, 0 < w s) {Y : Type*} [Fintype Y] [Nonempty Y]
    (Q : Matrix (Fin n) (Fin n) ι → Prop) (ev : Y → Matrix (Fin n) (Fin n) ι → Prop)
    (h : ∀ X, Q X → (Fintype.card Y : ℝ) ≤ 2 * #{y | ev y X}) :
    ∃ y, JSS.Sparse.mass w Q ≤ 2 * JSS.Sparse.mass w (ev y) := by
  have hsum : ∑ _y : Y, JSS.Sparse.mass w Q ≤ ∑ y : Y, 2 * JSS.Sparse.mass w (ev y) := by
    calc
      _ = ∑ X : Matrix (Fin n) (Fin n) ι, (Fintype.card Y : ℝ) * (if Q X then JSS.Sparse.weight w X else 0) := by
        rw [sum_const, card_univ, nsmul_eq_mul, JSS.Sparse.mass, mul_sum]
      _ ≤ ∑ X : Matrix (Fin n) (Fin n) ι, 2 * ∑ y : Y, (if ev y X then JSS.Sparse.weight w X else 0) := by
        refine sum_le_sum fun X _ => ?_
        have hX := (JSS.Sparse.weight_pos hw X).le
        by_cases hQ : Q X
        · rw [ite_eq_left hQ, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h X hQ) hX
        · rw [ite_eq_right hQ, mul_zero]
          exact mul_nonneg zero_le_two (sum_nonneg fun y _ => by split <;> simp [hX])
      _ = _ := by
        rw [← mul_sum, sum_comm, mul_sum]
        rfl
  obtain ⟨y, _, hy⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨y, hy⟩

/-- The nonzero parameters killed by `q^L`. -/
def lowParams (q J L k : ℕ) [NeZero q] : Finset (Host (q ^ J) k) :=
  univ.filter fun z => z ≠ 0 ∧ (q ^ L : ℕ) • z = 0

lemma mem_lowParams {J L : ℕ} {z : Host (q ^ J) k} : z ∈ lowParams q J L k ↔ z ≠ 0 ∧ (q ^ L : ℕ) • z = 0 := by
  simp [lowParams]

lemma card_lowParams {J L : ℕ} (h : L ≤ J) : #(lowParams q J L k) ≤ q ^ (L * k) := by
  have hc := card_low (q := q) (L := L) (G := Host (q ^ J) k) (fun _ : Fin k => J) (AddEquiv.refl _)
    (fun _ => h)
  rw [Fintype.card_fin, ← pow_mul] at hc
  rw [← hc, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, mem_low.mpr (mem_lowParams.mp hz).2⟩

/-- Every nonzero entry killed by `q^L` contributes a factor `dip`; by (7) enough of them give `q^(-A k)`. -/
lemma low_product (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) {x₁ x₂ : ι} {c : ι → ℕ}
    (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) (S : Scale q p (gap w x₁ x₂) δ τ n k)
    (v : Fin S.m → ZMod (q ^ S.J)) (hlow : ∀ i, (q ^ S.L : ℕ) • v i = 0)
    (hmany : τ / 8 * S.m ≤ (#{i | v i ≠ 0} : ℝ)) :
    ∏ i, phase w c (v i) ≤ 1 / (q : ℝ) ^ (S.A * k) := by
  calc
    ∏ i, phase w c (v i) ≤ ∏ i, if v i ≠ 0 then dip (gap w x₁ x₂) q S.L else 1 := by
      apply prod_le_prod₀ (fun _ _ => phase_nonneg _)
      intro i _
      by_cases hi : v i ≠ 0
      · rw [ite_eq_left hi]
        exact phase_le_dip hw hs hx hi (hlow i)
      · rw [ite_eq_right hi]
        exact phase_le_one hw hs _
    _ = dip (gap w x₁ x₂) q S.L ^ #{i | v i ≠ 0} := by rw [← prod_filter, prod_const]
    _ ≤ _ := S.low _ hmany

/-- For one matrix, at least half of the orderings of the nonpivot positions give an eligible layout. -/
theorem eligible_half (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (x : ι → ℤ_[q])
    (hx : Function.Injective fun s => PadicInt.toZMod (x s)) {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) (hτ : 0 < τ)
    (hτ2 : τ ≤ 2) (S : Scale q p (gap w x₁ x₂) δ τ n k)
    (E : Corner.Positions n k → Perm (Fin (n - k)) → Layout S)
    (hp : ∀ I σ i, (E I σ).symm (.inl i) = Corner.pick I i)
    (hm : ∀ I σ j, (E I σ).symm (.inr (.inr (.inl j))) = Corner.rest I (σ (Fin.castLE S.middle_le j)))
    (X : Matrix (Fin n) (Fin n) ι) (hX : LowRank x k X ∧ NoSparse x τ X) :
    (Fintype.card (Perm (Fin (n - k))) : ℝ) ≤ 2 * #{σ | ∃ I, Eligible w x S (E I σ) X} := by
  have hJ : 0 < S.J := S.hL.trans S.hLJ
  have hc : ((coeff S.J x x₁ : ℕ) : ZMod q) ≠ coeff S.J x x₂ := (coeff_injective hJ hx).ne h12
  obtain ⟨I, V, hI, hV⟩ := lift_kernel x X hX.1 S.J
  have hinj : Function.Injective (Corner.rest I) := by
    unfold Corner.rest
    exact RelEmbedding.injective _
  let Sz (z : Host (q ^ S.J) k) : Finset (Fin (n - k)) := univ.filter fun i => V z (Corner.rest I i) ≠ 0
  have hd : ∀ z ∈ lowParams q S.J S.L k, τ / 2 * Fintype.card (Fin (n - k)) ≤ (#(Sz z) : ℝ) := by
    intro z hz
    have h1 := dense_of_kills hJ x X hX.2 hI hV (mem_lowParams.mp hz).1
    have h2 := Reduction.omitted (k := k) (V z) (Corner.rest I) hinj
    have h3 : (#{i | V z i ≠ 0} : ℝ) ≤ #(Sz z) + k := by exact_mod_cast h2
    have h4 : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ τ / 2)
    have hpiv := S.pivots
    rw [Fintype.card_fin]
    linarith
  have hhalf := Block.half_indexed (Block.first S.middle_le) (lowParams q S.J S.L k) Sz hτ2
    ((card_lowParams S.hLJ).trans S.many') hd (by rw [Block.card_first]; exact S.many)
  have hsub : #{σ : Perm (Fin (n - k)) | ∀ z ∈ lowParams q S.J S.L k,
      τ / 8 * #(Block.first S.middle_le) ≤ (Block.hits (Block.first S.middle_le) (Sz z) σ : ℝ)} ≤
      #{σ | ∃ I, Eligible w x S (E I σ) X} := by
    apply card_le_card
    intro σ hσ
    refine mem_filter.mpr ⟨mem_univ _, I, V, fun z i => by rw [hp, hI], hV, ?_⟩
    intro z hz hl
    apply low_product hw hs hc S
    · intro i
      have h : (q ^ S.L : ℕ) • V z = 0 := by rw [← map_nsmul, hl, map_zero]
      exact congrFun h _
    · have hh := (mem_filter.mp hσ).2 z (mem_lowParams.mpr ⟨hz, hl⟩)
      rw [Block.hits_first, Block.card_first] at hh
      simpa only [hm, Sz, mem_filter, mem_univ, true_and] using hh
  calc
    _ ≤ ((2 * #{σ : Perm (Fin (n - k)) | ∀ z ∈ lowParams q S.J S.L k,
        τ / 8 * #(Block.first S.middle_le) ≤ (Block.hits (Block.first S.middle_le) (Sz z) σ : ℝ)} : ℕ) : ℝ) := by
      exact_mod_cast hhalf
    _ ≤ _ := by
      push_cast
      gcongr

/-- The display (46): the event of the proposition costs at most `2 n^k` times the largest mass of the eligible
event of a layout. -/
theorem choice (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (x : ι → ℤ_[q])
    (hx : Function.Injective fun s => PadicInt.toZMod (x s)) {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) (hτ : 0 < τ)
    (hτ2 : τ ≤ 2) (S : Scale q p (gap w x₁ x₂) δ τ n k) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ E : Layout S, JSS.Sparse.mass w (Eligible w x S E) ≤ B) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => LowRank x k X ∧ NoSparse x τ X) ≤
      2 * (n : ℝ) ^ k * B := by
  have he : n - k = (n - k - 2 * S.m) + S.m + S.m := by
    have := S.hsize
    omega
  have hkn : k ≤ n := by
    have := S.hsize
    omega
  choose E hp hm using fun (I : Corner.Positions n k) (σ : Perm (Fin (n - k))) =>
    Reduction.ordering I σ S.middle_le he hkn
  obtain ⟨σ, hσ⟩ := mass_average hw (fun X => LowRank x k X ∧ NoSparse x τ X)
    (fun σ X => ∃ I, Eligible w x S (E I σ) X)
    (fun X hX => by convert eligible_half hw hs x hx h12 hτ hτ2 S E hp hm X hX)
  have hu := mass_exists_le hw (fun I X => Eligible w x S (E I σ) X)
  have hc : (Fintype.card (Corner.Positions n k) : ℝ) ≤ (n : ℝ) ^ k := by
    rw [Corner.card_positions]
    exact_mod_cast Nat.choose_le_pow n k
  calc
    _ ≤ 2 * ∑ I : Corner.Positions n k, JSS.Sparse.mass w (Eligible w x S (E I σ)) := by
      refine hσ.trans ?_
      gcongr
    _ ≤ 2 * ∑ _I : Corner.Positions n k, B := by
      gcongr with I
      exact hB _
    _ = 2 * (Fintype.card (Corner.Positions n k) * B) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ 2 * ((n : ℝ) ^ k * B) := by gcongr
    _ = _ := by ring

end FiniteMath.LawEvery.Small
