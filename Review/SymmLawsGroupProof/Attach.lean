module

public import Review.SymmLawsGroupProof.Group
public import Review.SymmLawsCompletionProof.Main

@[expose] public section

/-! # Hubs over an arbitrary hollow symmetric background -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {κ : Type} [Fintype κ]

theorem rank_sub {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] (A : Matrix I J ℂ) (f : I' → I) (g : J' → J) :
    (A.submatrix f g).rank ≤ A.rank := by
  have e : A.submatrix f g = (Matrix.of fun k i => if f k = i then (1:ℂ) else 0) * A *
      (Matrix.of fun i k => if g k = i then (1:ℂ) else 0) := by
    ext k l; simp [Matrix.mul_apply]
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem col_step {I J J' : Type} [Fintype I] [Fintype J] [Fintype J'] (A : Matrix I J ℂ) (A' : Matrix I J' ℂ) (f : J → J')
    (hf : ∀ i j, A' i (f j) = A i j) (j₀ : J') (h : ∀ v : J → ℂ, A.mulVec v ≠ fun i => A' i j₀) : A.rank + 1 ≤ A'.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun j' => ∑ j, if f j = j' then v j else 0, ?_⟩
    funext i
    simp only [mulVecLin_apply, mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    simp [hf]
  · intro he
    have : (fun i => A' i j₀) ∈ LinearMap.range A'.mulVecLin := ⟨Pi.single j₀ 1, by funext i; simp⟩
    rw [← he] at this
    obtain ⟨v, hv⟩ := this
    exact h v hv

theorem exists_outside {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ) (hr : K.rank < N) (val : κ → ℂ) (c d : κ) (hcd : val d ≠ val c) :
    ∃ y : Fin N → κ, ∀ v, K.mulVec v ≠ fun i => val (y i) := by
  by_contra h
  push Not at h
  have e : ∀ j, (Pi.single j 1 : Fin N → ℂ) ∈ LinearMap.range K.mulVecLin := by
    intro j
    obtain ⟨v, hv⟩ := h (fun _ => c)
    obtain ⟨w, hw⟩ := h (fun i => if i = j then d else c)
    refine ⟨(val d - val c)⁻¹ • (w - v), ?_⟩
    rw [map_smul, map_sub, mulVecLin_apply, mulVecLin_apply, hv, hw]
    funext i
    have : val d - val c ≠ 0 := sub_ne_zero.2 hcd
    by_cases hi : i = j
    · subst hi; simp [this]
    · simp [hi]
  have top : LinearMap.range K.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : x = ∑ j, x j • (Pi.single j 1 : Fin N → ℂ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (e j)
  have := finrank_range_mulVecLin K
  rw [top, finrank_top] at this
  simp at this
  omega

/-- One new vertex in front. -/
def front {N : ℕ} (c : κ) (y : Fin N → κ) (ω : Fin N × Fin N → κ) : Fin (N+1) × Fin (N+1) → κ := fun e =>
  Fin.cases (motive := fun _ => κ) (Fin.cases (motive := fun _ => κ) c y e.2)
    (fun i => Fin.cases (motive := fun _ => κ) c (fun j => ω (i, j)) e.2) e.1

theorem matrixOf_succ (val : κ → ℂ) {N : ℕ} (ω : Fin (N+1) × Fin (N+1) → κ) :
    (matrixOf val .hollow ω).submatrix Fin.succ Fin.succ = matrixOf val .hollow fun e : Fin N × Fin N => ω (e.1.succ, e.2.succ) := by
  ext i j; simp [matrixOf, Fin.succ_lt_succ_iff]

theorem hollow_symm (val : κ → ℂ) {N : ℕ} (ω : Fin N × Fin N → κ) (i j : Fin N) :
    matrixOf val .hollow ω j i = matrixOf val .hollow ω i j := by
  rcases lt_trichotomy i j with h | h | h
  · rw [matrixOf_lower val _ _ h]; simp [Kind.sign]
  · rw [h]
  · rw [matrixOf_lower val _ _ h]; simp [Kind.sign]

theorem front_lower (val : κ → ℂ) {N : ℕ} (c : κ) (y : Fin N → κ) (ω : Fin N × Fin N → κ)
    (hy : ∀ v, (matrixOf val .hollow ω).mulVec v ≠ fun i => val (y i)) :
    (matrixOf val .hollow ω).rank + 2 ≤ (matrixOf val .hollow (front c y ω)).rank := by
  set M := matrixOf val .hollow (front c y ω) with hM
  set B := M.submatrix Fin.succ id with hB
  have hK : ∀ i j, M (Fin.succ i) (Fin.succ j) = matrixOf val .hollow ω i j := by
    intro i j
    exact congrFun (congrFun (matrixOf_succ val (front c y ω)) i) j
  have h0 : ∀ j, M 0 (Fin.succ j) = val (y j) := by
    intro j
    rw [hM, matrixOf_upper val _ _ (Fin.succ_pos j)]; rfl
  have s1 := col_step (matrixOf val .hollow ω) B Fin.succ hK 0 (fun v hv => hy v (by
    rw [hv]; funext i
    change M (Fin.succ i) 0 = _
    rw [hM, hollow_symm, ← hM, h0]))
  have s2 := col_step Bᵀ Mᵀ Fin.succ (fun i j => rfl) 0 (fun v hv => hy v (by
    funext i
    have := congrFun hv (Fin.succ i)
    change ∑ j, M (Fin.succ j) (Fin.succ i) * v j = M 0 (Fin.succ i) at this
    rw [h0] at this
    rw [← this]
    change ∑ j, matrixOf val .hollow ω i j * v j = _
    exact sum_congr rfl fun j _ => by rw [hK, hollow_symm]))
  rw [rank_transpose, rank_transpose] at s2
  omega

theorem drop_two {N : ℕ} (M : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) : M.rank ≤ (M.submatrix Fin.succ Fin.succ).rank + 2 := by
  have e : M = (Matrix.of fun (i : Fin (N+1)) (k : Fin N) => if k.succ = i then (1:ℂ) else 0) * M.submatrix Fin.succ Fin.succ *
      (Matrix.of fun (k : Fin N) (i : Fin (N+1)) => if k.succ = i then (1:ℂ) else 0) +
      vecMulVec (fun i => if i = 0 then 1 else 0) (M 0) +
      vecMulVec (fun i => if i = 0 then 0 else M i 0) (fun i => if i = 0 then 1 else 0) := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.mul_apply, vecMulVec_apply, Fin.succ_ne_zero]
  conv_lhs => rw [e]
  refine (rank_add _ _).trans ?_
  have a1 := rank_vecMulVec_le (fun i : Fin (N+1) => if i = 0 then (1:ℂ) else 0) (M 0)
  have a2 := rank_vecMulVec_le (fun i : Fin (N+1) => if i = 0 then 0 else M i 0) (fun i : Fin (N+1) => if i = 0 then (1:ℂ) else 0)
  have a3 := rank_add ((Matrix.of fun (i : Fin (N+1)) (k : Fin N) => if k.succ = i then (1:ℂ) else 0) * M.submatrix Fin.succ Fin.succ *
      (Matrix.of fun (k : Fin N) (i : Fin (N+1)) => if k.succ = i then (1:ℂ) else 0)) (vecMulVec (fun i => if i = 0 then 1 else 0) (M 0))
  have a4 := (rank_mul_le_left ((Matrix.of fun (i : Fin (N+1)) (k : Fin N) => if k.succ = i then (1:ℂ) else 0) * M.submatrix Fin.succ Fin.succ)
      (Matrix.of fun (k : Fin N) (i : Fin (N+1)) => if k.succ = i then (1:ℂ) else 0)).trans (rank_mul_le_right _ _)
  omega

theorem hubs_upper (val : κ → ℂ) {m : ℕ} (β : Fin m × Fin m → κ) : ∀ (a n : ℕ) (hn : n = a + m) (ω : Fin n × Fin n → κ),
    (∀ i j : Fin m, i < j → ω (⟨a + i.1, by omega⟩, ⟨a + j.1, by omega⟩) = β (i, j)) →
    (matrixOf val .hollow ω).rank ≤ 2*a + (matrixOf val .hollow β).rank := by
  intro a
  induction a with
  | zero =>
    intro n hn ω h
    obtain rfl : n = m := by omega
    have : matrixOf val .hollow ω = matrixOf val .hollow β := by
      ext i j
      rcases lt_trichotomy i j with h' | h' | h'
      · rw [matrixOf_upper val _ _ h', matrixOf_upper val _ _ h', ← h i j h']; simp
      · subst h'; simp [matrixOf]
      · rw [matrixOf_lower val _ _ h', matrixOf_lower val _ _ h', matrixOf_upper val _ _ h', matrixOf_upper val _ _ h', ← h j i h']; simp
    rw [this]; omega
  | succ a ih =>
    intro n hn ω h
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨a + m, by omega⟩
    have := drop_two (matrixOf val .hollow ω)
    rw [matrixOf_succ] at this
    have h2 := ih n (by omega) (fun e => ω (e.1.succ, e.2.succ)) (fun i j hij => by
      rw [← h i j hij]; congr 2 <;> · apply Fin.ext; simp; omega)
    omega

theorem hubs_exist (val : κ → ℂ) (c d : κ) (hcd : val d ≠ val c) {m : ℕ} (β : Fin m × Fin m → κ) :
    ∀ (a : ℕ), (matrixOf val .hollow β).rank + a ≤ m → ∀ (n : ℕ) (hn : n = a + m), ∃ ω : Fin n × Fin n → κ,
    (∀ i j : Fin m, ω (⟨a + i.1, by omega⟩, ⟨a + j.1, by omega⟩) = β (i, j)) ∧
    2*a + (matrixOf val .hollow β).rank ≤ (matrixOf val .hollow ω).rank := by
  intro a
  induction a with
  | zero =>
    intro _ n hn
    obtain rfl : n = m := by omega
    exact ⟨β, fun i j => by congr 2 <;> · apply Fin.ext; simp, by omega⟩
  | succ a ih =>
    intro hr n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨a + m, by omega⟩
    obtain ⟨ω, h1, h2⟩ := ih (by omega) n (by omega)
    have h3 := hubs_upper val β a n (by omega) ω fun i j _ => h1 i j
    obtain ⟨y, hy⟩ := exists_outside (matrixOf val .hollow ω) (by omega) val c d hcd
    refine ⟨front c y ω, fun i j => ?_, ?_⟩
    · have e1 : (⟨a + 1 + i.1, by omega⟩ : Fin (n+1)) = Fin.succ ⟨a + i.1, by omega⟩ := by apply Fin.ext; simp; omega
      have e2 : (⟨a + 1 + j.1, by omega⟩ : Fin (n+1)) = Fin.succ ⟨a + j.1, by omega⟩ := by apply Fin.ext; simp; omega
      rw [e1, e2, ← h1 i j]; rfl
    · have := front_lower val c y ω hy
      omega

/-- Second branch over any background: `a` hubs raise the rank `r` of the background to `2a + r`. -/
theorem hub_branch' {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) {a m r D : ℕ} (c d : κ) (hcd : val d ≠ val c) (β : Fin m × Fin m → κ)
    (hr : (matrixOf val .hollow β).rank = r) (hm : r + a ≤ m)
    (hD : (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).card ≤ D) :
    0 < (pr p fun ω : Fin (a+m) × Fin (a+m) → κ => (matrixOf val .hollow ω).rank = 2*a+r) ∧
    -lg (pr p fun ω : Fin (a+m) × Fin (a+m) → κ => (matrixOf val .hollow ω).rank = 2*a+r) ≤
      (((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2).card : ℝ) -
        ((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2 ∧ e.1.1 < a).card : ℕ)) * lg (1/p c) +
        (D + (a+m : ℕ) + (2*a+r : ℕ)) * lg (1/δ) := by
  obtain ⟨ω₀, w1, w2⟩ := hubs_exist val c d hcd β a (by omega) (a+m) rfl
  set Q : Finset (Fin (a+m) × Fin (a+m)) := univ.filter fun e => e.2 < e.1 ∨ e.1.1 < a with hQ
  have up : ∀ ω : Fin (a+m) × Fin (a+m) → κ, (∀ e ∉ Q, ω e = ω₀ e) → (matrixOf val .hollow ω).rank ≤ 2*a+r := by
    intro ω hω
    rw [← hr]
    refine hubs_upper val β a _ rfl ω fun i j hij => ?_
    have hij' : i.1 < j.1 := hij
    rw [hω _ (fun hh => by
      have := (mem_filter.1 hh).2
      simp only [Fin.lt_def] at this; omega), w1]
  refine from_witness_bits δ0 hδ δ1 h1 val .hollow (n := a+m) (t := 2*a+r) (D := D) c Q ω₀
    (fun e he => by simp [hQ, he]) ?_ ?_ up (le_antisymm (up _ fun _ _ => rfl) (by omega))
  · congr 1; ext e
    simp only [hQ, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h2, h1⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2.not_gt
      · exact ⟨h2, h1⟩
  · refine le_trans ?_ hD
    refine le_trans (card_le_card (t := (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).image
      fun e => (Fin.natAdd a e.1, Fin.natAdd a e.2)) ?_) card_image_le
    rintro ⟨i, j⟩ he
    simp only [hQ, mem_filter, mem_compl, mem_univ, true_and, not_or, not_lt] at he
    obtain ⟨⟨-, h2⟩, h3, h4⟩ := he
    obtain ⟨i', rfl⟩ : ∃ i', i = Fin.natAdd a i' := ⟨⟨i.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
    have h3' : a + i'.1 < j.1 := h3
    obtain ⟨j', rfl⟩ : ∃ j', j = Fin.natAdd a j' := ⟨⟨j.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
    refine mem_image.2 ⟨(i', j'), mem_filter.2 ⟨mem_univ _, by simpa using h3, ?_⟩, rfl⟩
    exact fun h => h4 ((w1 i' j').trans h)

end FiniteMath.SymmLaws
