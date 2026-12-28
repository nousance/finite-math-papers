module

public import Review.MarginMatchProof.Classes
public import Review.MarginPairsProof.Singular
public import Review.MarginGainProof.Answer

@[expose] public section

/-! # Links between the rows of a table -/

noncomputable section
namespace MarginMatch
open Finset MarginLowRank.Answer MarginPairs
open scoped Classical

abbrev Linked {m n : ℕ} (p : ℝ) (X : Fin m → Fin n → Bool) (i i' : Fin m) : Prop :=
  MarginGain.Answer.Linked p X i i'

/-- Being linked is an equivalence relation. -/
def link {m n : ℕ} (p : ℝ) (X : Fin m → Fin n → Bool) : Setoid (Fin m) where
  r := Linked p X
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro i j (h | ⟨h, h'⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, fun t => by rw [h', Bool.not_not]⟩
    trans := by
      rintro i j l (h | ⟨h, h'⟩) (g | ⟨g, g'⟩)
      · exact Or.inl (h.trans g)
      · exact Or.inr ⟨g, fun t => by rw [h]; exact g' t⟩
      · exact Or.inr ⟨h, fun t => by rw [← g]; exact h' t⟩
      · exact Or.inl (funext fun t => by rw [h', g', Bool.not_not]) }

/-- The centered entry. -/
def cen {m n : ℕ} (p : ℝ) (X : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (if X i j then (1 : ℝ) else 0) - p

lemma link_sign {m n : ℕ} {p : ℝ} {X : Fin m → Fin n → Bool} {i i' : Fin m} (h : Linked p X i i') :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j, cen p X i j = s * cen p X i' j := by
  rcases h with h | ⟨h, h'⟩
  · exact ⟨1, Or.inl rfl, fun j => by simp [cen, h]⟩
  · refine ⟨-1, Or.inr rfl, fun j => ?_⟩
    simp only [cen, Matrix.of_apply, h' j, h]
    cases X i' j <;> norm_num

lemma cen_col {m n a c : ℕ} {p : ℝ} {X : Fin m → Fin n → Bool} (hX : Regular a c X) (hc : (c : ℝ) = p * m)
    (j : Fin n) : ∑ i, cen p X i j = 0 := by
  have : ∑ i, (if X i j then (1 : ℝ) else 0) = c := by
    rw [← hX.2 j, card_filter]; push_cast; rfl
  simp only [cen, Matrix.of_apply, sum_sub_distrib, this]
  simp [hc, mul_comm]

lemma cen_row {m n a c : ℕ} {p : ℝ} {X : Fin m → Fin n → Bool} (hX : Regular a c X) (ha : (a : ℝ) = p * n)
    (i : Fin m) : ∑ j, cen p X i j = 0 := by
  have : ∑ j, (if X i j then (1 : ℝ) else 0) = a := by
    rw [← hX.1 i, card_filter]; push_cast; rfl
  simp only [cen, Matrix.of_apply, sum_sub_distrib, this]
  simp [ha, mul_comm]

lemma rank_lt {ι : Type} [Fintype ι] {n : ℕ} (A : Matrix ι (Fin n) ℝ) (v : ι → ℝ) (v0 : v ≠ 0)
    (h : Matrix.vecMul v A = 0) : A.rank < Fintype.card ι := by
  by_contra h'
  have r : A.rank = Fintype.card ι := le_antisymm (A.rank_le_card_height) (not_lt.1 h')
  have li : LinearIndependent ℝ A.row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    exact r.symm.trans A.rank_eq_finrank_span_row
  have inj := Matrix.vecMul_injective_iff.2 li
  exact v0 (inj (show Matrix.vecMul v A = Matrix.vecMul 0 A by rw [h, Matrix.zero_vecMul]))

lemma rank_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  simp only [← Matrix.finrank_range_mulVecLin]
  rw [Matrix.mulVecLin_add]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x, rfl⟩
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

lemma rank_one {m n : ℕ} (p : ℝ) (X : Fin m → Fin n → Bool) :
    (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank ≤ (cen p X).rank + 1 := by
  have e : (Matrix.of fun i j => if X i j then (1 : ℝ) else 0) =
      cen p X + Matrix.vecMulVec (fun _ => p) (fun _ => 1) := by
    ext i j; simp [cen, Matrix.vecMulVec]
  rw [e]
  exact (rank_add _ _).trans (Nat.add_le_add_left (Matrix.rank_vecMulVec_le _ _) _)

/-- Few classes of links force a rank deficiency. -/
lemma cls_deficit {m n a c k : ℕ} {p : ℝ} {X : Fin m → Fin n → Bool} (hX : Regular a c X)
    (hc : (c : ℝ) = p * m) (h : cls (link p X) + k ≤ m) (room : 2 * k + 2 ≤ m) : k ≤ deficiency X := by
  let ι := Quotient (link p X)
  let q : Fin m → ι := Quotient.mk (link p X)
  choose σ σ1 σ2 using fun i => link_sign (p := p) (X := X) (i := i) (i' := (q i).out)
    ((link p X).symm (Quotient.mk_out (s := link p X) i))
  let S : Matrix (Fin m) ι ℝ := Matrix.of fun i v => if q i = v then σ i else 0
  let R : Matrix ι (Fin n) ℝ := Matrix.of fun v j => cen p X v.out j
  have fac : cen p X = S * R := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [S, R, Matrix.of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    exact σ2 i j
  have up : (cen p X).rank ≤ R.rank := by rw [fac]; exact Matrix.rank_mul_le_right _ _
  have one := rank_one p X
  have key : (cen p X).rank + 1 ≤ m - k := by
    by_cases t0 : (fun v => ∑ i, S i v) = 0
    · have fib : ∀ v : ι, 2 ≤ #{i | q i = v} := by
        intro v
        have h1 : 0 < #{i | q i = v} := card_pos.2 ⟨v.out, mem_filter.2 ⟨mem_univ _, Quotient.out_eq v⟩⟩
        by_contra h2
        obtain ⟨i, hi⟩ := card_eq_one.1 (show #{i | q i = v} = 1 by omega)
        have h3 := congrFun t0 v
        simp only [S, Matrix.of_apply, Pi.zero_apply] at h3
        rw [← sum_filter, hi, sum_singleton] at h3
        rcases σ1 i with h4 | h4 <;> rw [h4] at h3 <;> norm_num at h3
      have h2 : 2 * Fintype.card ι ≤ m := by
        have h3 := card_eq_sum_card_fiberwise (f := q) (s := univ) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
        rw [card_univ, Fintype.card_fin] at h3
        have h4 := card_nsmul_le_sum univ (fun v => #{i | q i = v}) 2 fun v _ => fib v
        rw [card_univ, smul_eq_mul] at h4
        omega
      have : R.rank ≤ Fintype.card ι := R.rank_le_card_height
      omega
    · have : R.rank < Fintype.card ι := by
        apply rank_lt R _ t0
        funext j
        have h1 := cen_col hX hc j
        rw [fac] at h1
        simp only [Matrix.mul_apply] at h1
        rw [sum_comm] at h1
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
        rw [← h1]
        exact sum_congr rfl fun v _ => sum_mul _ _ _
      have : cls (link p X) = Fintype.card ι := rfl
      omega
  show k ≤ m - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank
  omega

lemma link_flip {m n : ℕ} {p : ℝ} {X : Fin m → Fin n → Bool} {i i' : Fin m} (h : Linked p X i i') :
    ∃ σ, X i = MarginPairs.flip σ (X i') := by
  rcases h with h | ⟨-, h⟩
  · exact ⟨false, by rw [h]; funext j; simp [MarginPairs.flip]⟩
  · exact ⟨true, by funext j; rw [h]; simp [MarginPairs.flip]⟩

/-- The number of windows with k dependent rows. -/
lemma dep_count (s k n a : ℕ) (p : ℝ) :
    #{y : Fin s → Fin n → Bool | (∀ i, #{j | y i j = true} = a) ∧ Dep (fun i j => Linked p y i j) k} ≤
      Fintype.card (Finset (Fin s) × (Fin s → Fin s) × (Fin s → Bool)) * (n.choose a) ^ (s - k) := by
  let G : Finset (Fin s) × (Fin s → Fin s) × (Fin s → Bool) → Finset (Fin s → Fin n → Bool) := fun q =>
    univ.filter fun y => #q.1 = k ∧ (∀ i, #{j | y i j = true} = a) ∧
      ∀ t ∈ q.1, q.2.1 t ∉ q.1 ∧ y t = MarginPairs.flip (q.2.2 t) (y (q.2.1 t))
  have sub : ({y : Fin s → Fin n → Bool | (∀ i, #{j | y i j = true} = a) ∧ Dep (fun i j => Linked p y i j) k} : Finset _) ⊆
      univ.biUnion G := by
    intro y hy
    obtain ⟨-, h1, T, cT, f, hf⟩ := mem_filter.1 hy
    have : ∀ t, ∃ σ, t ∈ T → y t = MarginPairs.flip σ (y (f t)) := by
      intro t
      by_cases ht : t ∈ T
      · obtain ⟨σ, hσ⟩ := link_flip (hf t ht).2
        exact ⟨σ, fun _ => hσ⟩
      · exact ⟨true, fun h => absurd h ht⟩
    choose σ hσ using this
    exact mem_biUnion.2 ⟨(T, f, σ), mem_univ _, mem_filter.2 ⟨mem_univ _, cT, h1, fun t ht => ⟨(hf t ht).1, hσ t ht⟩⟩⟩
  have cnt : #{x : Fin n → Bool | #{j | x j = true} = a} = n.choose a := by
    rw [← MarginLowRank.card_rows n a]
    congr 1; ext x; simp [ones]
  have each : ∀ q, #(G q) ≤ (n.choose a) ^ (s - k) := by
    rintro ⟨T, f, σ⟩
    by_cases cT : #T = k
    swap
    · rw [show G (T, f, σ) = ∅ from filter_eq_empty_iff.2 fun y _ h => cT h.1]; simp
    have := card_le_card_of_injOn (s := G (T, f, σ))
      (t := Fintype.piFinset fun _ : {i // i ∉ T} => ({x : Fin n → Bool | #{j | x j = true} = a} : Finset _))
      (fun y i => y i.1) (by
        intro y hy
        have hy := (mem_filter.1 (mem_coe.1 hy)).2
        exact mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, hy.2.1 _⟩)) (by
        intro y hy z hz e
        have hy := (mem_filter.1 (mem_coe.1 hy)).2.2.2
        have hz := (mem_filter.1 (mem_coe.1 hz)).2.2.2
        have out : ∀ i, i ∉ T → y i = z i := fun i hi => congrFun e ⟨i, hi⟩
        funext i
        by_cases hi : i ∈ T
        · rw [(hy i hi).2, (hz i hi).2, out _ (hy i hi).1]
        · exact out i hi)
    refine this.trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, prod_const, cnt, card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, cT]
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun q _ => each q).trans ?_))
  rw [sum_const, card_univ, smul_eq_mul]

end MarginMatch
