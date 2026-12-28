module

public import Review.MarginPairsProof.Pair

@[expose] public section

/-! # Linked rows and singularity: inclusion and exclusion -/

noncomputable section
namespace MarginPairs
open Finset MarginLowRank.Answer Filter
open scoped Real Classical Topology

/-- The two kinds of links: copy or complement. -/
def flip {n : ℕ} (σ : Bool) (x : Fin n → Bool) : Fin n → Bool := fun j => xor σ (x j)

lemma flip_flip {n : ℕ} (σ : Bool) (x : Fin n → Bool) : flip σ (flip σ x) = x := by
  funext j; simp [flip]

lemma rank_lt_of_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) (v0 : v ≠ 0)
    (h : Matrix.vecMul v A = 0) : A.rank < m := by
  by_contra h'
  have r : A.rank = m := le_antisymm (A.rank_le_height) (not_lt.1 h')
  have li : LinearIndependent ℝ A.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact r.symm.trans A.rank_eq_finrank_span_row
  have inj := Matrix.vecMul_injective_iff.2 li
  exact v0 (inj (show Matrix.vecMul v A = Matrix.vecMul 0 A by rw [h, Matrix.zero_vecMul]))

/-- A link forces a dependence of the rows. -/
lemma link_singular {m n a c : ℕ} (hm : 3 ≤ m) {X : Fin m → Fin n → Bool} (hX : Regular a c X)
    {i i' : Fin m} (hi : i ≠ i') {σ : Bool} (h : X i' = flip σ (X i)) : 1 ≤ deficiency X := by
  have key : (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank < m := by
    cases σ
    · refine rank_lt_of_left _ (Pi.single i 1 - Pi.single i' 1) ?_ ?_
      · intro e
        have := congrFun e i
        simp [hi] at this
      · rw [Matrix.sub_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul]
        funext j
        simp [Matrix.row, h, flip]
    · obtain ⟨k, hk⟩ : ∃ k : Fin m, k ∉ ({i, i'} : Finset (Fin m)) := by
        by_contra h'
        push Not at h'
        have : (univ : Finset (Fin m)) ⊆ {i, i'} := fun k _ => h' k
        have := (card_le_card this).trans card_le_two
        rw [card_univ, Fintype.card_fin] at this
        omega
      simp only [mem_insert, mem_singleton, not_or] at hk
      refine rank_lt_of_left _ ((c : ℝ) • (Pi.single i 1 + Pi.single i' 1) - fun _ => 1) ?_ ?_
      · intro e
        have := congrFun e k
        simp [hk.1, hk.2] at this
      · rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.add_vecMul, Matrix.single_one_vecMul,
          Matrix.single_one_vecMul]
        funext j
        have s : ∑ l, (if X l j then (1 : ℝ) else 0) = c := by
          rw [← hX.2 j, card_filter]; push_cast; rfl
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Matrix.row, Matrix.of_apply,
          Matrix.vecMul, dotProduct, one_mul, s, smul_eq_mul, Pi.zero_apply, h, flip]
        cases X i j <;> simp
  unfold deficiency; omega

/-- Two links that share a row. -/
theorem shared (cgm : DenseEnumeration) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ (u v w : Fin m), u ≠ v → u ≠ w → v ≠ w →
        ∀ σ σ' : Bool, pr m n a c (fun X => X v = flip σ (X u) ∧ X w = flip σ' (X u)) ≤
          C / (n.choose a : ℝ) ^ 2 := by
  obtain ⟨C, C0, n₀, h⟩ := few_upper cgm 3 hl hη
  refine ⟨C, C0, n₀, ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc u v w uv uw vw σ σ'
  let ρ : Fin 3 ↪ Fin m := ⟨![u, v, w], by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [Ne.symm]⟩
  have H := h m n hn hm hmn p p1 p2 a c ha hc ρ (fun y => y 1 = flip σ (y 0) ∧ y 2 = flip σ' (y 0))
  refine (show _ ≤ _ from H).trans ?_
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have cnt : #{x : Fin 3 → Fin n → Bool | (∀ i, #{j | x i j = true} = a) ∧
      (x 1 = flip σ (x 0) ∧ x 2 = flip σ' (x 0))} ≤ n.choose a := by
    rw [← MarginLowRank.card_rows n a]
    apply card_le_card_of_injOn (fun x => x 0)
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [← ones]; exact hx.1 0
    · intro x hx y hy e
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy e
      funext k
      fin_cases k
      · exact e
      · exact (hx.2.1.trans (by rw [e])).trans hy.2.1.symm
      · exact (hx.2.2.trans (by rw [e])).trans hy.2.2.symm
  have cnt' : ((#{x : Fin 3 → Fin n → Bool | (∀ i, #{j | x i j = true} = a) ∧
      (x 1 = flip σ (x 0) ∧ x 2 = flip σ' (x 0))} : ℕ) : ℝ) ≤ n.choose a := by exact_mod_cast cnt
  calc _ ≤ C * (n.choose a : ℝ) / (n.choose a : ℝ) ^ 3 := by gcongr; convert cnt
    _ = _ := by field_simp

/-- Two links on four rows. -/
theorem disjoint_links (cgm : DenseEnumeration) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ (u v w z : Fin m), u ≠ v → u ≠ w → u ≠ z →
        v ≠ w → v ≠ z → w ≠ z →
        ∀ σ σ' : Bool, pr m n a c (fun X => X v = flip σ (X u) ∧ X z = flip σ' (X w)) ≤
          C / (n.choose a : ℝ) ^ 2 := by
  obtain ⟨C, C0, n₀, h⟩ := few_upper cgm 4 hl hη
  refine ⟨C, C0, n₀, ?_⟩
  intro m n hn hm hmn p p1 p2 a c ha hc u v w z uv uw uz vw vz wz σ σ'
  let ρ : Fin 4 ↪ Fin m := ⟨![u, v, w, z], by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [Ne.symm]⟩
  have H := h m n hn hm hmn p p1 p2 a c ha hc ρ (fun y => y 1 = flip σ (y 0) ∧ y 3 = flip σ' (y 2))
  refine (show _ ≤ _ from H).trans ?_
  have an : a ≤ n := by
    have : (a : ℝ) ≤ n := by rw [ha]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have b0 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an
  have cnt : #{x : Fin 4 → Fin n → Bool | (∀ i, #{j | x i j = true} = a) ∧
      (x 1 = flip σ (x 0) ∧ x 3 = flip σ' (x 2))} ≤ n.choose a * n.choose a := by
    rw [← MarginLowRank.card_rows n a, ← card_product]
    apply card_le_card_of_injOn (fun x => (x 0, x 2))
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_product, Set.mem_prod] at hx ⊢
      rw [← ones, ← ones]; exact ⟨hx.1 0, hx.1 2⟩
    · intro x hx y hy e
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hx hy e
      funext k
      fin_cases k
      · exact e.1
      · exact (hx.2.1.trans (by rw [e.1])).trans hy.2.1.symm
      · exact e.2
      · exact (hx.2.2.trans (by rw [e.2])).trans hy.2.2.symm
  have cnt' : ((#{x : Fin 4 → Fin n → Bool | (∀ i, #{j | x i j = true} = a) ∧
      (x 1 = flip σ (x 0) ∧ x 3 = flip σ' (x 2))} : ℕ) : ℝ) ≤ n.choose a * n.choose a := by
    exact_mod_cast cnt
  calc _ ≤ C * ((n.choose a : ℝ) * n.choose a) / (n.choose a : ℝ) ^ 4 := by gcongr; convert cnt'
    _ = _ := by field_simp

/-- A link event: a pair of rows and a kind. -/
abbrev Link (m : ℕ) := (Fin m × Fin m) × Bool

def Holds {m n : ℕ} (l : Link m) (X : Fin m → Fin n → Bool) : Prop := X l.1.2 = flip l.2 (X l.1.1)

lemma Holds.symm {m n : ℕ} {u v : Fin m} {σ : Bool} {X : Fin m → Fin n → Bool} :
    X v = flip σ (X u) ↔ X u = flip σ (X v) := by
  constructor <;> intro h <;> rw [h, flip_flip]

lemma pr_mono {m n a c : ℕ} {E F : (Fin m → Fin n → Bool) → Prop} (h : ∀ X, Regular a c X → E X → F X) :
    pr m n a c E ≤ pr m n a c F := by
  unfold pr
  gcongr
  intro hE
  exact h _ ‹_› hE

lemma pr_nonneg {m n a c : ℕ} (E : (Fin m → Fin n → Bool) → Prop) : 0 ≤ pr m n a c E := by
  unfold pr; positivity

/-- Two different links hold together with probability O(1/b²). -/
theorem two_links (cgm : DenseEnumeration) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ n → lam * n ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ l l' : Link m, l.1.1 < l.1.2 → l'.1.1 < l'.1.2 →
        l ≠ l' → pr m n a c (fun X => Holds l X ∧ Holds l' X) ≤ C / (n.choose a : ℝ) ^ 2 := by
  obtain ⟨C, C0, n₁, h1⟩ := shared cgm hl hη
  obtain ⟨C', C0', n₂, h2⟩ := disjoint_links cgm hl hη
  refine ⟨max C C', by positivity, max n₁ (max n₂ 1), ?_⟩
  rintro m n hn hm hmn p p1 p2 a c ha hc ⟨⟨u, v⟩, σ⟩ ⟨⟨w, z⟩, σ'⟩ uv wz ne
  simp only at uv wz
  have sh : ∀ x y t : Fin m, x ≠ y → x ≠ t → y ≠ t → ∀ τ τ' : Bool,
      pr m n a c (fun X => X y = flip τ (X x) ∧ X t = flip τ' (X x)) ≤ max C C' / (n.choose a : ℝ) ^ 2 := by
    intro x y t e1 e2 e3 τ τ'
    refine (h1 m n (by omega) hm hmn p p1 p2 a c ha hc x y t e1 e2 e3 τ τ').trans ?_
    gcongr; exact le_max_left _ _
  by_cases e1 : u = w
  · subst e1
    by_cases e2 : v = z
    · subst e2
      have : pr m n a c (fun X => Holds ((u, v), σ) X ∧ Holds ((u, v), σ') X) = 0 := by
        have none : ∀ X : Fin m → Fin n → Bool,
            ¬ (Regular a c X ∧ Holds ((u, v), σ) X ∧ Holds ((u, v), σ') X) := by
          rintro X ⟨-, h1, h2⟩
          have : flip σ (X u) = flip σ' (X u) :=
            (show X v = flip σ (X u) from h1).symm.trans h2
          have := congrFun this ⟨0, by omega⟩
          apply ne
          simp only [flip] at this
          cases σ <;> cases σ' <;> simp_all
        unfold pr; simp [none]
      rw [this]; positivity
    · exact sh u v z uv.ne wz.ne e2 σ σ'
  by_cases e2 : u = z
  · subst e2
    refine (pr_mono fun X _ h => ?_).trans (sh u v w uv.ne wz.ne' (by rintro rfl; omega) σ σ')
    exact ⟨h.1, Holds.symm.1 h.2⟩
  by_cases e3 : v = w
  · subst e3
    refine (pr_mono fun X _ h => ?_).trans (sh v u z uv.ne' wz.ne e2 σ σ')
    exact ⟨Holds.symm.1 h.1, h.2⟩
  by_cases e4 : v = z
  · subst e4
    refine (pr_mono fun X _ h => ?_).trans (sh v u w uv.ne' wz.ne' e1 σ σ')
    exact ⟨Holds.symm.1 h.1, Holds.symm.1 h.2⟩
  refine (h2 m n (by omega) hm hmn p p1 p2 a c ha hc u v w z uv.ne e1 e2 e3 e4 wz.ne σ σ').trans ?_
  gcongr; exact le_max_right _ _

/-- The indicator of an event. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_pos {P : Prop} (h : P) : ind P = 1 := ite_eq_left h
lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := ite_eq_right h
lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

/-- Inclusion and exclusion in the weak form N - N(N-1) ≤ 1[N ≥ 1]. -/
lemma union_lower {m n a c : ℕ} {ι : Type*} (I : Finset ι) (A : ι → (Fin m → Fin n → Bool) → Prop) :
    ∑ k ∈ I, pr m n a c (A k) - ∑ k ∈ I, ∑ l ∈ I with l ≠ k, pr m n a c (fun X => A k X ∧ A l X) ≤
      pr m n a c (fun X => ∃ k ∈ I, A k X) := by
  have e : ∀ E : (Fin m → Fin n → Bool) → Prop, pr m n a c E =
      (∑ X : Fin m → Fin n → Bool with Regular a c X, ind (E X)) /
        #{X : Fin m → Fin n → Bool | Regular a c X} := by
    intro E
    unfold pr ind
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
  simp only [e]
  rw [← sum_div]
  simp only [← sum_div]
  rw [← sub_div]
  gcongr
  rw [sum_comm]
  have sw : ∑ k ∈ I, ∑ l ∈ I with l ≠ k, ∑ X : Fin m → Fin n → Bool with Regular a c X,
      ind (A k X ∧ A l X) = ∑ X : Fin m → Fin n → Bool with Regular a c X,
        ∑ k ∈ I, ∑ l ∈ I with l ≠ k, ind (A k X ∧ A l X) := by
    rw [sum_comm (s := {X : Fin m → Fin n → Bool | Regular a c X})]
    apply sum_congr rfl; intro k _
    rw [sum_comm]
  rw [sw, ← sum_sub_distrib]
  apply sum_le_sum
  intro X _
  by_cases h : ∃ k ∈ I, A k X
  · rw [ind_pos h]
    obtain ⟨k, hk, hA⟩ := h
    rw [← sum_sub_distrib, ← add_sum_erase I _ hk]
    have : ∑ i ∈ I.erase k, (ind (A i X) - ∑ l ∈ I with l ≠ i, ind (A i X ∧ A l X)) ≤ 0 := by
      apply sum_nonpos
      intro i hi
      by_cases hi' : A i X
      · have : ind (A i X ∧ A k X) ≤ ∑ l ∈ I with l ≠ i, ind (A i X ∧ A l X) :=
          single_le_sum (f := fun l => ind (A i X ∧ A l X))
            (fun _ _ => ind_nonneg _) (by simp [hk, (ne_of_mem_erase hi).symm])
        rw [ind_pos ⟨hi', hA⟩] at this
        rw [ind_pos hi']
        linarith
      · rw [ind_neg hi']
        have : 0 ≤ ∑ l ∈ I with l ≠ i, ind (A i X ∧ A l X) := sum_nonneg fun _ _ => ind_nonneg _
        linarith
    have : 0 ≤ ∑ l ∈ I with l ≠ k, ind (A k X ∧ A l X) := sum_nonneg fun _ _ => ind_nonneg _
    rw [ind_pos hA]; linarith
  · rw [ind_neg h]
    push Not at h
    rw [sum_eq_zero fun k hk => ind_neg (h k hk)]
    have : 0 ≤ ∑ k ∈ I, ∑ l ∈ I with l ≠ k, ind (A k X ∧ A l X) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
    linarith

end MarginPairs
