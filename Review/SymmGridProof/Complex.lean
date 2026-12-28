module

public import Review.SymmGridProof.Specialize
public import Review.SymmGridProof.FieldBound
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The weighted upper bound for a fixed pool of complex numbers -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmGrid
open Finset Matrix FiniteMath.SymmCount
open FiniteMath.SymmWeight (sum_le_inj sum_cover)
open scoped Classical

/-- Ranks zero and one. -/
theorem small_rank {K : Type} [Field K] [Algebra ℚ K] {Γ : Pool K} {κ : ℝ} (κ0 : 0 ≤ κ) {n t : ℕ} (ht : t ≤ 1) (htn : t ≤ n)
    {σ : Fin n → Fin n → Γ.Sym → ℝ} (hσ : IsSym Γ ((2:ℝ)^κ) σ) :
    ∑ X ∈ family Γ n t false, bwt σ X ≤ (2:ℝ)^((3+2*κ+Γ.bits)*n) := by
  have bb := Γ.bits_nonneg
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have z : ∑ X ∈ family Γ n 0 true, bwt σ X ≤ 1 := by
    have h1 : ∑ X ∈ family Γ n 0 true, bwt σ X ≤ ((family Γ n 0 true).card : ℝ) := by
      rw [← nsmul_one, ← sum_const]
      exact sum_le_sum fun X _ => prod_le_one₀ (fun z _ => hσ.cell_nonneg _ _) fun z _ => hσ.cell_le_one _ _
    exact h1.trans (by exact_mod_cast rank_zero_card n)
  have cov : ∑ X ∈ family Γ n t false, bwt σ X ≤ ∑ s ∈ range (t+1), ∑ X ∈ family Γ n s true, bwt σ X :=
    sum_cover _ _ _ _ hσ.bwt_nonneg fun X hX => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
      simp only [Bool.false_eq_true, ite_false] at h2
      exact ⟨(entries Γ X).rank, mem_range.2 (Nat.lt_succ_of_le h2), mem_filter.2 ⟨mem_univ _, h1, by simp⟩⟩
  refine cov.trans ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl
  · rw [zero_add, sum_range_one]
    exact z.trans (Real.one_le_rpow one_le_two (by positivity))
  · rw [sum_range_succ, sum_range_one]
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast htn
    have o := trivial_mass htn le_rfl κ0 hσ
    rw [Nat.cast_one, mul_one] at o
    have o1 : (1:ℝ) ≤ (2:ℝ)^((2+2*κ+Γ.bits)*n) := Real.one_le_rpow one_le_two (by positivity)
    calc _ ≤ 1 + (2:ℝ)^((2+2*κ+Γ.bits)*n) := add_le_add z o
      _ ≤ 2 * (2:ℝ)^((2+2*κ+Γ.bits)*n) := by linarith
      _ = (2:ℝ)^(1 + (2+2*κ+Γ.bits)*n) := by rw [Real.rpow_add two_pos, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- Both bounds for a pool in any field of characteristic zero that is closed under the sign. -/
theorem pool_bound (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) {F : Type} [Field F] [Algebra ℚ F]
    (Γ : Pool F) (e : ℤ) (he : e = 1 ∨ e = -1) (hε : Γ.ε = e) (κ₂ : ℝ) (κ₂0 : 0 ≤ κ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : ℝ), 0 < κ → κ ≤ κ₂ → ∀ (n t : ℕ) (σ : Fin n → Fin n → Γ.Sym → ℝ),
      IsSym Γ ((2:ℝ)^κ) σ → t ≤ n →
      (2 ≤ t → ∑ X ∈ family Γ n t false, bwt σ X ≤ (2:ℝ)^(κ*lead n t + C*((n:ℝ)*t*omega t))) ∧
      (t ≤ 1 → ∑ X ∈ family Γ n t false, bwt σ X ≤ (2:ℝ)^(C*n)) := by
  obtain ⟨K, fK, aK, l, b, val', B, inj, z, opp, int, rk⟩ := specialize Γ e hε
  have ee : (e:K) * e = 1 := by rcases he with rfl | rfl <;> simp
  let Γ' : Pool K := ⟨Γ.Sym, Γ.fin, val', inj, Γ.zero, z, Γ.opp, e, ee, opp⟩
  have hΓ : Γ'.Int b (B+1) := by
    refine ⟨fun x => (int x).mono (Nat.le_succ _), ?_⟩
    change IntB (B+1) (reg b (e:K))
    rcases he with rfl | rfl
    · rw [Int.cast_one]; exact intB_reg_one (by omega)
    · rw [Int.cast_neg, Int.cast_one, map_neg]; exact (intB_reg_one (by omega)).neg
  obtain ⟨C, C0, hC⟩ := field_bound p Cf hFR b Γ' (B+1) hΓ κ₂ κ₂0
  have bb := Γ'.bits_nonneg
  refine ⟨C + (3+2*κ₂+Γ'.bits), by positivity, fun κ κ0 hκ n t σ hσ htn => ?_⟩
  have hσ' : IsSym Γ' ((2:ℝ)^κ) σ := ⟨hσ.nonneg, hσ.le_one, hσ.rev, hσ.total⟩
  have sub : ∑ X ∈ family Γ n t false, bwt σ X ≤ ∑ X ∈ family Γ' n t false, bwt σ X := by
    refine sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => hσ'.bwt_nonneg X
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
    simp only [Bool.false_eq_true, ite_false] at h2
    refine mem_filter.2 ⟨mem_univ _, h1, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    exact (rk n X h1).trans h2
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  constructor
  · intro ht
    refine (sub.trans (hC κ κ0 hκ n t σ hσ' ht htn)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have : 0 ≤ (3+2*κ₂+Γ'.bits)*((n:ℝ)*t*omega t) := by positivity
    linarith
  · intro ht
    refine (sub.trans (small_rank κ0.le ht htn hσ')).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_right (by linarith) n0

/-- Complex matrices with `Aᵀ = εA`, the entry at each strict upper position `(i,j)` in `A i j` and
the diagonal entry at `i` in `D i`. -/
def Admissible {n : ℕ} (ε : ℂ) (A : Fin n → Fin n → Finset ℂ) (D : Fin n → Finset ℂ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | Mᵀ = ε • M ∧ (∀ i j, i < j → M i j ∈ A i j) ∧ ∀ i, M i i ∈ D i}

/-- The product of the strict upper weights. -/
def weight {n : ℕ} (w : Fin n → Fin n → ℂ → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∏ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2), w q.1 q.2 (M q.1 q.2)

/-- The pool enlarged by zero and by the sign. -/
def closedPool (P : Finset ℂ) (ε : ℂ) (hε : ε*ε = 1) : Pool ℂ where
  Sym := ↥(insert 0 (P ∪ P.image (ε * ·)))
  fin := inferInstance
  val := Subtype.val
  inj := Subtype.val_injective
  zero := ⟨0, mem_insert_self _ _⟩
  val_zero := rfl
  opp := fun x => ⟨ε * x.1, by
    have hx := x.2
    simp only [mem_insert, mem_union, mem_image] at hx ⊢
    rcases hx with h | h | ⟨y, hy, h⟩
    · left; rw [h, mul_zero]
    · right; right; exact ⟨_, h, rfl⟩
    · right; left; rw [← h, ← mul_assoc, hε, one_mul]; exact hy⟩
  ε := ε
  sq := hε
  val_opp := fun _ => rfl

/-- Weights on ordered pairs from the strict upper weights and the diagonal sets. -/
def fullWeight {n : ℕ} {P : Finset ℂ} {ε : ℂ} {hε : ε*ε = 1} (w : Fin n → Fin n → ℂ → ℝ) (D : Fin n → Finset ℂ) :
    Fin n → Fin n → (closedPool P ε hε).Sym → ℝ := fun i j x =>
  if i < j then (if x.1 ∈ P then w i j x.1 else 0) else if j < i then (if ε*x.1 ∈ P then w j i (ε*x.1) else 0)
    else if x.1 ∈ D i ∧ ε*x.1 = x.1 then 1 else 0

theorem fullWeight_sym {n : ℕ} {P : Finset ℂ} {ε : ℂ} {hε : ε*ε = 1} {w : Fin n → Fin n → ℂ → ℝ}
    {D : Fin n → Finset ℂ} {a : ℝ}
    (hw : ∀ i j, i < j → (∀ x ∈ P, 0 ≤ w i j x ∧ w i j x ≤ 1) ∧ ∑ x ∈ P, w i j x ≤ a) :
    IsSym (closedPool P ε hε) a (fullWeight (P := P) (ε := ε) (hε := hε) w D) := by
  have ee : ∀ x : ℂ, ε*(ε*x) = x := fun x => by rw [← mul_assoc, hε, one_mul]
  have rev : ∀ i j b, fullWeight (P := P) (ε := ε) (hε := hε) w D i j b =
      fullWeight w D j i ((closedPool P ε hε).opp b) := by
    intro i j b
    have e : ((closedPool P ε hε).opp b).1 = ε*b.1 := rfl
    unfold fullWeight
    rw [e]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.not_gt, if_true, if_false, ee]
    · simp only [lt_irrefl, if_false, ee]
      by_cases h : ε*b.1 = b.1
      · rw [h]
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h h'.2.symm)]
    · simp only [h, h.not_gt, if_true, if_false]
  have bd : ∀ i j, i < j → ∀ b, 0 ≤ fullWeight (P := P) (ε := ε) (hε := hε) w D i j b ∧
      fullWeight (P := P) (ε := ε) (hε := hε) w D i j b ≤ 1 := by
    intro i j h b
    simp only [fullWeight, h, if_true]
    split
    · next hb => exact (hw i j h).1 _ hb
    · exact ⟨le_rfl, zero_le_one⟩
  have bd' : ∀ i j b, 0 ≤ fullWeight (P := P) (ε := ε) (hε := hε) w D i j b ∧
      fullWeight (P := P) (ε := ε) (hε := hε) w D i j b ≤ 1 := by
    intro i j b
    rcases lt_trichotomy i j with h | rfl | h
    · exact bd i j h b
    · simp only [fullWeight, lt_irrefl, if_false]
      split
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · rw [rev]; exact bd j i h _
  have tot : ∀ i j, i < j → ∑ b, fullWeight (P := P) (ε := ε) (hε := hε) w D i j b ≤ a := by
    intro i j h
    refine le_trans (le_of_eq ?_) (hw i j h).2
    simp only [fullWeight, h, if_true]
    have hP : P ⊆ insert 0 (P ∪ P.image (ε * ·)) := fun x hx => mem_insert_of_mem (mem_union_left _ hx)
    have h1 : ∑ b : (closedPool P ε hε).Sym, (if b.1 ∈ P then w i j b.1 else 0) =
        ∑ x ∈ insert 0 (P ∪ P.image (ε * ·)), (if x ∈ P then w i j x else 0) :=
      sum_coe_sort (insert 0 (P ∪ P.image (ε * ·))) fun x => if x ∈ P then w i j x else 0
    rw [h1, ← sum_filter]
    congr 1
    ext x; simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hP h, h⟩⟩
  refine ⟨fun i j b => (bd' i j b).1, fun i j b => (bd' i j b).2, rev, fun i j h => ?_⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact tot i j h
  · refine le_trans (le_of_eq ?_) (tot j i h)
    have inv : Function.Involutive (closedPool P ε hε).opp := (closedPool P ε hε).opp_opp
    exact (sum_congr rfl fun b _ => rev i j b).trans
      (Equiv.sum_comp (inv.toPerm _) fun b => fullWeight (P := P) (ε := ε) (hε := hε) w D j i b)

theorem admissible_finite {n : ℕ} (ε : ℂ) (hε : ε*ε = 1) (A : Fin n → Fin n → Finset ℂ) (D : Fin n → Finset ℂ) :
    (Admissible ε A D).Finite := by
  let B : Fin n → Fin n → Finset ℂ := fun i j =>
    if i < j then A i j else if j < i then (A j i).image (ε * ·) else D i
  have : (Set.pi Set.univ fun i => Set.pi Set.univ fun j => (B i j : Set ℂ)).Finite :=
    Set.Finite.pi fun i => Set.Finite.pi fun j => (B i j).finite_toSet
  refine this.subset fun M hM => ?_
  obtain ⟨h1, h2, h3⟩ := hM
  intro i _ j _
  change M i j ∈ (B i j : Set ℂ)
  rw [mem_coe]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [B, h, if_true]; exact h2 i j h
  · simp only [B, lt_irrefl, if_false]; exact h3 i
  · simp only [B, h, h.not_gt, if_true, if_false]
    exact mem_image.2 ⟨_, h2 j i h, (congrFun (congrFun h1 j) i).symm⟩

/-- The weight of a matrix is the weight of its table of symbols. -/
theorem weight_eq {n : ℕ} {P : Finset ℂ} {ε : ℂ} {hε : ε*ε = 1} {w : Fin n → Fin n → ℂ → ℝ}
    {D : Fin n → Finset ℂ} {a : ℝ}
    (hσ : IsSym (closedPool P ε hε) a (fullWeight (P := P) (ε := ε) (hε := hε) w D))
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ Admissible ε (fun _ _ => P) D)
    (X : Fin n → Fin n → (closedPool P ε hε).Sym) (hX : ∀ i j, (X i j).1 = M i j)
    (sX : ∀ i j, X i j = (closedPool P ε hε).opp (X j i)) :
    weight w M = bwt (fullWeight (P := P) (ε := ε) (hε := hε) w D) X := by
  obtain ⟨h1, h2, h3⟩ := hM
  unfold weight bwt
  set S := (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2)
  have inj : ∀ q ∈ S, ∀ q' ∈ S, s(q.1, q.2) = s(q'.1, q'.2) → q = q' := by
    rintro ⟨i, j⟩ hq ⟨i', j'⟩ hq' h
    have hq := (mem_filter.1 hq).2
    have hq' := (mem_filter.1 hq').2
    rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext e1 e2
    · simp only at e1 e2 hq hq'
      rw [e1, e2] at hq; exact absurd hq hq'.not_gt
  rw [← prod_subset (subset_univ (S.image fun q => s(q.1, q.2))) ?_, prod_image inj]
  · refine prod_congr rfl fun q hq => ?_
    have hq := (mem_filter.1 hq).2
    rw [cell_mk hσ sX]
    simp only [fullWeight, hq, if_true, hX]
    rw [if_pos (h2 _ _ hq)]
  · intro z _ hz
    induction z with
    | _ i j =>
      have hij : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hz (mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
        · exact hz (mem_image.2 ⟨(j, i), mem_filter.2 ⟨mem_univ _, h⟩, Sym2.eq_swap⟩)
      subst hij
      rw [cell_mk hσ sX]
      simp only [fullWeight, lt_irrefl, if_false, hX]
      refine if_pos ⟨h3 i, ?_⟩
      exact (congrFun (congrFun h1 i) i).symm

/-- The first display of Proposition 9.1 and its supplement at ranks zero and one. -/
theorem weighted_upper (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) (P : Finset ℂ) (a₁ a₂ : ℝ)
    (h₁ : 1 < a₁) :
    ∃ K : ℝ, ∀ a : ℝ, a₁ ≤ a → a ≤ a₂ → ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ (n t : ℕ) (w : Fin n → Fin n → ℂ → ℝ)
      (D : Fin n → Finset ℂ),
      (∀ i j, i < j → (∀ x ∈ P, 0 ≤ w i j x ∧ w i j x ≤ 1) ∧ ∑ x ∈ P, w i j x ≤ a) →
      (∀ i, D i ⊆ insert 0 P) → t ≤ n →
      {M ∈ Admissible ε (fun _ _ => P) D | M.rank ≤ t}.Finite ∧
      (2 ≤ t → ∑ᶠ M ∈ {M ∈ Admissible ε (fun _ _ => P) D | M.rank ≤ t}, weight w M ≤
        a^(lead n t + K*((n:ℝ)*t*omega t))) ∧
      (t ≤ 1 → ∑ᶠ M ∈ {M ∈ Admissible ε (fun _ _ => P) D | M.rank ≤ t}, weight w M ≤ a^(K*n)) := by
  have one : ∀ (e : ℤ) (he : e = 1 ∨ e = -1), ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, a₁ ≤ a → a ≤ a₂ →
      ∀ (n t : ℕ) (w : Fin n → Fin n → ℂ → ℝ) (D : Fin n → Finset ℂ),
      (∀ i j, i < j → (∀ x ∈ P, 0 ≤ w i j x ∧ w i j x ≤ 1) ∧ ∑ x ∈ P, w i j x ≤ a) →
      (∀ i, D i ⊆ insert 0 P) → t ≤ n →
      {M ∈ Admissible (e:ℂ) (fun _ _ => P) D | M.rank ≤ t}.Finite ∧
      (2 ≤ t → ∑ᶠ M ∈ {M ∈ Admissible (e:ℂ) (fun _ _ => P) D | M.rank ≤ t}, weight w M ≤
        a^(lead n t + K*((n:ℝ)*t*omega t))) ∧
      (t ≤ 1 → ∑ᶠ M ∈ {M ∈ Admissible (e:ℂ) (fun _ _ => P) D | M.rank ≤ t}, weight w M ≤ a^(K*n)) := by
    intro e he
    have ee : (e:ℂ)*e = 1 := by rcases he with rfl | rfl <;> simp
    set Γ := closedPool P e ee with hΓ
    obtain ⟨C, C0, hC⟩ := pool_bound p Cf hFR Γ e he rfl (max (Real.logb 2 a₂) 0) (le_max_right _ _)
    have k1 : 0 < Real.logb 2 a₁ := Real.logb_pos one_lt_two h₁
    refine ⟨C/Real.logb 2 a₁, by positivity, fun a ha ha' n t w D hw hD htn => ?_⟩
    have a0 : 0 < a := by linarith
    set κ := Real.logb 2 a with hκ
    have κ1 : Real.logb 2 a₁ ≤ κ := Real.logb_le_logb_of_le one_lt_two (by linarith) ha
    have κ2 : κ ≤ max (Real.logb 2 a₂) 0 := (Real.logb_le_logb_of_le one_lt_two a0 ha').trans (le_max_left _ _)
    have κ0 : 0 < κ := k1.trans_le κ1
    have aκ : a = (2:ℝ)^κ := (Real.rpow_logb two_pos (by norm_num) a0).symm
    have hσ := fullWeight_sym (hε := ee) (D := D) hw
    have hσ' := hσ
    rw [aκ] at hσ
    obtain ⟨b1, b2⟩ := hC κ κ0 κ2 n t _ hσ htn
    set S := {M ∈ Admissible (e:ℂ) (fun _ _ => P) D | M.rank ≤ t} with hS
    have fS : S.Finite := (admissible_finite _ ee _ _).subset fun _ h => h.1
    have mem : ∀ M ∈ S, ∀ i j, M i j ∈ insert 0 (P ∪ P.image ((e:ℂ) * ·)) := by
      rintro M ⟨⟨h1, h2, h3⟩, -⟩ i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact mem_insert_of_mem (mem_union_left _ (h2 i j h))
      · rcases mem_insert.1 (hD i (h3 i)) with h | h
        · rw [h]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ h)
      · exact mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨_, h2 j i h, (congrFun (congrFun h1 j) i).symm⟩))
    let Φ : Matrix (Fin n) (Fin n) ℂ → Tab Γ n := fun M i j =>
      if h : M i j ∈ insert 0 (P ∪ P.image ((e:ℂ) * ·)) then ⟨M i j, h⟩ else Γ.zero
    have hΦ : ∀ M ∈ S, ∀ i j, (Φ M i j).1 = M i j := by
      intro M hM i j
      have : Φ M i j = ⟨M i j, mem M hM i j⟩ := dif_pos (mem M hM i j)
      rw [this]
    have sΦ : ∀ M ∈ S, ∀ i j, Φ M i j = Γ.opp (Φ M j i) := by
      intro M hM i j
      apply Subtype.ext
      change (Φ M i j).1 = (e:ℂ) * (Φ M j i).1
      rw [hΦ M hM, hΦ M hM]
      exact congrFun (congrFun hM.1.1 j) i
    have main : ∑ᶠ M ∈ S, weight w M ≤ ∑ X ∈ family Γ n t false, bwt (fullWeight (hε := ee) w D) X := by
      rw [finsum_mem_eq_finite_toFinset_sum _ fS]
      refine sum_le_inj _ _ Φ ?_ ?_ _ _ hσ.bwt_nonneg ?_
      · intro M hM
        rw [Set.Finite.mem_toFinset] at hM
        refine mem_filter.2 ⟨mem_univ _, sΦ M hM, ?_⟩
        simp only [Bool.false_eq_true, ite_false]
        have : entries Γ (Φ M) = M := by ext i j; exact hΦ M hM i j
        rw [this]; exact hM.2
      · intro M hM M' hM' h
        rw [Set.Finite.mem_toFinset] at hM hM'
        ext i j
        rw [← hΦ M hM, ← hΦ M' hM', h]
      · intro M hM
        rw [Set.Finite.mem_toFinset] at hM
        exact (weight_eq hσ hM.1 (Φ M) (hΦ M hM) (sΦ M hM)).le
    have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have cc : C ≤ κ*(C/Real.logb 2 a₁) := by
      rw [← mul_div_assoc, le_div_iff₀ k1, mul_comm κ]; gcongr
    refine ⟨fS, fun ht => (main.trans (b1 ht)).trans ?_, fun ht => (main.trans (b2 ht)).trans ?_⟩
    · rw [aκ, ← Real.rpow_mul two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have := mul_le_mul_of_nonneg_right cc (by positivity : 0 ≤ (n:ℝ)*t*omega t)
      linarith
    · rw [aκ, ← Real.rpow_mul two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have := mul_le_mul_of_nonneg_right cc n0
      linarith
  obtain ⟨K₁, K10, H₁⟩ := one 1 (Or.inl rfl)
  obtain ⟨K₂, K20, H₂⟩ := one (-1) (Or.inr rfl)
  refine ⟨max K₁ K₂, fun a ha ha' ε hε n t w D hw hD htn => ?_⟩
  have a1 : 1 ≤ a := by linarith
  have ω0 : 0 ≤ omega t := Real.sqrt_nonneg _
  rcases hε with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := H₁ a ha ha' n t w D hw hD htn
    rw [Int.cast_one] at h1 h2 h3
    exact ⟨h1, fun ht => (h2 ht).trans (Real.rpow_le_rpow_of_exponent_le a1 (by gcongr; exact le_max_left _ _)),
      fun ht => (h3 ht).trans (Real.rpow_le_rpow_of_exponent_le a1 (by gcongr; exact le_max_left _ _))⟩
  · obtain ⟨h1, h2, h3⟩ := H₂ a ha ha' n t w D hw hD htn
    rw [Int.cast_neg, Int.cast_one] at h1 h2 h3
    exact ⟨h1, fun ht => (h2 ht).trans (Real.rpow_le_rpow_of_exponent_le a1 (by gcongr; exact le_max_right _ _)),
      fun ht => (h3 ht).trans (Real.rpow_le_rpow_of_exponent_le a1 (by gcongr; exact le_max_right _ _))⟩

end FiniteMath.SymmGrid
