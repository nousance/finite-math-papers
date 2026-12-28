module

public import Review.LostBudgetProof.Nearby

@[expose] public section

/-!
# Candidate types from groups of all sizes
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- One set of groups: 4^l groups at each level l. -/
abbrev Grid (J : ℕ) : Type := Σ l : Fin (J+1), Fin (4^(l:ℕ))

/-- The size of the groups at level l is L 4^(J-l). -/
abbrev len (L J : ℕ) (p : Grid J) : ℕ := L*4^(J-(p.1:ℕ))

theorem len_pos {L : ℕ} (hL : 1 ≤ L) (J : ℕ) (p : Grid J) : 1 ≤ len L J p :=
  Nat.mul_pos hL (by positivity)

theorem len_sum (L J : ℕ) : ∑ p, len L J p = L*((J+1)*4^J) := by
  rw [Fintype.sum_sigma]
  simp only [len, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e (l : Fin (J+1)) : 4^(l:ℕ) * (L*4^(J-(l:ℕ))) = L*4^J := by
    rw [mul_left_comm, ← pow_add]; congr 2; omega
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Independence of two sets of groups. -/
theorem expect_split {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {μ : Measure (Types G)}
    {S : Finset (Types G)} (s : I₁ ⊕ I₂ → ℕ) (f : Draw S (fun a => s (.inl a)) → ℝ)
    (g : Draw S (fun b => s (.inr b)) → ℝ) :
    expect μ S s (fun ω => f (fun a => ω (.inl a)) * g (fun b => ω (.inr b))) =
      expect μ S (fun a => s (.inl a)) f * expect μ S (fun b => s (.inr b)) g := by
  unfold expect
  refine (Finset.sum_congr (s₂ := (univ : Finset (∀ i : I₁ ⊕ I₂, {t // t ∈ S} × Quotient (reportSetoid G (s i)))))
    (by ext; simp) fun _ _ => rfl).trans ?_
  refine (Fintype.sum_equiv (Equiv.sumPiEquivProdPi (fun i : I₁ ⊕ I₂ =>
    {t // t ∈ S} × Quotient (reportSetoid G (s i)))) _ (fun z => ((∏ i, joint μ S (s (.inl i)) (z.1 i)) * f z.1) *
      ((∏ i, joint μ S (s (.inr i)) (z.2 i)) * g z.2)) fun ω => ?_).trans ?_
  · rw [Fintype.prod_sum_type]
    simp only [Equiv.sumPiEquivProdPi_apply]
    ring
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The mean of a function of one of several independent parts of any types. -/
theorem pi_one {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)] (k : ∀ i, X i → ℝ)
    (k1 : ∀ i, ∑ x, k i x = 1) (i : I) (f : X i → ℝ) :
    ∑ x : ∀ i, X i, (∏ i, k i (x i)) * f (x i) = ∑ x, k i x * f x := by
  let g : ∀ j, X j → ℝ := Function.update (fun _ _ => 1) i f
  have e1 (x : ∀ i, X i) : ∏ j, g j (x j) = f (x i) := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hj; simp [g, hj]
    · simp
  have h : ∑ x : ∀ i, X i, (∏ i, k i (x i)) * ∏ i, g i (x i) = ∏ i, ∑ x, k i x * g i x := by
    simp only [← Finset.prod_mul_distrib]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [e1] at h
  rw [h, Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj; simp [g, hj, k1]
  · simp

variable {S : Finset (Types G)} {L J : ℕ} [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)}
  [IsProbabilityMeasure μ]

/-- The reports of one level. -/
theorem expect_level (hL : 1 ≤ L) (hμ : ∀ᵐ x ∂μ, x ∈ S) (l : Fin (J+1))
    (g : (Fin (4^(l:ℕ)) → Quotient (reportSetoid G (L*4^(J-(l:ℕ))))) → ℝ) :
    expect μ S (len L J) (fun ω => g (fun k => (ω ⟨l, k⟩).2)) =
      ∑ d, (∏ i, law μ (L*4^(J-(l:ℕ))) (d i)) * g d := by
  have ln (l : Fin (J+1)) : 1 ≤ L*4^(J-(l:ℕ)) := Nat.mul_pos hL (by positivity)
  let X (l : Fin (J+1)) : Type _ := Fin (4^(l:ℕ)) → {s // s ∈ S} × Quotient (reportSetoid G (L*4^(J-(l:ℕ))))
  let k (l : Fin (J+1)) (z : X l) : ℝ := ∏ i, joint μ S (L*4^(J-(l:ℕ))) (z i)
  have k1 (l) : ∑ z, k l z = 1 := draws_total (joint_total (ln l) hμ) _
  have h := pi_one k k1 l fun z => g fun i => (z i).2
  rw [← mean_given (n := L*4^(J-(l:ℕ))) hμ g]
  refine Eq.trans ?_ h
  unfold expect
  refine Eq.trans (b := ∑ ω : (∀ p : Grid J, {s // s ∈ S} × Quotient (reportSetoid G (L*4^(J-(p.1:ℕ))))),
    (∏ p : Grid J, joint μ S (L*4^(J-(p.1:ℕ))) (ω p)) * g (fun k => (ω ⟨l, k⟩).2))
    (Finset.sum_congr (by ext; simp) fun _ _ => rfl) ?_
  refine (Fintype.sum_equiv (Equiv.piCurry (fun (l : Fin (J+1)) (_ : Fin (4^(l:ℕ))) =>
    {s // s ∈ S} × Quotient (reportSetoid G (L*4^(J-(l:ℕ)))))) (fun ω => (∏ p : Grid J, joint μ S (L*4^(J-(p.1:ℕ))) (ω p)) *
      g (fun k => (ω ⟨l, k⟩).2)) (fun x : ∀ l, X l => (∏ i, k i (x i)) * g fun i => (x l i).2) fun ω => ?_).trans
    (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
  rw [Fintype.prod_sigma]
  rfl

/-- Distance of the observed proportions of a group from its type. -/
def gap (hL : 1 ≤ L) (ω : Draw S (len L J)) (p : Grid J) : ℝ :=
  typeDist G (seen G (len_pos hL J p) (ω p).2) (ω p).1.1

/-- A set of types near all observed proportions. -/
def Covers (hL : 1 ≤ L) (d : ∀ p : Grid J, Quotient (reportSetoid G (len L J p))) (P : Finset (Types G)) : Prop :=
  P.Nonempty ∧ ∀ p : Grid J, ∃ q ∈ P, typeDist G (seen G (len_pos hL J p) (d p)) q ≤ 3*(p.1:ℕ)*acc J p.1

omit [MeasurableSingletonClass (Types G)] in
theorem covers_least (hL : 1 ≤ L) (d : ∀ p : Grid J, Quotient (reportSetoid G (len L J p))) :
    ∃ P, Covers hL d P ∧ ∀ P', Covers hL d P' → P.card ≤ P'.card := by
  have ex : ∃ k, ∃ P, Covers hL d P ∧ P.card = k := by
    refine ⟨_, univ.image fun p => seen G (len_pos hL J p) (d p), ⟨⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ ⟨0, ⟨0, by positivity⟩⟩)⟩, fun p => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p), ?_⟩⟩,
      rfl⟩
    rw [typeDist_self]
    have := acc_pos J p.1
    positivity
  obtain ⟨P, hP, e⟩ := Nat.find_spec ex
  exact ⟨P, hP, fun P' hP' => e ▸ Nat.find_min' ex ⟨P', hP', rfl⟩⟩

/-- The number of groups whose observed proportions are far from their type. -/
def bad (hL : 1 ≤ L) (ω : Draw S (len L J)) : ℝ :=
  ∑ p : Grid J, if 3*(p.1:ℕ)*acc J p.1 < gap hL ω p then 1 else 0

omit [MeasurableSingletonClass (Types G)] in
theorem least_card (hL : 1 ≤ L) (ω : Draw S (len L J)) {P : Finset (Types G)}
    (least : ∀ P', Covers hL (fun p => (ω p).2) P' → P.card ≤ P'.card) :
    (P.card : ℝ) ≤ S.card + bad hL ω := by
  let B := univ.filter fun p : Grid J => 3*(p.1:ℕ)*acc J p.1 < gap hL ω p
  have cov : Covers hL (fun p => (ω p).2) (S ∪ B.image fun p => seen G (len_pos hL J p) (ω p).2) := by
    refine ⟨⟨_, Finset.mem_union_left _ (ω ⟨0, ⟨0, by positivity⟩⟩).1.2⟩, fun p => ?_⟩
    by_cases h : 3*(p.1:ℕ)*acc J p.1 < gap hL ω p
    · refine ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)), ?_⟩
      rw [typeDist_self]
      have := acc_pos J p.1
      positivity
    · exact ⟨_, Finset.mem_union_left _ (ω p).1.2, not_lt.mp h⟩
  have a := (least _ cov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have b : (B.card : ℝ) = bad hL ω := by rw [bad, Finset.sum_boole]
  rw [← b]
  exact_mod_cast a

/-! ## The distance of a true type from the candidates -/

def absentG (A : Finset (Grid J)) (y : {s // s ∈ S}) (ω : Draw S (len L J)) : ℝ :=
  ∏ i ∈ A, (1 - mark y (ω i))

def levelG (J : ℕ) (l : Fin (J+1)) : Finset (Grid J) := univ.image fun k : Fin (4^(l:ℕ)) => ⟨l, k⟩

def beforeG (J : ℕ) (l : Fin (J+1)) : Finset (Grid J) :=
  if h : (l:ℕ) = 0 then ∅ else levelG J ⟨l-1, by omega⟩

/-- Bound for the distance of y from the candidates. -/
def missedG (hL : 1 ≤ L) (y : {s // s ∈ S}) (ω : Draw S (len L J)) : ℝ :=
  ∑ l : Fin (J+1), (absentG (beforeG J l) y ω * (3*(l:ℕ)*acc J l) +
    ∑ i ∈ levelG J l, absentG (beforeG J l) y ω * (mark y (ω i) * gap hL ω i)) + absentG (levelG J (Fin.last J)) y ω

omit [MeasurableSingletonClass (Types G)] in
theorem absentG_mem (A : Finset (Grid J)) (y : {s // s ∈ S}) (ω : Draw S (len L J)) :
    0 ≤ absentG A y ω :=
  Finset.prod_nonneg fun i _ => by linarith [(mark_mem y (ω i)).2]

omit [MeasurableSingletonClass (Types G)] in
theorem gap_nonneg (hL : 1 ≤ L) (ω : Draw S (len L J)) (p) : 0 ≤ gap hL ω p := typeDist_nonneg _ _

omit [MeasurableSingletonClass (Types G)] in
theorem missedG_term (hL : 1 ≤ L) (y : {s // s ∈ S}) (ω : Draw S (len L J)) (l : Fin (J+1)) :
    0 ≤ absentG (beforeG J l) y ω * (3*(l:ℕ)*acc J l) +
      ∑ i ∈ levelG J l, absentG (beforeG J l) y ω * (mark y (ω i) * gap hL ω i) :=
  add_nonneg (mul_nonneg (absentG_mem _ _ _) (mul_nonneg (by positivity) (acc_pos _ _).le))
    (Finset.sum_nonneg fun i _ =>
      mul_nonneg (absentG_mem _ _ _) (mul_nonneg (mark_mem _ _).1 (gap_nonneg _ _ _)))

omit [MeasurableSingletonClass (Types G)] in
theorem missedG_nonneg (hL : 1 ≤ L) (y : {s // s ∈ S}) (ω : Draw S (len L J)) : 0 ≤ missedG hL y ω :=
  add_nonneg (Finset.sum_nonneg fun l _ => missedG_term hL y ω l) (absentG_mem _ _ _)

omit [MeasurableSingletonClass (Types G)] in
theorem covers_near (hL : 1 ≤ L) (y : {s // s ∈ S}) (ω : Draw S (len L J)) {P : Finset (Types G)}
    (cov : Covers hL (fun p => (ω p).2) P) : ∃ q ∈ P, typeDist G y.1 q ≤ missedG hL y ω := by
  have absent (l : Fin (J+1)) (h : ∀ k : Fin (4^(l:ℕ)), (ω ⟨l, k⟩).1 ≠ y) : absentG (levelG J l) y ω = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    simp [mark, h k]
  by_cases H : ∃ l : ℕ, ∃ hl : l < J+1, ∃ k : Fin (4^l), (ω ⟨⟨l, hl⟩, k⟩).1 = y
  · -- the first level with the type y
    obtain ⟨l, ⟨hl, k, hk⟩, least⟩ : ∃ l : ℕ, (∃ hl : l < J+1, ∃ k : Fin (4^l),
        (ω ⟨⟨l, hl⟩, k⟩).1 = y) ∧ ∀ i < l, ¬ ∃ hl : i < J+1, ∃ k : Fin (4^i),
        (ω ⟨⟨i, hl⟩, k⟩).1 = y :=
      ⟨Nat.find H, Nat.find_spec H, fun i h => Nat.find_min H h⟩
    have b1 : absentG (beforeG J ⟨l, hl⟩) y ω = 1 := by
      unfold beforeG
      split_ifs with h0
      · simp [absentG]
      · refine absent _ fun k' e => ?_
        exact least (l-1) (by simp only at h0; omega) ⟨by omega, k', e⟩
    set i : Grid J := ⟨⟨l, hl⟩, k⟩ with hi
    have mem : i ∈ levelG J ⟨l, hl⟩ := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have s1 := Finset.single_le_sum (f := fun i => absentG (beforeG J ⟨l, hl⟩) y ω * (mark y (ω i) * gap hL ω i))
      (fun i _ => mul_nonneg (absentG_mem _ _ _) (mul_nonneg (mark_mem _ _).1 (gap_nonneg _ _ _))) mem
    have mk : mark y (ω i) = 1 := by simp only [mark]; exact ite_eq_left hk
    have s2 := Finset.single_le_sum (f := fun l : Fin (J+1) => absentG (beforeG J l) y ω * (3*(l:ℕ)*acc J l) +
      ∑ i ∈ levelG J l, absentG (beforeG J l) y ω * (mark y (ω i) * gap hL ω i))
      (fun l _ => missedG_term hL y ω l) (Finset.mem_univ ⟨l, hl⟩)
    have s3 := absentG_mem (levelG J (Fin.last J)) y ω
    simp only [b1, mk, one_mul] at s1 s2
    obtain ⟨q, hq, hd⟩ := cov.2 i
    refine ⟨q, hq, ?_⟩
    have t1 := typeDist_triangle y.1 (seen G (len_pos hL J i) (ω i).2) q
    have t4 : typeDist G y.1 (seen G (len_pos hL J i) (ω i).2) = gap hL ω i := by
      rw [typeDist_comm, gap, show (ω i).1 = y from hk]
    unfold missedG
    simp only [hi] at hd s1 s2 t1 t4 ⊢
    linarith
  · push Not at H
    have b := absent (Fin.last J) fun k => H J (by omega) k
    obtain ⟨q, hq⟩ := cov.1
    refine ⟨q, hq, (typeDist_le_one _ _).trans ?_⟩
    unfold missedG
    rw [b]
    linarith [Finset.sum_nonneg fun l (_ : l ∈ (univ : Finset (Fin (J+1)))) => missedG_term hL y ω l]

end LostBudget
