module

public import Review.LostBudgetProof.Single
public import Review.LostBudgetProof.Series

@[expose] public section

/-!
# Two types with all labels kept: the estimator and its error for given data
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- The groups: one long group, single trials, and 3^l groups at level l. -/
abbrev Idx (J : ℕ) : Type := Unit ⊕ (Fin (4^J) ⊕ (Σ l : Fin (J+1), Fin (3^(l:ℕ))))

def sizes (J : ℕ) : Idx J → ℕ
  | .inl _ => 4^J
  | .inr (.inl _) => 1
  | .inr (.inr p) => 4^(J-p.1)

theorem sizes_pos (J : ℕ) (i : Idx J) : 1 ≤ sizes J i := by
  rcases i with _ | _ | p
  · exact Nat.one_le_pow _ _ (by norm_num)
  · exact le_rfl
  · exact Nat.one_le_pow _ _ (by norm_num)

theorem sizes_sum (J : ℕ) : ∑ i, sizes J i ≤ 6*4^J := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [sizes, Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_fin, smul_eq_mul,
    one_mul, mul_one]
  have := budget J
  omega

/-- Accuracy of the groups at level l. -/
def acc (J l : ℕ) : ℝ := 2^l/2^J

theorem acc_pos (J l : ℕ) : 0 < acc J l := by unfold acc; positivity

theorem acc_size {J l : ℕ} (h : l ≤ J) : 1/√((4^(J-l) : ℕ):ℝ) = acc J l := by
  have e : √((4^(J-l) : ℕ):ℝ) = 2^(J-l) := by
    push_cast
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    exact Real.sqrt_sq (by positivity)
  rw [e, acc, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  congr 1; omega

/-- What the data show: the first proportions, the mean, and an estimate of the distance. -/
def first {J : ℕ} (d : ∀ i, Quotient (reportSetoid G (sizes J i))) : Types G :=
  seen G (sizes_pos J (.inl ())) (d (.inl ()))
def middle {J : ℕ} (d : ∀ i, Quotient (reportSetoid G (sizes J i))) (s : ι) : ℝ :=
  (∑ j : Fin (4^J), (vec G (seen G (sizes_pos J (.inr (.inl j))) (d (.inr (.inl j))))).1 s) / (4^J : ℕ)
def reach {J : ℕ} (d : ∀ i, Quotient (reportSetoid G (sizes J i))) : ℝ :=
  ⨆ p : (Σ l : Fin (J+1), Fin (3^(l:ℕ))),
    max 0 (typeDist G (seen G (sizes_pos J (.inr (.inr p))) (d (.inr (.inr p)))) (first d) -
      3*(p.1:ℕ)*acc J p.1)

/-- How badly the pair of the first proportions and y, with weight t at y, matches the data. -/
def score {J : ℕ} (d : ∀ i, Quotient (reportSetoid G (sizes J i))) (y : Types G) (t : ℝ) : ℝ :=
  ‖(vec G (first d)).1 + t • ((vec G y).1 - (vec G (first d)).1) - middle d‖ +
    t * |typeDist G y (first d) - reach d|

theorem score_min [Nonempty (Types G)] {J : ℕ} (d : ∀ i, Quotient (reportSetoid G (sizes J i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : Types G) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ ∀ (y' : Types G) (t' : ℝ), 0 ≤ t' → t' ≤ 1 →
      score d y t ≤ score d y' t' + ε := by
  let F (p : Types G × Set.Icc (0:ℝ) 1) : ℝ := score d p.1 p.2
  have F0 (p) : 0 ≤ F p := add_nonneg (norm_nonneg _) (mul_nonneg p.2.2.1 (abs_nonneg _))
  have ne : Nonempty (Types G × Set.Icc (0:ℝ) 1) := ⟨⟨Classical.arbitrary _, ⟨0, by norm_num⟩⟩⟩
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf F) hε)
  refine ⟨p.1, p.2, p.2.2.1, p.2.2.2, fun y' t' h0 h1 => ?_⟩
  have := ciInf_le (f := F) ⟨0, by rintro _ ⟨p, rfl⟩; exact F0 p⟩ (y', ⟨t', h0, h1⟩)
  change F p ≤ F (y', ⟨t', h0, h1⟩) + ε
  linarith

theorem pair_real [MeasurableSingletonClass (Types G)] {x y : Types G} (ne : y ≠ x) {w : ℝ} (w0 : 0 ≤ w)
    (w1 : w ≤ 1) : (pair x y w).real {x} = 1-w ∧ (pair x y w).real {y} = w := by
  constructor
  · rw [Measure.real, pair]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [ne, w1]
  · rw [Measure.real, pair]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [ne.symm, w0]

/-- A law on at most two types, seen from one of them. -/
theorem two_atoms [MeasurableSingletonClass (Types G)] {μ : Measure (Types G)} [IsProbabilityMeasure μ]
    {S : Finset (Types G)} (cS : S.card ≤ 2) (hμ : ∀ᵐ x ∂μ, x ∈ S) {x : Types G} (hx : x ∈ S) :
    ∃ y ∈ S, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ μ = pair x y w ∧ (∀ p ∈ S, p = x ∨ p = y) ∧
      (y = x → w = 0) ∧ (y ≠ x → w = μ.real {y}) ∧
      ∀ f : Types G → ℝ, ∑ s ∈ S, μ.real {s} * f s = (1-w) * f x + w * f y := by
  have tot : ∑ s ∈ S, μ.real {s} = 1 := by
    have := LostPrinciple.integral_atoms hμ 1
    simpa using this.symm
  by_cases h : ∃ y ∈ S, y ≠ x
  · obtain ⟨y, hy, ne⟩ := h
    have e : S = {x, y} := by
      refine (Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_).symm
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hx
        · rw [Finset.mem_singleton.mp ha]; exact hy
      · rw [Finset.card_pair ne.symm]; exact cS
    rw [e, Finset.sum_pair ne.symm] at tot
    have w0 : 0 ≤ μ.real {y} := measureReal_nonneg
    have w1 : μ.real {y} ≤ 1 := by have : 0 ≤ μ.real {x} := measureReal_nonneg; linarith
    have := pair_prob x y w0 w1
    obtain ⟨r1, r2⟩ := pair_real ne w0 w1
    refine ⟨y, hy, μ.real {y}, w0, w1, ?_, fun p hp => by rw [e] at hp; simpa using hp,
      fun k => absurd k ne, fun _ => rfl, fun f => by
        rw [e, Finset.sum_pair ne.symm, show μ.real {x} = 1 - μ.real {y} by linarith]⟩
    refine LostPrinciple.eq_of_atoms hμ (Z := S) ?_ fun a ha => ?_
    · rw [ae_iff]
      change pair x y _ ((S : Set (Types G))ᶜ) = 0
      simp only [pair, add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ (Finset.measurableSet S).compl,
        Measure.dirac_apply' _ (Finset.measurableSet S).compl]
      simp [hx, hy]
    · rw [e] at ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rw [r1]; linarith
      · rw [Finset.mem_singleton.mp ha, r2]
  · push Not at h
    have e : S = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, h⟩
    refine ⟨x, hx, 0, le_rfl, zero_le_one, ?_, fun p hp => .inl (h p hp), fun _ => rfl,
      fun k => absurd rfl k, fun f => by
        rw [e, Finset.sum_singleton] at tot ⊢
        rw [tot]; ring⟩
    have := pair_prob x x (le_refl (0:ℝ)) zero_le_one
    have px : pair x x 0 = Measure.dirac x := by simp [pair]
    rw [px]
    refine LostPrinciple.eq_of_atoms hμ (Z := S) ?_ fun a ha => ?_
    · exact (ae_dirac_iff (p := fun a => a ∈ S) (Finset.measurableSet S)).mpr hx
    · rw [e, Finset.sum_singleton] at tot
      rw [e, Finset.mem_singleton] at ha
      subst ha
      rw [tot, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp

variable {S : Finset (Types G)} {J : ℕ}

/-- Distance of the observed proportions of group i from its type. -/
def off (ω : Draw S (sizes J)) (i : Idx J) : ℝ :=
  typeDist G (seen G (sizes_pos J i) (ω i).2) (ω i).1.1

theorem off_nonneg (ω : Draw S (sizes J)) (i : Idx J) : 0 ≤ off ω i := typeDist_nonneg _ _

/-- The groups of level l. -/
def level (J : ℕ) (l : Fin (J+1)) : Finset (Idx J) :=
  univ.image fun k : Fin (3^(l:ℕ)) => .inr (.inr ⟨l, k⟩)

/-- No group of a set has type y. -/
def none (A : Finset (Idx J)) (y : {s // s ∈ S}) (ω : Draw S (sizes J)) : ℝ :=
  ∏ i ∈ A, (1 - mark y (ω i))

/-- The groups of the level before l. -/
def before (J : ℕ) (l : Fin (J+1)) : Finset (Idx J) :=
  if h : (l:ℕ) = 0 then ∅ else level J ⟨l-1, by omega⟩

/-- Bound for how much the distance to y is underestimated. -/
def missed (y : {s // s ∈ S}) (ω : Draw S (sizes J)) : ℝ :=
  ∑ l : Fin (J+1), (none (before J l) y ω * (3*(l:ℕ)*acc J l) +
    ∑ i ∈ level J l, none (before J l) y ω * (mark y (ω i) * off ω i)) + none (level J (Fin.last J)) y ω

/-- Bound for how much the distance is overestimated. -/
def extra (ω : Draw S (sizes J)) : ℝ :=
  ∑ p : (Σ l : Fin (J+1), Fin (3^(l:ℕ))), max 0 (off ω (.inr (.inr p)) - 3*(p.1:ℕ)*acc J p.1)

theorem mark_mem {A B : Type*} (y : A) (x : A × B) : 0 ≤ mark y x ∧ mark y x ≤ 1 := by
  unfold mark; split_ifs <;> norm_num

theorem none_mem (A : Finset (Idx J)) (y : {s // s ∈ S}) (ω : Draw S (sizes J)) :
    0 ≤ none A y ω ∧ none A y ω ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => by linarith [(mark_mem y (ω i)).2],
    Finset.prod_le_one₀ (fun i _ => by linarith [(mark_mem y (ω i)).2])
      fun i _ => by linarith [(mark_mem y (ω i)).1]⟩

theorem missed_nonneg (y : {s // s ∈ S}) (ω : Draw S (sizes J)) : 0 ≤ missed y ω := by
  refine add_nonneg (Finset.sum_nonneg fun l _ => add_nonneg ?_ (Finset.sum_nonneg fun i _ => ?_)) (none_mem _ _ _).1
  · exact mul_nonneg (none_mem _ _ _).1 (mul_nonneg (by positivity) (acc_pos _ _).le)
  · exact mul_nonneg (none_mem _ _ _).1 (mul_nonneg (mark_mem _ _).1 (off_nonneg _ _))

theorem extra_nonneg (ω : Draw S (sizes J)) : 0 ≤ extra ω :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem reach_over (ω : Draw S (sizes J)) {x y : Types G} (hx : (ω (.inl ())).1.1 = x)
    (all : ∀ p ∈ S, p = x ∨ p = y) :
    reach (fun i => (ω i).2) ≤ typeDist G y x + off ω (.inl ()) + extra ω := by
  have ne : Nonempty (Σ l : Fin (J+1), Fin (3^(l:ℕ))) := ⟨⟨0, ⟨0, by simp⟩⟩⟩
  have e0 := extra_nonneg ω
  refine ciSup_le fun p => max_le (add_nonneg (add_nonneg (typeDist_nonneg _ _) (off_nonneg _ _)) e0) ?_
  have one := Finset.single_le_sum (f := fun p : (Σ l : Fin (J+1), Fin (3^(l:ℕ))) =>
    max 0 (off ω (.inr (.inr p)) - 3*(p.1:ℕ)*acc J p.1)) (fun _ _ => le_max_left _ _) (Finset.mem_univ p)
  have m := (le_max_right 0 (off ω (.inr (.inr p)) - 3*(p.1:ℕ)*acc J p.1)).trans one
  have t1 := typeDist_triangle (seen G (sizes_pos J (.inr (.inr p))) (ω (.inr (.inr p))).2)
    (ω (.inr (.inr p))).1.1 (first fun i => (ω i).2)
  have t2 := typeDist_triangle (ω (.inr (.inr p))).1.1 x (first fun i => (ω i).2)
  have t3 : typeDist G (ω (.inr (.inr p))).1.1 x ≤ typeDist G y x := by
    rcases all _ (ω (.inr (.inr p))).1.2 with k | k
    · rw [k, typeDist_self]; exact typeDist_nonneg _ _
    · rw [k]
  have t4 : typeDist G x (first fun i => (ω i).2) = off ω (.inl ()) := by
    rw [typeDist_comm, off, hx]; rfl
  change off ω (.inr (.inr p)) - 3*(p.1:ℕ)*acc J p.1 ≤ extra ω at m
  change _ ≤ off ω (.inr (.inr p)) + _ at t1
  linarith

theorem reach_under (ω : Draw S (sizes J)) {x : Types G} (y : {s // s ∈ S}) (hx : (ω (.inl ())).1.1 = x) :
    typeDist G y.1 x ≤ reach (fun i => (ω i).2) + off ω (.inl ()) + missed y ω := by
  have R0 : 0 ≤ reach (fun i => (ω i).2) := Real.iSup_nonneg fun _ => le_max_left _ _
  have nn (l : Fin (J+1)) : 0 ≤ none (before J l) y ω * (3*(l:ℕ)*acc J l) +
      ∑ i ∈ level J l, none (before J l) y ω * (mark y (ω i) * off ω i) :=
    add_nonneg (mul_nonneg (none_mem _ _ _).1 (mul_nonneg (by positivity) (acc_pos _ _).le))
      (Finset.sum_nonneg fun i _ =>
        mul_nonneg (none_mem _ _ _).1 (mul_nonneg (mark_mem _ _).1 (off_nonneg _ _)))
  have absent (l : Fin (J+1)) (h : ∀ k : Fin (3^(l:ℕ)), (ω (.inr (.inr ⟨l, k⟩))).1 ≠ y) :
      none (level J l) y ω = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    simp [mark, h k]
  by_cases H : ∃ l : ℕ, ∃ hl : l < J+1, ∃ k : Fin (3^l), (ω (.inr (.inr ⟨⟨l, hl⟩, k⟩))).1 = y
  · -- the first level with the type y
    obtain ⟨l, ⟨hl, k, hk⟩, least⟩ : ∃ l : ℕ, (∃ hl : l < J+1, ∃ k : Fin (3^l),
        (ω (.inr (.inr ⟨⟨l, hl⟩, k⟩))).1 = y) ∧ ∀ i < l, ¬ ∃ hl : i < J+1, ∃ k : Fin (3^i),
        (ω (.inr (.inr ⟨⟨i, hl⟩, k⟩))).1 = y :=
      ⟨Nat.find H, Nat.find_spec H, fun i h => Nat.find_min H h⟩
    have b1 : none (before J ⟨l, hl⟩) y ω = 1 := by
      unfold before
      split_ifs with h0
      · simp [none]
      · refine absent _ fun k' e => ?_
        exact least (l-1) (by simp only at h0; omega) ⟨by omega, k', e⟩
    set i : Idx J := .inr (.inr ⟨⟨l, hl⟩, k⟩) with hi
    have mem : i ∈ level J ⟨l, hl⟩ := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have s1 := Finset.single_le_sum (f := fun i => none (before J ⟨l, hl⟩) y ω * (mark y (ω i) * off ω i))
      (fun i _ => mul_nonneg (none_mem _ _ _).1 (mul_nonneg (mark_mem _ _).1 (off_nonneg _ _))) mem
    have mk : mark y (ω i) = 1 := by simp only [mark]; exact ite_eq_left hk
    have s2 := Finset.single_le_sum (f := fun l : Fin (J+1) => none (before J l) y ω * (3*(l:ℕ)*acc J l) +
      ∑ i ∈ level J l, none (before J l) y ω * (mark y (ω i) * off ω i)) (fun l _ => nn l)
      (Finset.mem_univ ⟨l, hl⟩)
    have s3 := (none_mem (level J (Fin.last J)) y ω).1
    simp only [b1, mk, one_mul] at s1 s2
    have r := (le_max_right 0 _).trans (LostSample.le_sup (fun p : (Σ l : Fin (J+1), Fin (3^(l:ℕ))) =>
      max 0 (typeDist G (seen G (sizes_pos J (.inr (.inr p))) (ω (.inr (.inr p))).2) (first fun i => (ω i).2) -
        3*(p.1:ℕ)*acc J p.1)) ⟨⟨l, hl⟩, k⟩)
    change _ ≤ reach (fun i => (ω i).2) at r
    have t1 := typeDist_triangle y.1 (seen G (sizes_pos J i) (ω i).2) x
    have t2 := typeDist_triangle (seen G (sizes_pos J i) (ω i).2) (first fun i => (ω i).2) x
    have t3 : typeDist G (first fun i => (ω i).2) x = off ω (.inl ()) := by rw [off, hx]; rfl
    have t4 : typeDist G y.1 (seen G (sizes_pos J i) (ω i).2) = off ω i := by
      rw [typeDist_comm, off, show (ω i).1 = y from hk]
    unfold missed
    simp only at r s2
    linarith
  · push Not at H
    have b := absent (Fin.last J) fun k => H J (by omega) k
    have := typeDist_le_one y.1 x
    have s := Finset.sum_nonneg fun l (_ : l ∈ (univ : Finset (Fin (J+1)))) => nn l
    have := off_nonneg ω (.inl ())
    unfold missed
    rw [b]
    linarith

end LostBudget
