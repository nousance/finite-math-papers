module

public import Review.SymmSharpProof.State

@[expose] public section

/-! # A recurrence for one stage of the list bound -/

noncomputable section
namespace FiniteMath.SymmWeight.Sharp
open Finset Matrix FiniteMath.SymmCount
open scoped Classical

variable {s R q r : ℕ} {a H A η C : ℝ} {u : Fin s → Bool → ℝ} {U : Board s}

def allowance (u : Fin s → Bool → ℝ) (H A C : ℝ) (q r : ℕ) (X : State s R) :=
  C * bill u H A q X * potential (total u q X) r

def Smaller (Y X : State s R) : Prop := (∀ i, Y i ⊆ X i) ∧ Y ≠ X

def Reduces (u : Fin s → Bool → ℝ) (A : ℝ) (q : ℕ) (X : State s R) : Prop :=
  ∃ i, q < dim (X i) ∧ ∃ Y ⊆ X i, dim Y ≤ q ∧ total u q X ≤ A * mass (wgt u) Y

def Shrinks (U : Board s) (u : Fin s → Bool → ℝ) (η : ℝ) (q : ℕ) (X : State s R) : Prop :=
  ∃ F : Finset (State s R), F.card ≤ 1 + s*2^s ∧
    (∀ Y ∈ F, (∀ i, Y i ⊆ X i) ∧ total u q Y ≤ η * total u q X) ∧
    ∀ z ∈ legal U X, ∃ Y ∈ F, z ∈ legal U Y

theorem potential_pos (w : ℝ) (r : ℕ) : 0 < potential w r :=
  pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

theorem potential_mono {x y : ℝ} (h : x ≤ y) (r : ℕ) : potential x r ≤ potential y r :=
  pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max le_rfl h) _

theorem potential_factor {x y f : ℝ} (h : y ≤ f*x) (lo : 1 ≤ f*x) (f0 : 0 ≤ f) :
    potential y r ≤ f^r * potential x r := by
  unfold potential
  rw [← mul_pow]
  exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
    ((max_le lo h).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) f0)) _

theorem update_sub (X : State s R) (i : Fin R) {Y : Finset (Cube s)} (h : Y ⊆ X i) :
    ∀ j, Function.update X i Y j ⊆ X j := by
  intro j
  by_cases e : j = i
  · subst j; simpa
  · rw [Function.update_of_ne e]

theorem legal_update {X : State s R} {z : Fin R → Cube s} (hz : z ∈ legal U X)
    (i : Fin R) {Y : Finset (Cube s)} (hy : z i ∈ Y) : z ∈ legal U (Function.update X i Y) := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_filter.1 hz
  refine mem_filter.2 ⟨h₁, fun j => ?_, h₃⟩
  by_cases e : j = i
  · subst j; simpa
  · rw [Function.update_of_ne e]; exact h₂ _

variable (hu : IsGrid a u) (H1 : 1 ≤ H) (A1 : 1 ≤ A) (C0 : 0 ≤ C)
include hu H1 A1 C0

/-- Low total mass. Split one active position into singletons, retaining
the exact weight of each singleton in the next state. -/
theorem finish_one {X : State s R} (i : Fin R) (hi : q < dim (X i))
    (low : total u q X ≤ H*A)
    (ih : ∀ Y, Smaller Y X → count U u Y ≤ allowance u H A C q r Y) :
    count U u X ≤ allowance u H A C q r X := by
  let F := fun x => Function.update X i {x}
  have cov : ∀ z ∈ legal U X, ∃ x ∈ X i, z ∈ legal U (F x) := fun z hz =>
    ⟨z i, (mem_filter.1 hz).2.1 i, legal_update hz i (mem_singleton_self _)⟩
  let B := ∏ k ∈ univ.erase i, price u H A q (X k)
  have b0 : 0 ≤ B := prod_nonneg (fun k _ => price_nonneg hu H1 A1 _ _)
  have each : ∀ x ∈ X i, count U u (F x) ≤
      C * (wgt u x * B) * potential (total u q X) r := by
    intro x hx
    have sub := update_sub X i (singleton_subset_iff.mpr hx)
    have ne : F x ≠ X := by
      intro eq
      have h : {x} = X i := by simpa [F] using congrFun eq i
      rw [← h, dim_singleton] at hi; omega
    refine (ih _ ⟨sub, ne⟩).trans ?_
    have eq : bill u H A q (F x) = wgt u x * B := by
      rw [show F x = Function.update X i {x} from rfl, bill_update]
      simp [price, ticket, dim_singleton, mass, B]
    unfold allowance
    rw [eq]
    exact mul_le_mul_of_nonneg_left (potential_mono (total_mono hu sub) r)
      (mul_nonneg C0 (mul_nonneg (hu.wgt_nonneg _) b0))
  refine (sum_cover _ _ (fun x => legal U (F x)) _ (wt_nonneg hu) cov).trans ((sum_le_sum each).trans ?_)
  rw [← sum_mul, ← mul_sum, ← sum_mul, allowance, bill, ← mul_prod_erase _ _ (mem_univ i), price_high hi]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((total_single hu X i hi).trans low) b0) C0) (potential_pos _ _).le

omit H1 A1 C0 in
theorem discard_mass (X : State s R) (i : Fin R) (hi : q < dim (X i))
    {Y : Finset (Cube s)} (sub : Y ⊆ X i) :
    total u q (Function.update X i (X i \ Y)) + mass (wgt u) Y ≤ total u q X := by
  unfold total
  rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ i)]
  rw [add_right_comm]
  refine add_le_add ?_ (le_of_eq (sum_congr rfl fun j hj => ?_))
  · rw [show active q (X i) = X i from ite_eq_left hi]
    refine le_trans (add_le_add_left (mass_mono hu.wgt_nonneg (active_sub _ _)) _) ?_
    exact (sum_sdiff sub).le
  · rw [Function.update_of_ne (mem_erase.1 hj).1]

omit A1 in
/-- A large subset of smaller dimension either takes this position out
of the active set, or is removed at a proportional gain in potential. -/
theorem reduce_one {X : State s R} (r1 : 1 ≤ r) (a2 : 2 ≤ A)
    (large : H*A < total u q X) (reduce : Reduces u A q X)
    (ih : ∀ Y, Smaller Y X → count U u Y ≤ allowance u H A C q r Y) :
    count U u X ≤ allowance u H A C q r X := by
  obtain ⟨i,hi,Y,sub,small,big⟩ := reduce
  have A1 : 1 ≤ A := by linarith
  have a0 : 0 < A := by linarith
  have aW : A < total u q X := (le_mul_of_one_le_left a0.le H1).trans_lt large
  have Y0 : 0 < mass (wgt u) Y := pos_of_mul_pos_right ((a0.trans aW).trans_le big) a0.le
  have f1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ A1
  have f0 : 0 ≤ 1-A⁻¹ := by linarith
  have pay : A⁻¹ * total u q X ≤ mass (wgt u) Y := (inv_mul_le_iff₀ a0).2 big
  let yes := Function.update X i Y
  let no := Function.update X i (X i \ Y)
  have subY : ∀ k, yes k ⊆ X k := update_sub _ _ sub
  have subN : ∀ k, no k ⊆ X k := update_sub _ _ sdiff_subset
  have drop : total u q no + mass (wgt u) Y ≤ total u q X := discard_mass hu X i hi sub
  have accept : count U u yes ≤ A⁻¹ * allowance u H A C q r X := by
    have ne : yes ≠ X := by
      intro eq
      have e : Y = X i := by simpa [yes] using congrFun eq i
      rw [e] at small; omega
    refine (ih _ ⟨subY,ne⟩).trans ?_
    have d := mul_le_mul (mul_le_mul_of_nonneg_left (bill_drop hu H1 A1 X i hi Y small) C0)
      (potential_mono (total_mono hu (q := q) subY) r) (potential_pos _ _).le
      (mul_nonneg C0 (mul_nonneg (by positivity) (bill_nonneg hu H1 A1 _ _)))
    refine d.trans (le_of_eq ?_)
    unfold allowance; ring
  have reject : count U u no ≤ (1-A⁻¹) * allowance u H A C q r X := by
    have ne : no ≠ X := by intro eq; rw [eq] at drop; linarith
    have lo : 1 ≤ (1-A⁻¹)*total u q X := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left aW.le f0)
      rw [sub_mul, inv_mul_cancel₀ a0.ne']; linarith
    have p := potential_factor (r := r) (show total u q no ≤ (1-A⁻¹)*total u q X by linarith) lo f0
    have p' : (1-A⁻¹)^r ≤ 1-A⁻¹ := pow_le_of_le_one f0 (by linarith [inv_pos.mpr a0]) (by omega)
    refine (ih _ ⟨subN,ne⟩).trans ?_
    have d := mul_le_mul (mul_le_mul_of_nonneg_left (bill_mono hu H1 A1 (q := q) subN) C0)
      (p.trans (mul_le_mul_of_nonneg_right p' (potential_pos _ _).le))
      (potential_pos _ _).le (mul_nonneg C0 (bill_nonneg hu H1 A1 _ _))
    refine d.trans (le_of_eq ?_)
    unfold allowance; ring
  have cov : legal U X ⊆ legal U yes ∪ legal U no := by
    intro z hz
    by_cases h : z i ∈ Y
    · exact mem_union_left _ (legal_update hz i h)
    · exact mem_union_right _ (legal_update hz i (mem_sdiff.2 ⟨(mem_filter.1 hz).2.1 i,h⟩))
  have d : count U u X ≤ count U u yes + count U u no :=
    (mass_mono (wt_nonneg hu) cov).trans ((le_add_of_nonneg_right
      (mass_nonneg (wt_nonneg hu) (legal U yes ∩ legal U no))).trans sum_union_inter.le)
  exact d.trans ((add_le_add accept reject).trans (le_of_eq (by ring)))

omit A1 in
/-- A sparse table permits a small cover in which total active mass
shrinks by the factor η in every branch. -/
theorem shrink_one {X : State s R} (a2 : 2 ≤ A) (η0 : 0 < η) (η1 : η < 1)
    (ea : 1 ≤ η*A) (cost : (1 + (s:ℝ)*2^s)*η^r ≤ 1)
    (large : H*A < total u q X) (shrink : Shrinks U u η q X)
    (ih : ∀ Y, Smaller Y X → count U u Y ≤ allowance u H A C q r Y) :
    count U u X ≤ allowance u H A C q r X := by
  have A1 : 1 ≤ A := by linarith
  have aW : A < total u q X := (le_mul_of_one_le_left (by linarith) H1).trans_lt large
  have lo := ea.trans (mul_le_mul_of_nonneg_left aW.le η0.le)
  obtain ⟨F, card, hF, cov⟩ := shrink
  have each : ∀ Y ∈ F, count U u Y ≤ η^r * allowance u H A C q r X := by
    intro Y hY
    obtain ⟨sub,drop⟩ := hF Y hY
    have ne : Y ≠ X := by
      intro eq; rw [eq] at drop
      exact (not_lt.2 drop) (mul_lt_of_lt_one_left (by linarith) η1)
    refine (ih _ ⟨sub,ne⟩).trans ?_
    have d := mul_le_mul (mul_le_mul_of_nonneg_left (bill_mono hu H1 A1 (q := q) sub) C0)
      (potential_factor (r := r) drop lo η0.le) (potential_pos _ _).le
      (mul_nonneg C0 (bill_nonneg hu H1 A1 _ _))
    refine d.trans (le_of_eq ?_)
    unfold allowance; ring
  refine (sum_cover _ _ (legal U) _ (wt_nonneg hu) cov).trans ((sum_le_sum each).trans ?_)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  have card' : (F.card:ℝ) ≤ 1 + (s:ℝ)*2^s := by exact_mod_cast card
  exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg C0 (bill_nonneg hu H1 A1 _ _))
    (potential_pos _ _).le) ((mul_le_mul_of_nonneg_right card' (by positivity)).trans cost)

omit A1 in
/-- Induction over the sum of the candidate set sizes, conditional on
a dichotomy for a large active set and the next stage's estimate. -/
theorem stage_bound (r1 : 1 ≤ r) (a2 : 2 ≤ A) (η0 : 0 < η) (η1 : η < 1)
    (ea : 1 ≤ η*A) (cost : (1 + (s:ℝ)*2^s)*η^r ≤ 1)
    (next : ∀ X : State s R, (∀ i, dim (X i) ≤ q) →
      count U u X ≤ C * ∏ i, ticket u H (X i))
    (split : ∀ X : State s R, (∀ i, dim (X i) ≤ 2*q+1) →
      H*A < total u q X → Reduces u A q X ∨ Shrinks U u η q X)
    (X : State s R) (dimX : ∀ i, dim (X i) ≤ 2*q+1) :
    count U u X ≤ allowance u H A C q r X := by
  have A1 : 1 ≤ A := by linarith
  suffices ∀ N : ℕ, ∀ Y : State s R, (∑ i, (Y i).card) < N → (∀ i, dim (Y i) ≤ 2*q+1) →
      count U u Y ≤ allowance u H A C q r Y from this _ _ (Nat.lt_succ_self _) dimX
  intro N
  induction N with
  | zero => intro Y hY; omega
  | succ n ih =>
    intro Y hY hD
    have recur : ∀ Z, Smaller Z Y → count U u Z ≤ allowance u H A C q r Z := by
      intro Z hZ
      have sz := size_lt hZ.1 hZ.2
      exact ih Z (by omega) fun i => (dim_le (hZ.1 i)).trans (hD i)
    by_cases h : ∀ i, dim (Y i) ≤ q
    · have eq : bill u H A q Y = ∏ i, ticket u H (Y i) := by
        refine prod_congr rfl fun i _ => ?_
        rw [price, ite_eq_right (not_lt.2 (h i)), mul_one]
      have l : 1 ≤ potential (total u q Y) r := one_le_pow₀ (le_max_left _ _)
      refine (next Y h).trans ?_
      unfold allowance
      rw [← eq]
      exact le_mul_of_one_le_right (mul_nonneg C0 (bill_nonneg hu H1 A1 _ _)) l
    push Not at h
    obtain ⟨i,hi⟩ := h
    rcases le_or_gt (total u q Y) (H*A) with low | high
    · exact finish_one hu H1 A1 C0 i hi low recur
    rcases split Y hD high with red | shr
    · exact reduce_one hu H1 C0 r1 a2 high red recur
    · exact shrink_one hu H1 C0 a2 η0 η1 ea cost high shr recur

end FiniteMath.SymmWeight.Sharp
