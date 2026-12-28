module

public import Review.MarginTailProof.Energy

@[expose] public section

/-! # Adaptive tests on independent columns -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {A B : Type} [Fintype A] [Fintype B] {β : ℝ}

abbrev Bits (l : ℕ) := Fin l → Bool

lemma independent_prod (w : B → ℝ) (A : Type) [Fintype A] [DecidableEq A] :
    ∑ y : A → B, ∏ i, w (y i) = (∑ b, w b) ^ Fintype.card A := by
  rw [← Fintype.prod_sum (κ := fun _ : A => B) (fun _ => w), prod_const, card_univ]

def trial (p : ℝ) (P : Finset (Fin n)) (next : (P → Bits l) → Finset (Bits l))
    (Z : Fin n → Bits l) :=
  (∏ i : P, bt p (Z i)) *
    ∏ i : {i // i ∉ P}, if Z i ∈ next (fun j => Z j) then bt p (Z i) else 0

lemma trial_nonneg (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (P : Finset (Fin n)) (next : (P → Bits l) → Finset (Bits l)) (Z : Fin n → Bits l) :
    0 ≤ trial p P next Z := by
  apply mul_nonneg (prod_nonneg fun _ _ => nonneg_bt hη p1 p2 _)
  apply prod_nonneg
  intro i _
  split_ifs
  · exact nonneg_bt hη p1 p2 _
  · exact le_rfl

lemma trial_sum (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (P : Finset (Fin n)) (size : #P ≤ l+1)
    (next : (P → Bits l) → Finset (Bits l))
    (small : ∀ x, prob p (next x) ≤ β) (β0 : 0 ≤ β) (β1 : β ≤ 1) :
    ∑ Z, trial p P next Z ≤ β^(n-(l+1)) := by
  let D := {i // i ∉ P}
  let f (x : P → Bits l) (y : D → Bits l) :=
    (∏ i, bt p (x i)) * ∏ i, if y i ∈ next x then bt p (y i) else 0
  have eq : ∑ Z, trial p P next Z = ∑ x, ∑ y, f x y := by
    rw [← Fintype.sum_prod_type' f]
    exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ P) (fun _ => Bits l)) _ _ fun Z => rfl
  have total : ∑ x : P → Bits l, ∏ i, bt p (x i) = 1 := by
    have z : ∑ b : Bits l, bt p b = 1 := by
      convert bt_sum (J := Fin l) p using 1
      congr 1
      ext; simp
    rw [independent_prod, z, one_pow]
  have sz : Fintype.card D = n - #P := by
    unfold D
    rw [Fintype.card_subtype_compl (· ∈ P), Fintype.card_fin, Fintype.card_coe]
  rw [eq]
  conv_rhs => rw [← one_mul (β ^ _), ← total, sum_mul]
  apply sum_le_sum
  intro x _
  unfold f
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => nonneg_bt hη p1 p2 _)
  let w := fun y => if y ∈ next x then bt p y else 0
  have w0 : ∀ y, 0 ≤ w y := fun y => by
    unfold w
    split_ifs
    · exact nonneg_bt hη p1 p2 _
    · exact le_rfl
  have w1 : ∑ y, w y ≤ β := by
    simp only [w, sum_ite_mem, univ_inter]
    exact small x
  rw [independent_prod w D, sz]
  exact (pow_le_pow_left₀ (sum_nonneg fun y _ => w0 y) w1 _).trans
    (pow_le_pow_of_le_one β0 β1 (by omega))

def drawn (n d l : ℕ) (test : (Fin l → Word n) → Prop) : Finset (Fin l → Word n) :=
  {X : Fin l → Word n | (∀ i, (∑ j, (X i j).toNat) = d) ∧ test X}

lemma trial_exact (p : ℝ) (P : Finset (Fin n)) (next : (P → Bits l) → Finset (Bits l))
    (X : Fin l → Word n) (weight : ∀ i, (∑ j, (X i j).toNat) = d)
    (yes : ∀ j, col X j ∈ next (fun i => col X i)) :
    trial p P next (col X) = MarginLower.rowWeight p n d ^ l := by
  unfold trial
  simp only [ite_eq_left (yes _)]
  have eq := Fintype.prod_subtype_mul_prod_subtype (· ∈ P) (fun j => bt p (col X j))
  rw [show Subtype.fintype (· ∈ P) = Finset.Subtype.fintype P from Subsingleton.elim _ _] at eq
  rw [eq]
  unfold bt col
  rw [prod_comm]
  simp only [row_bits p (fun j => X _ j),weight, prod_const, card_univ, Fintype.card_fin]


/-- A test is determined by a label and a subset of at most l+1 columns.
Every remaining column then has conditional probability at most β of passing. -/
lemma adaptive_bound (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (test : (Fin l → Word n) → Prop) (d : ℕ) (P : A → Finset (Fin n))
    (size : ∀ a, #(P a) ≤ l+1)
    (next : ∀ a, (P a → Bits l) → Finset (Bits l))
    (small : ∀ a x, prob p (next a x) ≤ β) (β0 : 0 ≤ β) (β1 : β ≤ 1)
    (cover : ∀ X, test X → ∃ a, ∀ j, col X j ∈ next a (fun i => col X i)) :
    (#(drawn n d l test) : ℝ) * MarginLower.rowWeight p n d ^ l ≤
        Fintype.card A * β^(n-(l+1)) := by
  let g := fun a => trial p (P a) (next a)
  have pos (a) (Z) : 0 ≤ g a Z := trial_nonneg hη p1 p2 _ _ _
  rw [← nsmul_eq_mul, ← sum_const]
  calc _ ≤ ∑ X ∈ drawn n d l test, ∑ a, g a (col X) := by
          apply sum_le_sum
          intro X hx
          obtain ⟨-, w, ok⟩ := mem_filter.1 hx
          obtain ⟨a,yes⟩ := cover X ok
          rw [← trial_exact p (P a) (next a) X w yes]
          exact single_le_sum (f := fun a => g a (col X)) (fun a _ => pos a _) (mem_univ a)
    _ ≤ ∑ X : Fin l → Word n, ∑ a, g a (col X) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun X _ _ =>
            sum_nonneg fun a _ => pos a _
    _ = ∑ a, ∑ Z, g a Z := by
          rw [sum_comm]
          exact sum_congr rfl fun a _ =>
            Fintype.sum_equiv (Equiv.piComm fun (_ : Fin l) (_ : Fin n) => Bool) _ _ fun X => rfl
    _ ≤ _ := by
          have h := sum_le_sum (s := univ) fun a _ =>
            trial_sum hη p1 p2 (P a) (size a) (next a) (small a) β0 β1
          rw [sum_const, card_univ, nsmul_eq_mul] at h
          exact h

end MarginPoly.Tail
