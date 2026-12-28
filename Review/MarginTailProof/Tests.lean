module

public import Review.MarginTailProof.Columns

@[expose] public section

/-! # The three column tests

For short dependencies the label records a set of observed patterns. For modular
relations the label is the whole vector of coefficients and the common target.
For a long rational dependence, record the positions of a spanning set of columns
and the bits of the dependent word. Any matching rule gives the same outputs on
all observed columns. The estimate for the unused positions applies to each
fixed label, so choosing positions after seeing the data introduces no bias. -/

noncomputable section
namespace MarginPoly.Tail
open Finset MarginGood MarginGain
open scoped Classical

variable {n d h k m c J l Q : ℕ} {η p : ℝ}

variable {T : ℕ}

def Cheap (p : ℝ) (Q d : ℕ) (test : (Fin l → Word n) → Prop) : Prop :=
  (#(drawn n d l test) : ℝ) * MarginLower.rowWeight p n d ^ l ≤
    (4 : ℝ)^n * Q^(l+1) * (4 / Q)^(n-(l+1))

lemma cheap_of_adaptive {A : Type} [Fintype A] (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (test : (Fin l → Word n) → Prop) (d : ℕ) (q4 : 4 ≤ Q)
    (sz : Fintype.card A ≤ 4^n * Q^(l+1))
    (P : A → Finset (Fin n)) (size : ∀ a, #(P a) ≤ l+1)
    (next : ∀ a, (P a → Bits l) → Finset (Bits l))
    (small : ∀ a x, prob p (next a x) ≤ 4/Q)
    (cover : ∀ X, test X → ∃ a, ∀ j, col X j ∈ next a (fun i => col X i)) :
    Cheap p Q d test := by
  have q : (4:ℝ) ≤ Q := by exact_mod_cast q4
  have q0 : (0:ℝ) < Q := by linarith
  exact (adaptive_bound hη p1 p2 test d P size next small (by positivity)
    ((div_le_one q0).2 q) cover).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by positivity))

lemma small_cheap (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (d : ℕ) (q4 : 4 ≤ Q) (big : 2^l ≤ n)
    (tiny : (1-η^2)^T ≤ 4 / Q) :
    Cheap p Q d (fun X : Fin l → Word n => prob p (patterns X) ≤ (1-η^2)^T) := by
  let A := {S : Finset (Bits l) // prob p S ≤ (1-η^2)^T}
  have sz : Fintype.card A ≤ 4^n * Q^(l+1) := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_finset, Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    refine le_trans ?_ (Nat.le_mul_of_pos_right (4^n) (pow_pos (by omega : 0 < Q) (l+1)))
    gcongr <;> norm_num
  apply cheap_of_adaptive hη p1 p2 _ d q4 sz (fun _ => ∅) (fun _ => by simp)
    (fun a _ => a.1) (fun a _ => a.2.trans tiny)
  exact fun X h => ⟨⟨patterns X,h⟩, fun j => mem_image_of_mem _ (mem_univ j)⟩

lemma modular_cheap (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (n d l : ℕ) (q4 : 4 ≤ Q) (big : Threshold η Q J) :
    Cheap p Q d (Modular (n := n) (I := Fin l) Q J) := by
  have q0 : 0 < Q := by omega
  have : NeZero Q := ⟨q0.ne'⟩
  let A := {a : (Fin l → ZMod Q) × ZMod Q // Many Q J a.1}
  let S (a : A) : Finset (Bits l) := {x | Dot a.1.1 x = a.1.2}
  have sz : Fintype.card A ≤ 4^n * Q^(l+1) := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fun,ZMod.card,Fintype.card_fin]
    rw [← pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have small (a : A) : prob p (S a) ≤ 4 / Q := by
    have h := concentration hη p1 p2 q0 big a.2 a.1.2
    refine le_trans ?_ (h.trans (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (by positivity)))
    exact le_of_eq (by congr 1; ext; simp [S])
  apply cheap_of_adaptive hη p1 p2 _ d q4 sz (fun _ => ∅) (fun _ => by simp)
    (fun a _ => S a) (fun a _ => small a)
  rintro X ⟨γ,t,many,eq⟩
  exact ⟨⟨(γ,t),many⟩,fun j => mem_filter.2 ⟨mem_univ _,eq j⟩⟩


def accepted (μ : Fin l → ℚ) (q : ℚ) : Finset (Bits l) := {x | Binary (val μ q x)}

lemma accepted_small (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (q0 : 0 < Q) (big : Threshold η Q J) (large : J ≤ Fintype.card (Fin l))
    (μ : Fin l → ℚ) (q : ℚ) (nz : ∀ i, μ i ≠ 0) :
    prob p (accepted μ q) ≤ 4 / Q := by
  have many : Many Q J μ := by
    refine ⟨univ, by rwa [card_univ], fun i _ => ?_⟩
    intro a b e
    simp only [nsmul_eq_mul] at e
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (nz i) e))
  have h (t : ℚ) : prob p {x : Bits l | Dot μ x = t} ≤ 2/Q := by
    refine le_trans ?_ (concentration hη p1 p2 q0 big many t)
    exact le_of_eq (by congr 1; ext; simp)
  refine le_trans ?_ ((add_le_add (h q) (h (q-1))).trans (le_of_eq (by ring)))
  unfold prob accepted
  rw [sum_filter,sum_filter,sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have eq : val μ q x = q - Dot μ x := rfl
  have pos := nonneg_bt hη p1 p2 x
  unfold Binary
  rw [eq]
  split_ifs <;> first | linarith | (rename_i a b c; rcases a with a|a <;> exfalso <;>
      first | exact b (by linarith) | exact c (by linarith))

lemma rule (P : Finset (Fin n)) (y : Word n) (x : P → Bits l) :
    ∃ D : Finset (Bits l), (D = ∅ ∨ ∃ μ q, D = accepted μ q ∧ (∀ i, μ i ≠ 0)) ∧
      (∀ μ q, (∀ i, μ i ≠ 0) → (∀ i : P, val μ q (x i) = bit (y i)) →
       ∃ ν r, D = accepted ν r ∧ ∀ i : P, val ν r (x i) = bit (y i)) := by
  by_cases H : ∃ μ q, (∀ i, μ i ≠ 0) ∧ (∀ i : P, val μ q (x i) = bit (y i))
  · obtain ⟨μ,q,nz,e⟩ := H
    exact ⟨accepted μ q,Or.inr ⟨μ,q,rfl,nz⟩,fun _ _ _ _ => ⟨μ,q,rfl,e⟩⟩
  · exact ⟨∅, Or.inl rfl,fun μ q a b => (H ⟨μ,q,a,b⟩).elim⟩

lemma predict_cheap (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (hn : 0 < n) (d l : ℕ) (q4 : 4 ≤ Q) (big : Threshold η Q J) :
    Cheap p Q d (Predict (n := n) (I := Fin l) J) := by
  by_cases large : J ≤ Fintype.card (Fin l)
  swap
  · have empty : drawn n d l (Predict J) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hx
      obtain ⟨-, -, μ,q,h,-⟩ := mem_filter.1 hx
      exact large h
    unfold Cheap
    rw [empty, card_empty, Nat.cast_zero, zero_mul]; positivity
  let A := {P : Finset (Fin n) // #P ≤ l+1} × Word n
  let P := fun a : A => a.1.1
  have sz : Fintype.card A ≤ 4^n * Q^(l+1) := by
    have a : Fintype.card {P : Finset (Fin n) // #P ≤ l+1} ≤ 2^n :=
      (Fintype.card_subtype_le _).trans_eq (by simp)
    rw [Fintype.card_prod, show Fintype.card (Word n) = 2^n by simp [Word]]
    refine (Nat.mul_le_mul_right _ a).trans ?_
    rw [← mul_pow,show 2*2 = 4 by rfl]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < Q) _)
  choose D hD using fun (a : A) (x : P a → Bits l) => rule (P a) a.2 x
  refine cheap_of_adaptive hη p1 p2 _ d q4 sz P (fun a => a.1.2) D ?_ ?_
  · intro a x
    rcases (hD a x).1 with e|⟨μ,q,e,nz⟩
    · rw [e,prob,sum_empty]; positivity
    · rw [e]
      exact accepted_small hη p1 p2 (by omega) big large μ q nz
  · rintro X ⟨μ,q,_,nz,h⟩
    obtain ⟨g,hg⟩ := few_columns hn X
    let y := fun j => decide (val μ q (col X j) = 1)
    have e (j) : val μ q (col X j) = bit (y j) := by
      unfold y bit
      rcases h j with H|H <;> simp [H]
    let a : A := (⟨univ.image g,card_image_le.trans (by simp)⟩,y)
    let x := fun i : P a => col X i
    obtain ⟨ν,r,H,eq⟩ := (hD a x).2 μ q nz fun _ => e _
    have all := hg (ν-μ) (r-q) (fun j => by
      apply Eq.symm
      apply sub_eq_zero.1
      change val (ν-μ) (r-q) (col X (g j)) = 0
      rw [val_sub, e]
      exact sub_eq_zero.2 (eq ⟨g j, mem_image_of_mem g (mem_univ j)⟩))
    refine ⟨a,fun j => ?_⟩
    change col X j ∈ D a x
    rw [H]
    have z : val ν r (col X j) = val μ q (col X j) := by
      rw [← sub_eq_zero, ← val_sub]
      exact sub_eq_zero.2 (all j).symm
    exact mem_filter.2 ⟨mem_univ _,by rw [z]; exact h j⟩

end MarginPoly.Tail
