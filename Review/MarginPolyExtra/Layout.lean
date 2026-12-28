module

public import Review.MarginPolyProof.Counts

@[expose] public section

/-! # A block of each parity and counting lifts of exceptional vectors -/

noncomputable section
namespace MarginPoly
open Finset MarginGood MarginLowRank MarginSingle
open scoped Classical

namespace Start

abbrev Layout (n : ℕ) := Fin n × Finset (Fin n) × Finset (Fin n) × Finset (Fin n)
abbrev Row (n s : ℕ) := Fin n → Grp (fun _ : Fin 1 => s)
abbrev Vec (n s : ℕ) := Fin n → ZMod (2 ^ s)

variable {n t S : ℕ}

def J₁ (l : Layout n) := l.2.1
def J₂ (l : Layout n) := l.2.2.1
def J₃ (l : Layout n) := l.2.2.2
def free (l : Layout n) := (J₁ l ∪ J₂ l ∪ J₃ l)ᶜ

def Legal (ξ : ℝ) (l : Layout n) : Prop :=
  Disjoint (J₁ l) (J₂ l) ∧ Disjoint (J₁ l) (J₃ l) ∧ Disjoint (J₂ l) (J₃ l) ∧
    #(J₂ l) = ⌊ξ * n⌋₊ ∧ #(J₃ l) = ⌊ξ * n⌋₊ ∧ #(J₁ l) + #(J₂ l) + #(J₃ l) + 2 = n

def entries (w : Lift n) (i : Fin n) (_ : Fin 1) := w (some i)
def vector (w : Lift n) (t : ℕ) : Vec n t := fun i => red t (w (some i))
def array (w : Lift n) (t : ℕ) : Row n t := arr (fun _ => t) (entries w)
def fixed (l : Layout n) (u : Row n t) : Prop :=
  ∀ i ∈ free l, u i = pt (fun _ => t) (pat l.1) i

lemma legal_card {ξ : ℝ} {l : Layout n} (le : Legal ξ l) : #(free l) = 2 := by
  obtain ⟨h12, h13, h23, -, -, total⟩ := le
  rw [free, card_compl, Fintype.card_fin, card_union_of_disjoint (disjoint_union_left.2 ⟨h13, h23⟩),
    card_union_of_disjoint h12]
  omega

/-- The two pivot rows are fixed. One block contains W entries of each parity. -/
theorem layout {ξ : ℝ} {W h : ℕ} {w : Lift n} (norm : Normal w) (many : Both w)
    (hh : h = ⌊ξ * n⌋₊) (room : 2 * h + 2 ≤ n) (wh : 2 * W ≤ h)
    (small : W ≤ ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ - 1) :
    ∃ l : Layout n, Legal ξ l ∧ (∀ s, fixed l (array w s)) ∧
      ∀ z : Fin 1 → ZMod 2, z ≠ 0 → ∀ v : ZMod 2,
        W ≤ #{i ∈ J₂ l | ∑ k, par (entries w i k) * z k = v} := by
  obtain ⟨⟨i₀, h₀⟩, ⟨i₁, h₁⟩⟩ := norm
  have ne : i₀ ≠ i₁ := by rintro rfl; rw [h₀] at h₁; exact zero_ne_one h₁
  let R : Finset (Fin n) := {i₀, i₁}
  have cR : #R = 2 := card_pair ne
  let F : ZMod 2 → Finset (Fin n) := fun u => {i | par (w (some i)) = u}
  have enough (u : ZMod 2) : W ≤ #(F u \ R) := by
    have a := many u
    change _ < #(F u) at a
    have b := le_card_sdiff R (F u)
    omega
  choose A sub ca using fun u => exists_subset_card_eq (enough u)
  have inside : A 0 ∪ A 1 ⊆ Rᶜ := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · exact mem_compl.2 (mem_sdiff.1 (sub 0 h)).2
    · exact mem_compl.2 (mem_sdiff.1 (sub 1 h)).2
  obtain ⟨I, aI, Ir, cI⟩ := exists_subsuperset_card_eq (n := h) inside (by
    have := card_union_le (A 0) (A 1)
    rw [ca, ca] at this
    omega) (by rw [card_compl, Fintype.card_fin, cR]; omega)
  have dis : Disjoint R I := disjoint_right.2 fun _ hi => mem_compl.1 (Ir hi)
  have cU : #(R ∪ I) = 2 + h := by rw [card_union_of_disjoint dis, cR, cI]
  obtain ⟨B, bU, cB⟩ := exists_subset_card_eq (s := (R ∪ I)ᶜ) (n := h) (by
    rw [card_compl, Fintype.card_fin, cU]; omega)
  have db : Disjoint (R ∪ I) B := disjoint_right.2 fun _ hi => mem_compl.1 (bU hi)
  let A₁ := (R ∪ I ∪ B)ᶜ
  have cA : #A₁ = n - (2 + h + h) := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint db, cU, cB]
  let l : Layout n := (i₀, A₁, I, B)
  refine ⟨l, ?_, ?_, ?_⟩
  · have d : Disjoint A₁ (R ∪ I ∪ B) := disjoint_compl_left
    obtain ⟨d₁, d₂⟩ := disjoint_union_right.1 d
    exact ⟨(disjoint_union_right.1 d₁).2, d₂, (disjoint_union_left.1 db).2, cI.trans hh,
      cB.trans hh, by change #A₁ + #I + #B + 2 = n; omega⟩
  · intro s i hi
    change i ∈ (A₁ ∪ I ∪ B)ᶜ at hi
    simp only [A₁, mem_compl, mem_union, not_or] at hi
    have h : i ∈ R := by tauto
    funext k
    rcases mem_insert.1 h with e | e
    · simp [array, arr, entries, pt, pat, l, e, h₀]
    · rw [mem_singleton] at e
      simp [array, arr, entries, pt, pat, l, e, h₁, ne.symm]
  · intro z hz v
    have z1 : z 0 = 1 := by
      have : z 0 ≠ 0 := fun h => hz (funext fun k => by rw [Subsingleton.elim k 0]; exact h)
      revert this; generalize z 0 = x; revert x; decide
    rw [← ca v]
    refine card_le_card fun i hi => mem_filter.2 ⟨aI ?_, ?_⟩
    · have e : v = 0 ∨ v = 1 := (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) v
      rcases e with rfl | rfl
      · exact mem_union_left _ hi
      · exact mem_union_right _ hi
    · rw [Fin.sum_univ_one, z1, mul_one]
      exact (mem_filter.1 (mem_sdiff.1 (sub v hi)).1).2

/-- Preimages of a bad set among higher-precision coefficient vectors. -/
def pre (S : ℕ) (B : Finset (Row n t)) : Finset (Vec n S) :=
  {u | ∃ w : Lift n, u = vector w S ∧ array w t ∈ B}

lemma pre_count (ht : t ≤ S) (B : Finset (Row n t)) :
    #(pre S B) ≤ #B * (2 ^ (S - t)) ^ n := by
  let high (x : ZMod (2 ^ S)) : Fin (2 ^ (S - t)) :=
    ⟨x.val / 2 ^ t, (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
      rw [← pow_add, Nat.sub_add_cancel ht]; exact x.val_lt)⟩
  let low (u : Vec n S) : Row n t := fun i _ =>
    ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ t)) (u i)
  let f (u : Vec n S) : Row n t × (Fin n → Fin (2 ^ (S - t))) :=
    (low u, fun i => high (u i))
  let D := B ×ˢ (univ : Finset (Fin n → Fin (2 ^ (S - t))))
  have cD : #D = #B * (2 ^ (S - t)) ^ n := by simp [D]
  rw [← cD]
  apply card_le_card_of_injOn f
  · intro u hu
    obtain ⟨-, w, rfl, h⟩ := mem_filter.1 hu
    have eq : low (vector w S) = array w t := by funext i k; exact red_cast ht (w (some i))
    rw [← eq] at h
    exact mem_product.2 ⟨h, mem_univ _⟩
  · intro v _ u _ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    funext i
    have hi : (v i).val / 2 ^ t = (u i).val / 2 ^ t := congrArg Fin.val (congrFun e₂ i)
    have val (v : Vec n S) : (low v i 0).val = (v i).val % (2 ^ t) := by
      unfold low
      conv_lhs => rw [← ZMod.natCast_zmod_val (v i), map_natCast, ZMod.val_natCast]
    have lo : (v i).val % 2 ^ t = (u i).val % 2 ^ t := by rw [← val, ← val, e₁]
    apply ZMod.val_injective
    exact (Nat.mod_add_div _ (2 ^ t)).symm.trans
      ((congrArg₂ (· + ·) lo (congrArg ((2 ^ t) * ·) hi)).trans (Nat.mod_add_div _ _))

end Start
end MarginPoly
