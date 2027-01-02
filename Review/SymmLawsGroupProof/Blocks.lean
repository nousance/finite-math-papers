module

public import Review.SymmLawsGroupProof.Branches

@[expose] public section

/-! # The block branch, constant matrices and consecutive parts -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset Matrix
open scoped Classical

variable {κ : Type} [Fintype κ]

/-- First branch: a free block of order `a`, joined by the modal letter `c` to a prescribed background of rank `h`.
The template is given with a proof that its rank is `a + h`. -/
theorem free_branch {p : κ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (hδ : ∀ a, δ ≤ p a) (δ1 : δ ≤ 1) (h1 : ∑ a, p a = 1)
    (val : κ → ℂ) (k : Kind) {a m h D : ℕ} (c : κ) (A : Fin a → Fin a → κ) (β : Fin m × Fin m → κ)
    (B : Matrix (Fin h) (Fin h) ℂ) (cl : Fin m → Option (Fin h))
    (hβ : ∀ i j, matrixOf val k β i j = back B (cl i) (cl j)) (h0 : ∀ j, cl j = none → val c = 0)
    (hD : (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).card ≤ D)
    (hw : a + h ≤ (matrixOf val k (place A (fun _ _ => c) β)).rank) :
    0 < (pr p fun ω : Fin (a+m) × Fin (a+m) → κ => (matrixOf val k ω).rank = a+h) ∧
    -lg (pr p fun ω : Fin (a+m) × Fin (a+m) → κ => (matrixOf val k ω).rank = a+h) ≤
      (((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2).card : ℝ) -
        ((univ.filter fun e : Fin (a+m) × Fin (a+m) => e.1 < e.2 ∧ e.2.1 < a).card : ℕ)) * lg (1/p c) +
        (D + (a+m : ℕ) + (a+h : ℕ)) * lg (1/δ) := by
  set Q : Finset (Fin (a+m) × Fin (a+m)) := univ.filter fun e => e.2 < e.1 ∨ e.1.1 < a ∧ e.2.1 < a with hQ
  set ω₀ := place A (fun _ _ => c) β with hω
  have up : ∀ ω : Fin (a+m) × Fin (a+m) → κ, (∀ e ∉ Q, ω e = ω₀ e) → (matrixOf val k ω).rank ≤ a+h := by
    intro ω hω'
    have blk : ∀ i j : Fin m, matrixOf val k ω (Fin.natAdd a i) (Fin.natAdd a j) = back B (cl i) (cl j) := by
      intro i j
      rw [back_block val k ω β (fun i j hij => ?_), hβ]
      rw [hω' _ (by simp [hQ, hij]), hω, place_inr]
    have cross : ∀ (i : Fin a) (j : Fin m), matrixOf val k ω (Fin.castAdd m i) (Fin.natAdd a j) = val c := by
      intro i j
      rw [matrixOf_upper val k _ (by simp [Fin.lt_def]; omega), hω' _ (fun hh => by
        have := (mem_filter.1 hh).2
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at this; omega), hω, place_cross]
    have cross' : ∀ (i : Fin a) (j : Fin m), matrixOf val k ω (Fin.natAdd a j) (Fin.castAdd m i) = k.sign * val c := by
      intro i j
      rw [matrixOf_lower val k _ (by simp [Fin.lt_def]; omega), cross]
    rw [← rank_submatrix (matrixOf val k ω) finSumFinEquiv finSumFinEquiv]
    refine rank_classes (a := a+h) _ (Sum.elim (fun i => some (Fin.castAdd h i)) fun j => (cl j).map (Fin.natAdd a))
      (Matrix.of fun q r => Fin.addCases (fun i => Fin.addCases (fun j => matrixOf val k ω (Fin.castAdd m i) (Fin.castAdd m j)) (fun _ => val c) r)
        (fun i => Fin.addCases (fun _ => k.sign * val c) (fun j => B i j) r) q) ?_
    rintro (i | i) (j | j)
    · simp [back]
    · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, cross]
      cases hc : cl j with
      | none => simp [back, hc, h0 _ hc]
      | some q => simp [back, hc]
    · simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, cross']
      cases hc : cl i with
      | none => simp [back, hc, h0 _ hc]
      | some q => simp [back, hc]
    · simp only [submatrix_apply, finSumFinEquiv_apply_right, blk]
      cases hc : cl i <;> cases hc' : cl j <;> simp [back, hc, hc']
  refine from_witness_bits δ0 hδ δ1 h1 val k (n := a+m) (t := a+h) (D := D) c Q ω₀
    (fun e he => by simp [hQ, he]) ?_ ?_ up (le_antisymm (up _ fun _ _ => rfl) hw)
  · congr 1; ext e
    simp only [hQ, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : e.1.1 < e.2.1 := h1
      exact ⟨Or.inr ⟨by omega, h2⟩, h1⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2.not_gt
      · exact ⟨h2, h1.2⟩
  · refine le_trans ?_ hD
    refine le_trans (card_le_card (t := (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ β e ≠ c).image
      fun e => (Fin.natAdd a e.1, Fin.natAdd a e.2)) ?_) card_image_le
    rintro ⟨i, j⟩ he
    simp only [hQ, mem_filter, mem_compl, mem_univ, true_and, not_or, not_lt] at he
    obtain ⟨⟨-, h2⟩, h3, h4⟩ := he
    have h3v : i.1 < j.1 := h3
    have h2' : a ≤ j.1 := by by_contra hh; exact h2 ⟨by omega, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = Fin.natAdd a j' := ⟨⟨j.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
    by_cases hi : i.1 < a
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin a, i = Fin.castAdd m i' := ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      rw [hω, place_cross] at h4; exact absurd rfl h4
    obtain ⟨i', rfl⟩ : ∃ i', i = Fin.natAdd a i' := ⟨⟨i.1 - a, by omega⟩, Fin.ext (by simp; omega)⟩
    refine mem_image.2 ⟨(i', j'), mem_filter.2 ⟨mem_univ _, by simpa using h3, ?_⟩, rfl⟩
    rwa [hω, place_inr] at h4

theorem det_ne' {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : ∀ v, M.mulVec v = 0 → v = 0) :
    M.det ≠ 0 := by
  intro h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact v0 (hM v hv)

/-- The constant matrix of the hollow model. -/
theorem const_hollow (val : κ → ℂ) (x : κ) (hx : val x ≠ 0) {s : ℕ} (hs : 2 ≤ s) :
    (matrixOf val .hollow (fun _ : Fin s × Fin s => x)).det ≠ 0 := by
  apply det_ne'
  intro v hv
  have r : ∀ i, v i = ∑ j, v j := by
    intro i
    have := congrFun hv i
    have e : ∀ j, matrixOf val .hollow (fun _ : Fin s × Fin s => x) i j * v j = val x * (v j - if i = j then v j else 0) := by
      intro j
      rcases lt_trichotomy i j with h | h | h
      · simp [matrixOf, h, h.ne]
      · simp [matrixOf, h]
      · simp [matrixOf, h, h.not_gt, h.ne']
    simp only [Matrix.mulVec, dotProduct, e, Pi.zero_apply] at this
    rw [← mul_sum, sum_sub_distrib] at this
    have := (mul_eq_zero.1 this).resolve_left hx
    simp at this
    exact (sub_eq_zero.1 this).symm
  have S : (∑ j, v j) = s * ∑ j, v j := by
    conv_lhs => rw [sum_congr rfl fun j _ => r j]
    simp
  have s1 : (s:ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : s ≠ 1)
  have S0 : (∑ j, v j) = 0 := (mul_eq_zero.1 (by linear_combination -S : ((s:ℂ)-1) * ∑ j, v j = 0)).resolve_left s1
  funext i; rw [r i, S0]; rfl

/-- The constant alternating matrix of even order. -/
theorem const_alternating (val : κ → ℂ) (x : κ) (hx : val x ≠ 0) {s : ℕ} (hs : Even s) :
    (matrixOf val .alternating (fun _ : Fin s × Fin s => x)).det ≠ 0 := by
  apply det_ne'
  intro v hv
  set g : ℕ → ℂ := fun j => if h : j < s then v ⟨j, h⟩ else 0 with hg
  set P : ℕ → ℂ := fun i => ∑ j ∈ range i, g j with hP
  have r : ∀ i < s, P (i+1) + P i = P s := by
    intro i hi
    have := congrFun hv ⟨i, hi⟩
    have e : ∀ j : Fin s, matrixOf val .alternating (fun _ : Fin s × Fin s => x) ⟨i, hi⟩ j * v j =
        val x * (g j.1 - (if j.1 < i+1 then g j.1 else 0) - if j.1 < i then g j.1 else 0) := by
      intro j
      have gj : g j.1 = v j := by simp [hg]
      rw [gj]
      rcases lt_trichotomy i j.1 with h | h | h
      · have h' : (⟨i, hi⟩ : Fin s) < j := h
        simp [matrixOf, h', h.not_gt, show ¬ j.1 < i+1 by omega]
      · have h' : (⟨i, hi⟩ : Fin s) = j := Fin.ext h
        subst h'; simp [matrixOf]
      · have h' : j < (⟨i, hi⟩ : Fin s) := h
        simp [matrixOf, h', h'.not_gt, h, show j.1 < i+1 by omega]
    simp only [Matrix.mulVec, dotProduct, e, Pi.zero_apply] at this
    rw [← mul_sum] at this
    have h2 := (mul_eq_zero.1 this).resolve_left hx
    rw [Fin.sum_univ_eq_sum_range (fun j => g j - (if j < i+1 then g j else 0) - if j < i then g j else 0) s,
      sum_sub_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter] at h2
    have f1 : (range s).filter (fun j => j < i+1) = range (i+1) := by ext j; simp; omega
    have f2 : (range s).filter (fun j => j < i) = range i := by ext j; simp; omega
    rw [f1, f2] at h2
    linear_combination -h2
  have even : ∀ q, 2*q ≤ s → P (2*q) = 0 := by
    intro q
    induction q with
    | zero => intro _; simp [hP]
    | succ q ih =>
      intro hq
      have a1 := r (2*q) (by omega)
      have a2 := r (2*q+1) (by omega)
      have a3 := ih (by omega)
      rw [show 2*(q+1) = 2*q+1+1 by ring]
      linear_combination a2 - a1 + a3
  obtain ⟨q, hq⟩ := hs
  have Ps : P s = 0 := by have := even q (by omega); rwa [show 2*q = s by omega] at this
  have all : ∀ i ≤ s, P i = 0 := by
    intro i
    induction i with
    | zero => intro _; simp [hP]
    | succ i ih => intro hi; have := r i (by omega); rw [ih (by omega), Ps] at this; simpa using this
  funext i
  have h1 := all (i.1+1) i.2
  have h2 := all i.1 i.2.le
  simp only [hP, sum_range_succ] at h1 h2
  rw [h2, zero_add] at h1
  simpa [hg] using h1

/-- Consecutive parts of almost equal size. -/
def parts {m h : ℕ} (hh : 0 < h) (j : Fin m) : Fin h :=
  ⟨j.1*h/m, by
    have := j.2
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm h]; exact Nat.mul_lt_mul_of_pos_right j.2 hh⟩

theorem parts_mono {m h : ℕ} (hh : 0 < h) {i j : Fin m} (hij : i ≤ j) : parts hh i ≤ parts hh j :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)

theorem parts_surjective {m h : ℕ} (hh : 0 < h) (hm : h ≤ m) : Function.Surjective (parts (m := m) hh) := by
  intro q
  have m0 : 0 < m := by omega
  have hq := q.2
  refine ⟨⟨(q.1*m + (h-1))/h, ?_⟩, Fin.ext ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hh]
    have : (q.1+1)*m ≤ h*m := Nat.mul_le_mul_right _ hq
    nlinarith [Nat.sub_add_cancel hh]
  · simp only [parts]
    have d1 := Nat.div_mul_le_self (q.1*m + (h-1)) h
    have d2 := Nat.lt_div_mul_add (a := q.1*m + (h-1)) hh
    refine Nat.div_eq_of_lt_le (by omega) ?_
    rw [Nat.succ_mul]; omega

theorem parts_close {m h : ℕ} (hh : 0 < h) {i j : Fin m} (hij : i ≤ j) (he : parts hh i = parts hh j) :
    j.1 - i.1 ≤ m/h := by
  have m0 : 0 < m := by have := i.2; omega
  have he' : i.1*h/m = j.1*h/m := congrArg Fin.val he
  rw [Nat.le_div_iff_mul_le hh, Nat.sub_mul]
  have d1 := Nat.div_mul_le_self (i.1*h) m
  have d2 := Nat.lt_div_mul_add (a := j.1*h) m0
  rw [he'] at d1
  omega

theorem parts_same {m h : ℕ} (hh : 0 < h) :
    (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ parts hh e.1 = parts hh e.2).card ≤ m*(m/h) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
  refine (sum_le_card_nsmul _ _ (m/h) fun j _ => ?_).trans (by simp)
  have := card_le_card_of_injOn (s := (univ.filter fun e : Fin m × Fin m => e.1 < e.2 ∧ parts hh e.1 = parts hh e.2).filter fun p => p.2 = j)
    (t := range (m/h)) (fun p => j.1 - p.1.1 - 1) ?_ ?_
  · simpa using this
  · rintro ⟨i, j'⟩ hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨hlt, he⟩, rfl⟩ := hp
    have l : i.1 < j'.1 := hlt
    have := parts_close hh hlt.le he
    simp only [coe_range, Set.mem_Iio]; omega
  · rintro ⟨i, j'⟩ hp ⟨i', j''⟩ hp' he
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨⟨hlt, -⟩, rfl⟩ := hp
    obtain ⟨⟨hlt', -⟩, rfl⟩ := hp'
    have l1 : i.1 < j''.1 := hlt
    have l2 : i'.1 < j''.1 := hlt'
    simp only at he
    simp only [Prod.mk.injEq, and_true, Fin.ext_iff]; omega

/-- The background with zeros inside consecutive parts and `c` between them. -/
theorem parts_back (val : κ → ℂ) (k : Kind) (hk : k ≠ .free) (z c : κ) (hz : val z = 0) {m h : ℕ} (hh : 0 < h) (i j : Fin m) :
    matrixOf val k (fun e : Fin m × Fin m => if parts hh e.1 = parts hh e.2 then z else c) i j =
      back (matrixOf val k (fun _ : Fin h × Fin h => c)) (some (parts hh i)) (some (parts hh j)) := by
  simp only [back]
  have key : ∀ i j : Fin m, i < j → matrixOf val k (fun e : Fin m × Fin m => if parts hh e.1 = parts hh e.2 then z else c) i j =
      matrixOf val k (fun _ : Fin h × Fin h => c) (parts hh i) (parts hh j) := by
    intro i j hij
    rw [matrixOf_upper val k _ hij]
    by_cases h : parts hh i = parts hh j
    · rw [ite_eq_left h, h, hz]; cases k <;> simp [matrixOf] at hk ⊢
    · rw [ite_eq_right h, matrixOf_upper val k _ (lt_of_le_of_ne (parts_mono hh hij.le) h)]
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · subst h; cases k <;> simp [matrixOf] at hk ⊢
  · rw [matrixOf_lower val k _ h, key j i h]
    rcases (parts_mono hh h.le).lt_or_eq with h2 | h2
    · rw [matrixOf_lower val k _ h2]
    · rw [h2]; cases k <;> simp [matrixOf] at hk ⊢

end FiniteMath.SymmLaws
