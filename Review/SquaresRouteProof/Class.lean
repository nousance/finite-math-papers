module

public import Review.SquaresRouteProof.Atoms
public import Review.SquaresKernelProof.Kernel
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! # Large primes have no large class -/

noncomputable section
namespace SquaresRt
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt
open scoped Classical

/-- Data read off some columns C, tested on all others. -/
theorem columns_bound {n : ℕ} {D : Type} (C : Finset (Fin n)) (S : (Fin n → Fin n → Bool) → Finset D) (g : D → (Fin n → Fin n → Bool) → (Fin n → Bool) → Prop)
    {p β : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (β0 : 0 ≤ β) {N : ℕ} (cS : ∀ c, #(S c) ≤ N)
    (hg : ∀ c, ∀ z ∈ S c, ∑ y : Fin n → Bool, (if g z c y then wt p y else 0) ≤ β) :
    ∑ c : Fin n → Fin n → Bool, (if ∃ z ∈ S (fun k => if k ∈ C then c k else fun _ => false), ∀ k ∉ C, g z (fun k => if k ∈ C then c k else fun _ => false) (c k)
      then ∏ k, wt p (c k) else 0) ≤ N * β ^ (n - #C) := by
  let e := Equiv.piEquivPiSubtypeProd (fun k : Fin n => k ∈ C) (fun _ => Fin n → Bool)
  let cut : (Fin n → Fin n → Bool) → (Fin n → Fin n → Bool) := fun c k => if k ∈ C then c k else fun _ => false
  let ext : ({k // k ∈ C} → Fin n → Bool) → (Fin n → Fin n → Bool) := fun x k => if h : k ∈ C then x ⟨k, h⟩ else fun _ => false
  have ce : ∀ x y, cut (e.symm (x, y)) = ext x := by
    intro x y; funext k
    simp only [cut, ext, e, Equiv.piEquivPiSubtypeProd]
    by_cases h : k ∈ C <;> simp [h]
  let G : D → (Fin n → Fin n → Bool) → (Fin n → Bool) → ℝ := fun z c y => if g z c y then wt p y else 0
  have G0 : ∀ z c y, 0 ≤ G z c y := fun z c y => by simp only [G]; split_ifs; exacts [wt_nonneg p0 p1 _, le_rfl]
  have pt : ∀ (x : {k // k ∈ C} → Fin n → Bool) (y : {k // k ∉ C} → Fin n → Bool), (if ∃ z ∈ S (cut (e.symm (x, y))), ∀ k ∉ C, g z (cut (e.symm (x, y))) (e.symm (x, y) k) then ∏ k, wt p (e.symm (x, y) k) else 0) ≤
      (∏ k, wt p (x k)) * ∑ z ∈ S (ext x), ∏ k, G z (ext x) (y k) := by
    intro x y
    have pr : ∏ k, wt p (e.symm (x, y) k) = (∏ k, wt p (x k)) * ∏ k, wt p (y k) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => k ∈ C)]
      congr 1
      · refine prod_congr (by ext; simp) fun k _ => ?_
        congr 1; simp [e, Equiv.piEquivPiSubtypeProd, k.2]
      · refine prod_congr (by ext; simp) fun k _ => ?_
        congr 1; simp [e, Equiv.piEquivPiSubtypeProd, k.2]
    have x0 : 0 ≤ ∏ k, wt p (x k) := prod_nonneg fun k _ => wt_nonneg p0 p1 _
    have s0 : ∀ z ∈ S (ext x), 0 ≤ ∏ k, G z (ext x) (y k) := fun z _ => prod_nonneg fun k _ => G0 _ _ _
    split_ifs with h
    · rw [ce] at h
      obtain ⟨z, hz, h⟩ := h
      rw [pr]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (single_le_sum s0 hz)) x0
      refine prod_congr rfl fun k _ => (ite_eq_left ?_).symm
      have := h k k.2
      have e2 : e.symm (x, y) k = y k := by simp [e, Equiv.piEquivPiSubtypeProd, k.2]
      rwa [e2] at this
    · exact mul_nonneg x0 (sum_nonneg s0)
  have cardC : Fintype.card {k // k ∉ C} = n - #C := by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have pw : ∀ x, ∀ z ∈ S (ext x), ∑ y : {k // k ∉ C} → Fin n → Bool, ∏ k, G z (ext x) (y k) ≤ β ^ (n - #C) := by
    intro x z hz
    have h := (Finset.prod_univ_sum (fun _ : {k // k ∉ C} => (univ : Finset (Fin n → Bool))) (fun _ y => G z (ext x) y)).symm
    rw [Fintype.piFinset_univ] at h
    rw [h, prod_const, card_univ, cardC]
    exact pow_le_pow_left₀ (sum_nonneg fun y _ => G0 _ _ _) (hg _ z hz) _
  have one : ∑ x : {k // k ∈ C} → Fin n → Bool, ∏ k, wt p (x k) = 1 := by
    have h := (Finset.prod_univ_sum (fun _ : {k // k ∈ C} => (univ : Finset (Fin n → Bool))) (fun _ y => wt p y)).symm
    rw [Fintype.piFinset_univ] at h
    rw [h]; simp only [wt_sum, prod_const_one]
  calc _ = ∑ q : ({k // k ∈ C} → Fin n → Bool) × ({k // k ∉ C} → Fin n → Bool), (if ∃ z ∈ S (cut (e.symm q)), ∀ k ∉ C, g z (cut (e.symm q)) (e.symm q k) then ∏ k, wt p (e.symm q k) else 0) :=
        (e.symm.sum_comp fun c => if ∃ z ∈ S (cut c), ∀ k ∉ C, g z (cut c) (c k) then ∏ k, wt p (c k) else 0).symm
    _ ≤ ∑ x : {k // k ∈ C} → Fin n → Bool, ∑ y : {k // k ∉ C} → Fin n → Bool, (∏ k, wt p (x k)) * ∑ z ∈ S (ext x), ∏ k, G z (ext x) (y k) := by
        rw [Fintype.sum_prod_type]; exact sum_le_sum fun x _ => sum_le_sum fun y _ => pt x y
    _ ≤ ∑ x : {k // k ∈ C} → Fin n → Bool, (∏ k, wt p (x k)) * (N * β ^ (n - #C)) := by
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sum, sum_comm]
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ => wt_nonneg p0 p1 _)
        refine (sum_le_sum (pw x)).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cS _) (by positivity)
    _ = _ := by rw [← sum_mul, one, one_mul]

/-- The differences of the exposed columns on the rows ρ. -/
def dif {n s : ℕ} (ρ f : Fin s → Fin n) (k₀ : Fin n) (c : Fin n → Fin n → Bool) : Matrix (Fin s) (Fin s) ℤ :=
  fun i j => SquaresLn.bi (c (f i) (ρ j)) - SquaresLn.bi (c k₀ (ρ j))

lemma dif_det {n s : ℕ} (sn : s ≤ n) (ρ f : Fin s → Fin n) (k₀ : Fin n) (c : Fin n → Fin n → Bool) : (dif ρ f k₀ c).det.natAbs ≤ n.factorial := by
  have := det_small (B := 1) (dif ρ f k₀ c) (by intro i j; unfold dif SquaresLn.bi; split_ifs <;> simp)
  have h : (dif ρ f k₀ c).det.natAbs ≤ s.factorial := by
    zify; simpa using this
  exact h.trans (Nat.factorial_le sn)

/-- The sum of a column against a vector supported on ρ. -/
def ip {n s P : ℕ} (ρ : Fin s → Fin n) (w : Fin s → ZMod P) (y : Fin n → Bool) : ZMod P := ∑ l, if y (ρ l) then w l else 0

/-- The extension by zero. -/
def ez {n s P : ℕ} (ρ : Fin s → Fin n) (w : Fin s → ZMod P) (i : Fin n) : ZMod P := ∑ l, if ρ l = i then w l else 0

lemma ip_ez {n s P : ℕ} (ρ : Fin s → Fin n) (w : Fin s → ZMod P) (y : Fin n → Bool) : ∑ i, (if y i then ez ρ w i else 0) = ip ρ w y := by
  unfold ez ip
  simp only [← sum_filter]
  rw [sum_filter]
  calc _ = ∑ i, ∑ l, if ρ l = i then (if y i then w l else 0) else 0 := by
        refine sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [sum_filter]
        · simp
    _ = _ := by
        rw [sum_comm, sum_filter]
        refine sum_congr rfl fun l _ => ?_
        simp

def Cls {n s : ℕ} (κ β : ℝ) (ρ f : Fin s → Fin n) (k₀ : Fin n) (c : Fin n → Fin n → Bool) : Prop :=
  ∃ P : ℕ, P.Prime ∧ ∃ (_ : NeZero P) (w : Fin s → ZMod P), (dif ρ f k₀ c).det ≠ 0 ∧ (P : ℤ) ∣ (dif ρ f k₀ c).det ∧ T κ (ez ρ w) ≤ β ∧ ∀ k, ip ρ w (c k) = ip ρ w (c k₀)

theorem class_one {n s d : ℕ} (sn : s + 1 ≤ n) (ρ f : Fin s → Fin n) (k₀ : Fin n) {η p β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (β0 : 0 ≤ β) (β1 : β ≤ 1) : pay p d (Cls (η / 8) β ρ f k₀) ≤ (n.factorial : ℝ) ^ 2 * β ^ (n - (s + 1)) := by
  have p0 : 0 ≤ p := by linarith
  have p3 : p ≤ 1 := by linarith
  let C : Finset (Fin n) := insert k₀ (univ.image f)
  have cC : #C ≤ s + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (by simp)))
  have k0 : k₀ ∈ C := mem_insert_self _ _
  have kf : ∀ i, f i ∈ C := fun i => mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  let D := Σ P : {P : ℕ // P ≠ 0}, (Fin s → ZMod P.1)
  let S : (Fin n → Fin n → Bool) → Finset D := fun c =>
    if (dif ρ f k₀ c).det = 0 then ∅ else
      ((dif ρ f k₀ c).det.natAbs.primeFactors.subtype fun P => P ≠ 0).sigma fun P =>
        haveI : NeZero P.1 := ⟨P.2⟩
        univ.filter fun w : Fin s → ZMod P.1 => ((dif ρ f k₀ c).map (Int.cast : ℤ → ZMod P.1)).mulVec w = 0 ∧ T (η / 8) (ez ρ w) ≤ β
  let g : D → (Fin n → Fin n → Bool) → (Fin n → Bool) → Prop := fun z c y => ip ρ z.2 y = ip ρ z.2 (c k₀)
  have cS : ∀ c, #(S c) ≤ n.factorial ^ 2 := by
    intro c
    simp only [S]
    split_ifs with h
    · simp
    have dn := dif_det (by omega : s ≤ n) ρ f k₀ c
    rw [card_sigma]
    calc _ ≤ ∑ _P ∈ (dif ρ f k₀ c).det.natAbs.primeFactors.subtype fun P => P ≠ 0, (dif ρ f k₀ c).det.natAbs := by
          refine sum_le_sum fun P _ => ?_
          haveI : NeZero P.1 := ⟨P.2⟩
          refine le_trans (card_le_card fun w hw => ?_) (SquaresKr.kernel_card (q := P.1) (dif ρ f k₀ c) h)
          exact mem_fl.2 ⟨mem_univ _, (mem_fl.1 hw).2.1⟩
      _ = #((dif ρ f k₀ c).det.natAbs.primeFactors.subtype fun P => P ≠ 0) * (dif ρ f k₀ c).det.natAbs := by rw [sum_const, smul_eq_mul]
      _ ≤ n.factorial * n.factorial := by
          refine Nat.mul_le_mul (le_trans ?_ dn) dn
          rw [card_subtype]
          refine (card_filter_le _ _).trans ?_
          calc #(dif ρ f k₀ c).det.natAbs.primeFactors ≤ #(Icc 1 (dif ρ f k₀ c).det.natAbs) := by
                refine card_le_card fun P hP => ?_
                have hp := Nat.prime_of_mem_primeFactors hP
                exact mem_Icc.2 ⟨hp.pos, Nat.le_of_dvd (Int.natAbs_pos.2 h) (Nat.dvd_of_mem_primeFactors hP)⟩
            _ = _ := by simp
      _ = _ := (sq _).symm
  have hg : ∀ c, ∀ z ∈ S c, ∑ y : Fin n → Bool, (if g z c y then wt p y else 0) ≤ β := by
    rintro c ⟨P, w⟩ hz
    haveI : NeZero P.1 := ⟨P.2⟩
    simp only [S] at hz
    split_ifs at hz with h
    · simp at hz
    have hT : T (η / 8) (ez ρ w) ≤ β := (mem_fl.1 (mem_sigma.1 hz).2).2.2
    refine le_trans (le_of_eq ?_) ((atom_le (by omega : 0 < n) hη hη1 p1 p2 (ez ρ w) (ip ρ w (c k₀))).trans hT)
    unfold atom
    simp only [ip_ez]
    rfl
  have main := columns_bound C S g p0 p3 β0 cS fun c z hz => le_trans (le_of_eq (sum_congr rfl fun y _ => by congr!)) (hg c z hz)
  have fin : (n.factorial ^ 2 : ℕ) * β ^ (n - #C) ≤ (n.factorial : ℝ) ^ 2 * β ^ (n - (s + 1)) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one β0 β1 (by omega)) (by positivity)
  refine le_trans ?_ (main.trans fin)
  unfold pay
  refine sum_le_sum fun c _ => ?_
  have w0 : 0 ≤ ∏ k, wt p (c k) := prod_nonneg fun k _ => wt_nonneg p0 p3 _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    apply h2
    obtain ⟨-, -, P, hP, hP0, w, d0, dv, hT, hw⟩ := h1
    have cu : dif ρ f k₀ (fun k => if k ∈ C then c k else fun _ => false) = dif ρ f k₀ c := by
      funext i j; unfold dif; dsimp only; rw [ite_eq_left (kf i), ite_eq_left k0]
    refine ⟨⟨⟨P, hP.ne_zero⟩, w⟩, ?_, fun k _ => ?_⟩
    · simp only [S]
      rw [cu, ite_eq_right d0]
      refine mem_sigma.2 ⟨mem_subtype.2 (Nat.mem_primeFactors.2 ⟨hP, Int.natCast_dvd.1 dv, Int.natAbs_ne_zero.2 d0⟩), mem_fl.2 ⟨mem_univ _, ?_, hT⟩⟩
      funext i
      have e : ∀ k, ip ρ w (c k) = ∑ l, ((SquaresLn.bi (c k (ρ l)) : ℤ) : ZMod P) * w l := by
        intro k; unfold ip SquaresLn.bi; exact sum_congr rfl fun l _ => by split_ifs <;> simp
      have := hw (f i)
      rw [e, e, ← sub_eq_zero, ← sum_sub_distrib] at this
      rw [Pi.zero_apply, ← this]
      show ∑ l, ((dif ρ f k₀ c i l : ℤ) : ZMod P) * w l = _
      unfold dif
      exact sum_congr rfl fun l _ => by push_cast; ring
    · show ip ρ w (c k) = ip ρ w (if k₀ ∈ C then c k₀ else fun _ => false)
      rw [ite_eq_left k0]; exact hw k
  · exact w0
  · exact le_rfl

end SquaresRt
