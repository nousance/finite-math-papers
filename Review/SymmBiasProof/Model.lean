module

public import Review.SymmBiasProof.Law
public import Review.SymmBiasProof.Vertex

@[expose] public section

/-! # Exposing a random symmetric matrix one vertex at a time -/

noncomputable section
namespace FiniteMath.SymmBias
open Finset Module Matrix
open scoped Classical

variable {κ K : Type} [Fintype κ] [Field K]

/-- The symmetric matrix read from the outcomes above and on the diagonal. -/
def mat (val : ℕ → ℕ → κ → K) (n : ℕ) (ω : Fin n → Fin n → κ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i ≤ j then val i j (ω i j) else val j i (ω j i)

/-- The expectation of `f` over independent outcomes. -/
def ex (w : ℕ → ℕ → κ → ℝ) (n : ℕ) (f : (Fin n → Fin n → κ) → ℝ) : ℝ :=
  ∑ ω : Fin n → Fin n → κ, (∏ i : Fin n, ∏ j : Fin n, w i j (ω i j)) * f ω

def cutEquiv (n : ℕ) : (Fin (n+1) → Fin (n+1) → κ) ≃
    ((Fin n → Fin n → κ) × ((Fin n → κ) × κ)) × (Fin n → κ) where
  toFun ω := ((fun i j => ω i.castSucc j.castSucc, (fun i => ω i.castSucc (Fin.last n),
    ω (Fin.last n) (Fin.last n))), fun j => ω (Fin.last n) j.castSucc)
  invFun p := Fin.snoc (fun i => Fin.snoc (p.1.1 i) (p.1.2.1 i)) (Fin.snoc p.2 p.1.2.2)
  left_inv ω := by
    funext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  right_inv p := by
    obtain ⟨⟨a, b, c⟩, d⟩ := p
    simp

theorem mat_symm (val : ℕ → ℕ → κ → K) (n : ℕ) (ω : Fin n → Fin n → κ) (i j : Fin n) :
    mat val n ω i j = mat val n ω j i := by
  simp only [mat, of_apply]
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h.le, if_neg (not_le.2 h)]
  · rw [h]
  · rw [if_neg (not_le.2 h), if_pos h.le]

theorem mat_succ (val : ℕ → ℕ → κ → K) (n : ℕ) (ω : Fin (n+1) → Fin (n+1) → κ) :
    mat val (n+1) ω = adj (mat val n fun i j => ω i.castSucc j.castSucc)
      (fun i => val i n (ω i.castSucc (Fin.last n))) (val n n (ω (Fin.last n) (Fin.last n))) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [mat]
  · rw [mat_symm, adj_lc]; simp [mat, Fin.le_last]
  · rw [adj_cl]; simp [mat, Fin.le_last]
  · rw [adj_cc]; simp [mat]

theorem ex_nonneg_mono {w : ℕ → ℕ → κ → ℝ} {n : ℕ} (h0 : ∀ i j, i < n → j < n → ∀ x, 0 ≤ w i j x)
    {f g : (Fin n → Fin n → κ) → ℝ} (h : ∀ ω, f ω ≤ g ω) : ex w n f ≤ ex w n g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω)
    (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => h0 i j i.2 j.2 _)

theorem ex_mul (w : ℕ → ℕ → κ → ℝ) (n : ℕ) (f : (Fin n → Fin n → κ) → ℝ) (a : ℝ) :
    ex w n (fun ω => a * f ω) = a * ex w n f := by
  unfold ex; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem ex_add (w : ℕ → ℕ → κ → ℝ) (n : ℕ) (f g : (Fin n → Fin n → κ) → ℝ) :
    ex w n (fun ω => f ω + g ω) = ex w n f + ex w n g := by
  unfold ex; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem ex_const {w : ℕ → ℕ → κ → ℝ} {n : ℕ} (h1 : ∀ i j, i < n → j < n → ∑ x, w i j x = 1)
    (a : ℝ) : ex w n (fun _ => a) = a := by
  unfold ex
  rw [← sum_mul]
  have : ∑ ω : Fin n → Fin n → κ, ∏ i : Fin n, ∏ j : Fin n, w i j (ω i j) = 1 := by
    have e : ∑ ω : Fin n → Fin n → κ, ∏ i : Fin n, wt (fun j : Fin n => w (i:ℕ) j) (ω i) =
        ∏ i : Fin n, ∑ c : Fin n → κ, wt (fun j : Fin n => w (i:ℕ) j) c :=
      sum_prod (fun (i : Fin n) (c : Fin n → κ) => wt (fun j : Fin n => w (i:ℕ) j) c)
    refine e.trans (prod_eq_one fun i _ => wt_sum fun j => h1 i j i.2 j.2)
  rw [this, one_mul]

/-- The expectation over the last column and the last diagonal entry. -/
def stepEx (w : ℕ → ℕ → κ → ℝ) (val : ℕ → ℕ → κ → K) (n : ℕ)
    (f : Matrix (Fin (n+1)) (Fin (n+1)) K → ℝ) (N : Matrix (Fin n) (Fin n) K) : ℝ :=
  ∑ c : Fin n → κ, wt (fun i : Fin n => w i n) c * ∑ x, w n n x *
    f (adj N (fun i => val i n (c i)) (val n n x))

theorem ex_succ {w : ℕ → ℕ → κ → ℝ} (val : ℕ → ℕ → κ → K) {n : ℕ}
    (h1 : ∀ i j, i < n+1 → j < n+1 → ∑ x, w i j x = 1)
    (f : Matrix (Fin (n+1)) (Fin (n+1)) K → ℝ) :
    ex w (n+1) (fun ω => f (mat val (n+1) ω)) = ex w n fun ω => stepEx w val n f (mat val n ω) := by
  have hlast : ∑ c : Fin n → κ, wt (fun j : Fin n => w n j) c = 1 :=
    wt_sum fun j => h1 n j (by omega) (by omega)
  unfold ex
  rw [← Equiv.sum_comp (cutEquiv n).symm]
  simp only [mat_succ]
  rw [Fintype.sum_prod_type]
  have e : ∀ (p : (Fin n → Fin n → κ) × ((Fin n → κ) × κ)) (d : Fin n → κ),
      (∏ i : Fin (n+1), ∏ j : Fin (n+1), w i j ((cutEquiv n).symm (p, d) i j)) =
        ((∏ i : Fin n, ∏ j : Fin n, w i j (p.1 i j)) * (wt (fun i : Fin n => w i n) p.2.1 * w n n p.2.2))
          * wt (fun j : Fin n => w n j) d := by
    intro p d
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.prod_univ_castSucc, cutEquiv, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc,
      Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [prod_mul_distrib]
    simp only [wt]
    ring
  simp only [e]
  have g : ∀ (p : (Fin n → Fin n → κ) × ((Fin n → κ) × κ)) (d : Fin n → κ),
      f (adj (mat val n fun i j => (cutEquiv n).symm (p, d) i.castSucc j.castSucc)
        (fun i => val i n ((cutEquiv n).symm (p, d) i.castSucc (Fin.last n)))
        (val n n ((cutEquiv n).symm (p, d) (Fin.last n) (Fin.last n)))) =
      f (adj (mat val n p.1) (fun i => val i n (p.2.1 i)) (val n n p.2.2)) := by
    intro p d
    simp only [cutEquiv, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, Fin.snoc_last]
  simp only [g]
  have s : ∀ p : (Fin n → Fin n → κ) × ((Fin n → κ) × κ),
      ∑ d : Fin n → κ, ((∏ i : Fin n, ∏ j : Fin n, w i j (p.1 i j)) *
        (wt (fun i : Fin n => w i n) p.2.1 * w n n p.2.2)) * wt (fun j : Fin n => w n j) d *
          f (adj (mat val n p.1) (fun i => val i n (p.2.1 i)) (val n n p.2.2)) =
        (∏ i : Fin n, ∏ j : Fin n, w i j (p.1 i j)) *
        (wt (fun i : Fin n => w i n) p.2.1 * (w n n p.2.2 *
          f (adj (mat val n p.1) (fun i => val i n (p.2.1 i)) (val n n p.2.2)))) := by
    intro p
    rw [← sum_mul, ← mul_sum, hlast]; ring
  simp only [s]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only
  rw [← mul_sum, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  simp only
  rw [← mul_sum]

end FiniteMath.SymmBias
