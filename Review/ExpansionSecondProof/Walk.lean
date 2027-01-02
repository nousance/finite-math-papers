module

public import Review.ExpansionSecondProof.Lazy
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! # A random triangular representation -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open ZMod (stdAddChar)
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight)

variable {Q N : ℕ} {β : ℝ}

/-- Keep the coordinates below i. -/
def trunc {R : Type*} [Zero R] (w : Fin N → R) (i : ℕ) : Fin N → R :=
  fun j => if (j : ℕ) < i then w j else 0

variable [NeZero Q]

/-- The probability of the first i coordinates. -/
def pre (β : ℝ) (w : Fin N → ZMod Q) (i : ℕ) : ℝ := lazyProb β (trunc w i)

/-- The probability that the walk on the coordinates before i hits the value at i. -/
def step (β : ℝ) (w : Fin N → ZMod Q) (i : Fin N) : ℝ :=
  mass (weight fun _ : Fin N => lazy β) (test (trunc w i) · = w i)

/-- The coordinates at which the probability drops. -/
def free (β : ℝ) (w : Fin N → ZMod Q) : Finset (Fin N) :=
  univ.filter fun i => pre β w (i + 1) < (1 - β/4) * pre β w i

def term (β : ℝ) (w : Fin N → ZMod Q) (h : ZMod Q) (i : ℕ) : ℝ :=
  ∏ j, (1 - β * sn (h * trunc w i j))

theorem pre_eq (β : ℝ) (w : Fin N → ZMod Q) (i : ℕ) :
    Q * pre β w i = ∑ h, term β w h i := lazyProb_eq β (trunc w i)

theorem factor_nonneg (hβ : 0 ≤ β) (hβ' : β ≤ 1) (t : ZMod Q) : 0 ≤ 1 - β * sn t := by
  nlinarith [sn_nonneg t, sn_le_one t]

theorem term_nonneg (hβ : 0 ≤ β) (hβ' : β ≤ 1) (w : Fin N → ZMod Q) (h : ZMod Q) (i : ℕ) :
    0 ≤ term β w h i := prod_nonneg fun _ _ => factor_nonneg hβ hβ' _

theorem term_succ (β : ℝ) (w : Fin N → ZMod Q) (h : ZMod Q) (i : Fin N) :
    term β w h (i + 1) = term β w h i * (1 - β * sn (h * w i)) := by
  have : ∀ j : Fin N, 1 - β * sn (h * trunc w (i + 1) j) =
      (1 - β * sn (h * trunc w i j)) * if j = i then 1 - β * sn (h * w i) else 1 := by
    intro j
    unfold trunc
    rcases lt_trichotomy (j : ℕ) i with hj | hj | hj
    · have : j ≠ i := fun e => by rw [e] at hj; omega
      simp [hj, this, Nat.lt_succ_of_lt hj]
    · have : j = i := Fin.ext hj
      subst this
      simp
    · have h₁ : j ≠ i := fun e => by rw [e] at hj; omega
      have h₂ : ¬ (j : ℕ) < i := by omega
      have h₃ : ¬ (j : ℕ) < i + 1 := by omega
      simp [h₁, h₂, h₃]
  unfold term
  rw [prod_congr rfl fun j _ => this j, prod_mul_distrib, prod_ite_eq' univ i]
  simp

theorem step_eq (β : ℝ) (w : Fin N → ZMod Q) (i : Fin N) :
    Q * step β w i = ∑ h, (1 - 2 * sn (h * w i)) * term β w h i := by
  have h := inversion (weight fun _ : Fin N => lazy β) fun y => test (trunc w i) y - w i
  have h₁ (g : ZMod Q) : ∑ y : Fin N → Fin 5, ((weight (fun _ : Fin N => lazy β) y : ℝ) : ℂ) *
      stdAddChar (g * (test (trunc w i) y - w i)) =
      stdAddChar (-(g * w i)) * ((term β w g i : ℝ) : ℂ) := by
    have h₂ := trans_word (fun _ : Fin N => lazy β) (trunc w i) g
    simp only [phi_lazy, ← Complex.ofReal_prod] at h₂
    unfold term
    rw [← h₂, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp only [h₁, sub_eq_zero] at h
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.re_mul_ofReal, char_neg_re] at hr
  rw [Complex.natCast_re] at hr
  rw [step, hr]
  refine sum_congr rfl fun g _ => ?_
  unfold sn
  ring

theorem pre_succ (β : ℝ) (w : Fin N → ZMod Q) (i : Fin N) :
    pre β w (i + 1) = (1 - β/2) * pre β w i + β/2 * step β w i := by
  have hQ₀ : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  apply mul_left_cancel₀ hQ₀
  have : Q * ((1 - β/2) * pre β w i + β/2 * step β w i) =
      (1 - β/2) * (Q * pre β w i) + β/2 * (Q * step β w i) := by ring
  rw [this, pre_eq, pre_eq, step_eq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [term_succ]
  ring

theorem pre_nonneg (hβ : 0 ≤ β) (hβ' : β ≤ 1) (w : Fin N → ZMod Q) (i : ℕ) : 0 ≤ pre β w i :=
  mass_nonneg (Law.weight fun _ => law_lazy hβ hβ').nonneg _

theorem step_nonneg (hβ : 0 ≤ β) (hβ' : β ≤ 1) (w : Fin N → ZMod Q) (i : Fin N) :
    0 ≤ step β w i :=
  mass_nonneg (Law.weight fun _ => law_lazy hβ hβ').nonneg _

theorem pre_anti (hβ : 0 ≤ β) (hβ' : β ≤ 1) (w : Fin N → ZMod Q) {i j : ℕ} (hij : i ≤ j) :
    pre β w j ≤ pre β w i := by
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  suffices Q * pre β w j ≤ Q * pre β w i from le_of_mul_le_mul_left this hQ₀
  rw [pre_eq, pre_eq]
  refine sum_le_sum fun h _ => prod_le_prod₀ (fun _ _ => factor_nonneg hβ hβ' _) fun k _ => ?_
  unfold trunc
  by_cases hk : (k : ℕ) < i
  · simp [hk, hk.trans_le hij]
  · have := sn_nonneg (h * if (k : ℕ) < j then w k else 0)
    simp only [hk, ite_false, mul_zero, sn_zero, sub_zero]
    nlinarith

theorem trunc_all (w : Fin N → ZMod Q) : trunc w N = w := by
  funext j; simp [trunc]

theorem pre_all (β : ℝ) (w : Fin N → ZMod Q) : pre β w N = lazyProb β w := by
  rw [pre, trunc_all]

/-- At a nonfree coordinate the walk hits the next value often. -/
theorem step_ge (hβ : 0 < β) (hβ' : β ≤ 1) (w : Fin N → ZMod Q) {i : Fin N}
    (hi : i ∉ free β w) : lazyProb β w / 2 ≤ step β w i := by
  have h₁ : (1 - β/4) * pre β w i ≤ pre β w (i + 1) := by
    by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [pre_succ] at h₁
  have h₂ : lazyProb β w ≤ pre β w i := by
    rw [← pre_all]
    exact pre_anti hβ.le hβ' w i.2.le
  have h₃ : β/2 * (pre β w i / 2) ≤ β/2 * step β w i := by linarith
  have := le_of_mul_le_mul_left h₃ (by linarith)
  linarith

theorem lazyProb_le_pow (hβ : 0 ≤ β) (hβ' : β ≤ 1) (w : Fin N → ZMod Q) :
    lazyProb β w ≤ (1 - β/4) ^ (free β w).card := by
  have hb : 0 ≤ 1 - β/4 := by linarith
  have key : ∀ n, n ≤ N →
      pre β w n ≤ (1 - β/4) ^ ((free β w).filter fun i : Fin N => (i : ℕ) < n).card := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, filter_false, card_empty, pow_zero]
      exact mass_le_one (Law.weight fun _ => law_lazy hβ hβ') _
    | succ n ih =>
      intro hn
      let i : Fin N := ⟨n, by omega⟩
      have ih := ih (by omega)
      by_cases hi : i ∈ free β w
      · have hc : ((free β w).filter fun j : Fin N => (j : ℕ) < n + 1) =
            insert i ((free β w).filter fun j : Fin N => (j : ℕ) < n) := by
          ext j
          simp only [mem_filter, mem_insert, Fin.ext_iff, i]
          constructor
          · rintro ⟨h, h'⟩
            by_cases e : (j : ℕ) = n
            · exact Or.inl e
            · exact Or.inr ⟨h, by omega⟩
          · rintro (e | ⟨h, h'⟩)
            · have : j = i := Fin.ext e
              exact ⟨this ▸ hi, by omega⟩
            · exact ⟨h, by omega⟩
        rw [hc, card_insert_of_notMem (by simp [i]), pow_succ, mul_comm]
        exact (mem_filter.mp hi).2.le.trans (mul_le_mul_of_nonneg_left ih hb)
      · refine (pre_anti hβ hβ' w (Nat.le_succ n)).trans (ih.trans ?_)
        apply le_of_eq
        congr 2
        ext j
        simp only [mem_filter]
        refine and_congr_right fun hj => ⟨fun h => by omega, fun h => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact h
        · exact absurd (show i ∈ free β w from (Fin.ext h : j = i) ▸ hj) hi
  have := key N le_rfl
  rw [pre_all] at this
  convert this using 3
  ext j; simp

theorem one_div_le_lazyProb (hβ : 0 ≤ β) (hβ' : β ≤ 1) (w : Fin N → ZMod Q) :
    1 / Q ≤ lazyProb β w := by
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  rw [div_le_iff₀' hQ₀, lazyProb_eq]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun h : ZMod Q => ∏ i, (1 - β * sn (h * w i)))
    (fun h _ => prod_nonneg fun i _ => factor_nonneg hβ hβ' _) (mem_univ 0))
  simp

/-- The number of free coordinates is logarithmic in Q. -/
theorem card_free_le (hβ : 0 < β) (hβ' : β ≤ 1) (w : Fin N → ZMod Q) :
    (free β w).card * (β/4) ≤ Real.log Q := by
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have h := (one_div_le_lazyProb hβ.le hβ' w).trans (lazyProb_le_pow hβ.le hβ' w)
  have hb : 0 < 1 - β/4 := by linarith
  have h₂ : 1 - β/4 ≤ Real.exp (-(β/4)) := by linarith [Real.add_one_le_exp (-(β/4))]
  have h₃ : 1 / (Q : ℝ) ≤ Real.exp (-((free β w).card * (β/4))) := by
    refine h.trans ((pow_le_pow_left₀ hb.le h₂ _).trans_eq ?_)
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have h₄ := Real.log_le_log (by positivity) h₃
  rw [Real.log_exp, Real.log_div one_ne_zero hQ₀.ne', Real.log_one] at h₄
  linarith

/-! ## Fitting a set of coefficient rows -/

/-- The nonfree coordinates of w are the combinations of earlier coordinates prescribed by E. -/
def Fits {Q : ℕ} (F : Finset (Fin N)) (E : Fin N → Fin N → Fin 5) (w : Fin N → ZMod Q) : Prop :=
  ∀ i ∉ F, test (trunc w i) (E i) = w i

theorem mass_fits (hβ : 0 ≤ β) (hβ' : β ≤ 1) (w : Fin N → ZMod Q) (F : Finset (Fin N)) {s : ℝ}
    (hs : 0 ≤ s) (h : ∀ i ∉ F, s ≤ step β w i) :
    s ^ (N - F.card) ≤
      mass (weight fun _ : Fin N => weight fun _ : Fin N => lazy β) (Fits F · w) := by
  have hl := Law.weight (ι := Fin N) fun _ : Fin N => law_lazy hβ hβ'
  have h₁ := mass_forall (fun _ : Fin N => weight fun _ : Fin N => lazy β)
    (fun i y => i ∉ F → test (trunc w i) y = w i)
  have h₂ : mass (weight fun _ : Fin N => weight fun _ : Fin N => lazy β) (Fits F · w) =
      ∏ i, mass (weight fun _ : Fin N => lazy β) (fun y => i ∉ F → test (trunc w i) y = w i) :=
    h₁
  rw [h₂, ← prod_filter_mul_prod_filter_not univ (· ∈ F)]
  have h₃ : ∏ i ∈ univ.filter (· ∈ F), mass (weight fun _ : Fin N => lazy β)
      (fun y => i ∉ F → test (trunc w i) y = w i) = 1 := by
    refine prod_eq_one fun i hi => ?_
    have hi := (mem_filter.mp hi).2
    unfold mass
    simp only [hi, not_true_eq_false, false_imp_iff, ite_true]
    exact hl.sum_one
  rw [h₃, one_mul]
  have hc : (univ.filter fun i => i ∉ F).card = N - F.card := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
    simp
  rw [← hc, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => hs) fun i hi => ?_
  have hi := (mem_filter.mp hi).2
  refine (h i hi).trans_eq ?_
  exact mass_congr fun y => by simp [hi]

theorem fits_ext {Q : ℕ} {F : Finset (Fin N)} {E : Fin N → Fin N → Fin 5} {w w' : Fin N → ZMod Q}
    (h : Fits F E w) (h' : Fits F E w') (heq : ∀ i ∈ F, w i = w' i) : w = w' := by
  have key : ∀ n, ∀ i : Fin N, (i : ℕ) = n → w i = w' i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i hi
    by_cases hF : i ∈ F
    · exact heq i hF
    · rw [← h i hF, ← h' i hF]
      congr 1
      funext j
      unfold trunc
      split
      next hj => exact ih j (by omega) j rfl
      next => rfl
  funext i
  exact key i i rfl

/-- There are at most Q^|F| fitting vectors. -/
theorem card_fits_le (F : Finset (Fin N)) (E : Fin N → Fin N → Fin 5) :
    (univ.filter fun w : Fin N → ZMod Q => Fits F E w).card ≤ Q ^ F.card := by
  calc _ ≤ (univ : Finset (F → ZMod Q)).card := by
        refine card_le_card_of_injOn (fun w i => w i) (fun _ _ => mem_univ _) ?_
        intro w hw w' hw' he
        exact fits_ext (mem_filter.mp hw).2 (mem_filter.mp hw').2
          fun i hi => congrFun he ⟨i, hi⟩
    _ = _ := by simp [ZMod.card]

omit [NeZero Q] in
theorem fits_cast {Q' : ℕ} (hd : Q' ∣ Q) {F : Finset (Fin N)} {E : Fin N → Fin N → Fin 5}
    {w : Fin N → ZMod Q} (h : Fits F E w) :
    Fits F E (fun i => ZMod.castHom hd (ZMod Q') (w i)) := by
  intro i hi
  have := congrArg (ZMod.castHom hd (ZMod Q')) (h i hi)
  change test _ (E i) = ZMod.castHom hd (ZMod Q') (w i)
  rw [← this]
  simp only [test, map_sum, map_mul, map_intCast]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  unfold trunc
  split <;> simp

/-- Over a field the fitting vectors form a space of dimension at most |F|. -/
def fitSpace (p : ℕ) [Fact p.Prime] (F : Finset (Fin N)) (E : Fin N → Fin N → Fin 5) :
    Submodule (ZMod p) (Fin N → ZMod p) where
  carrier := {w | Fits F E w}
  add_mem' := by
    intro a b ha hb i hi
    rw [Pi.add_apply, ← ha i hi, ← hb i hi]
    simp only [test, ← sum_add_distrib, ← add_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold trunc
    split <;> simp
  zero_mem' := by
    intro i _
    simp [test, trunc]
  smul_mem' := by
    intro c a ha i hi
    rw [Pi.smul_apply, ← ha i hi]
    simp only [test, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold trunc
    split <;> simp [mul_assoc]

theorem finrank_fitSpace_le (p : ℕ) [Fact p.Prime] (F : Finset (Fin N))
    (E : Fin N → Fin N → Fin 5) :
    Module.finrank (ZMod p) (fitSpace p F E) ≤ F.card := by
  let f : fitSpace p F E →ₗ[ZMod p] (F → ZMod p) :=
    { toFun := fun w i => w.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro w w' h
    exact Subtype.ext (fits_ext w.2 w'.2 fun i hi => congrFun h ⟨i, hi⟩)
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa using this

end FiniteMath.SecondTerm
end
