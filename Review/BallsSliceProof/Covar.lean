module

public import Review.BallsSliceProof.Orbit
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # The covariance after fixing the group totals and the row sums -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsSlice
open Finset
open BallsNormal (lam chi lam_pos lam_sum orthogonal res coef Nonaffine)
open scoped Classical

variable {S Γ : Type} [Fintype S] {r : S → Γ}

def size (r : S → Γ) (i : S) : ℕ := #{j | r j = r i}
lemma size_pos (i : S) : (0 : ℝ) < size r i := by exact_mod_cast card_pos.2 ⟨i, by simp⟩
def share (r : S → Γ) (i : S) (x : Finset S) : ℝ := (#{j ∈ x | r j = r i} : ℝ) / size r i
def ind (i : S) (x : Finset S) : ℝ := if i ∈ x then 1 else 0
/-- The bit less its mean in the group. -/
def dev (r : S → Γ) (i : S) (x : Finset S) : ℝ := ind i x - share r i x

lemma share_inv (i : S) : Inv r (share r i) := fun x y e => by unfold share; rw [e]
lemma share_eq (i : S) (x : Finset S) : share r i x = (∑ j with r j = r i, ind j x) / size r i := by
  unfold share ind; congr 1
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]; congr 1
  congr 1; ext j; simp [and_comm]
lemma ind_unit (i : S) (x : Finset S) : 0 ≤ ind i x ∧ ind i x ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma share_unit (i : S) (x : Finset S) : 0 ≤ share r i x ∧ share r i x ≤ 1 := by
  unfold share
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  unfold size; exact_mod_cast card_le_card fun j hj => by simp at hj ⊢; exact hj.2
lemma dev_abs (i : S) (x : Finset S) : |dev r i x| ≤ 1 := by
  unfold dev; rw [abs_le]; have := ind_unit i x; have := share_unit (r := r) i x; constructor <;> linarith

lemma ind_swap {p : ℝ} {F : Finset S → ℝ} (hF : Inv r F) {i j : S} (e : r i = r j) :
    ∑ x, lam p x * (F x * ind j x) = ∑ x, lam p x * (F x * ind i x) := by
  have rs : ∀ k, r (Equiv.swap i j k) = r k := by
    intro k
    by_cases hu : k = i
    · rw [hu, Equiv.swap_apply_left, e]
    by_cases hv : k = j
    · rw [hv, Equiv.swap_apply_right, e]
    · rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  rw [← Equiv.sum_comp (push (Equiv.swap i j))]
  refine sum_congr rfl fun x _ => ?_
  rw [lam_push, hF _ _ (push_like rs x).symm]
  unfold ind; simp only [mem_push, Equiv.symm_swap, Equiv.swap_apply_right]

lemma dev_mean {p : ℝ} {F : Finset S → ℝ} (hF : Inv r F) (i : S) : ∑ x, lam p x * (F x * dev r i x) = 0 := by
  have e : ∑ x, lam p x * (F x * share r i x) = ∑ x, lam p x * (F x * ind i x) := by
    have : ∀ x, lam p x * (F x * share r i x) = (∑ j with r j = r i, lam p x * (F x * ind j x)) / size r i := fun x => by
      rw [share_eq, mul_div_assoc', mul_div_assoc', mul_sum, mul_sum]
    rw [sum_congr rfl fun x _ => this x, ← sum_div, sum_comm, sum_congr rfl fun j hj => ind_swap hF (mem_filter.1 hj).2.symm, sum_const,
      nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (size_pos i).ne'
  unfold dev
  simp only [mul_sub, sum_sub_distrib, e, sub_self]

/-- A combination of the deviations. -/
def comb (r : S → Γ) (a : S → ℝ) (x : Finset S) : ℝ := ∑ i, a i * dev r i x

/-- The coefficient less its mean in the group. -/
def cen (r : S → Γ) (a : S → ℝ) (i : S) : ℝ := a i - (∑ j with r j = r i, a j) / size r i

lemma mean_swap (a b : S → ℝ) : ∑ i, a i * ((∑ j with r j = r i, b j) / size r i) = ∑ j, ((∑ i with r i = r j, a i) / size r j) * b j := by
  simp only [mul_div_assoc', mul_sum, div_mul_eq_mul_div, sum_mul, sum_div]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  by_cases e : r i = r j
  · rw [ite_eq_left e, ite_eq_left e.symm]; unfold size; rw [e]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

lemma comb_eq (a : S → ℝ) (x : Finset S) : comb r a x = ∑ i, cen r a i * ind i x := by
  unfold comb dev cen
  simp only [share_eq, mul_sub, sum_sub_distrib, sub_mul]
  rw [mean_swap a fun j => ind j x]

lemma cen_sum (a : S → ℝ) : ∑ i, cen r a i = 0 := by
  unfold cen
  rw [sum_sub_distrib]
  have := mean_swap (r := r) (fun _ => 1) a
  simp only [one_mul] at this
  rw [this, sub_eq_zero]
  refine sum_congr rfl fun j _ => ?_
  have : (∑ i with r i = r j, (1 : ℝ)) = size r j := by simp [size]
  rw [this, div_self (size_pos j).ne', one_mul]

lemma comb_square {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (a : S → ℝ) :
    ∑ x, lam p x * comb r a x ^ 2 = p * (1 - p) * ∑ i, cen r a i ^ 2 := by
  have q0 : 0 < 1 - p := by linarith
  have e : ∀ x, comb r a x = Real.sqrt (p * (1 - p)) * ∑ i, cen r a i * chi p {i} x := by
    intro x
    rw [comb_eq, mul_sum]
    calc _ = ∑ i, (p * cen r a i + Real.sqrt (p * (1 - p)) * (cen r a i * chi p {i} x)) := by
          refine sum_congr rfl fun i _ => ?_
          unfold ind; rw [bit_eq p0 p1]; ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, cen_sum, mul_zero, zero_add]
  have e2 : ∀ x, lam p x * comb r a x ^ 2 = p * (1 - p) * ∑ i, ∑ j, cen r a i * cen r a j * (lam p x * (chi p {i} x * chi p {j} x)) := by
    intro x
    rw [e, mul_pow, Real.sq_sqrt (by positivity), sq, sum_mul_sum, mul_left_comm, mul_sum]
    congr 1; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun x _ => e2 x, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single i]
  · rw [← mul_sum, orthogonal p0 p1]; simp [sq]
  · intro j _ hj; rw [← mul_sum, orthogonal p0 p1, ite_eq_right (by simpa using hj.symm), mul_zero]
  · simp

lemma cen_bound {K : ℕ} (hK : ∀ i, size r i ≤ K + 1) {Z : Finset S} (hZ : ∀ i, ∃ z ∈ Z, r z = r i) {a : S → ℝ} (ha : ∀ z ∈ Z, a z = 0) :
    ∑ i, a i ^ 2 ≤ 2 * (K + 2) * ∑ i, cen r a i ^ 2 := by
  have hz : ∀ g : Set.range r, ∃ z ∈ Z, r z = g := by rintro ⟨_, i, rfl⟩; exact hZ i
  choose z hz1 hz2 using hz
  let u : S → S := fun i => z ⟨r i, i, rfl⟩
  have u1 : ∀ i, a (u i) = 0 := fun i => ha _ (hz1 _)
  have u2 : ∀ i, r (u i) = r i := fun i => hz2 _
  have e : ∀ i, a i = cen r a i - cen r a (u i) := by
    intro i; unfold cen size; rw [u1, u2]; ring
  have b : ∑ i, cen r a (u i) ^ 2 ≤ (K + 1) * ∑ i, cen r a i ^ 2 := by
    rw [← sum_fiberwise univ u, mul_sum]
    refine sum_le_sum fun w _ => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
    gcongr
    have : #{i | u i = w} ≤ size r w := card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; rw [← hi, u2]
    exact_mod_cast this.trans (hK w)
  calc _ ≤ ∑ i, (2 * cen r a i ^ 2 + 2 * cen r a (u i) ^ 2) := sum_le_sum fun i _ => by
        rw [e i]; nlinarith [sq_nonneg (cen r a i + cen r a (u i))]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

variable {h : ℕ} {p : ℝ} {f : ℕ → ℝ}

/-- The score less its mean given the totals. -/
def resid (h : ℕ) (p : ℝ) (f : ℕ → ℝ) (r : S → Γ) (I x : Finset S) : ℝ := cell h p f I x - psi h p f r I x

lemma cell_abs {M : ℝ} (hM : ∀ t ≤ h, |res h p f t| ≤ M) {I : Finset S} (hI : #I = h) (x : Finset S) : |cell h p f I x| ≤ M :=
  hM _ (by rw [← hI]; exact card_le_card inter_subset_left)

lemma like_card {I J : Finset S} (e : Like r I J) : #J = #I := by
  rw [card_eq_sum_card_fiberwise (f := r) (t := univ.image r) fun _ _ => by simp,
    card_eq_sum_card_fiberwise (s := I) (f := r) (t := univ.image r) fun _ _ => by simp]
  exact sum_congr rfl fun o _ => (e o).symm

lemma resid_abs {M : ℝ} (hM : ∀ t ≤ h, |res h p f t| ≤ M) {I : Finset S} (hI : #I = h) (x : Finset S) : |resid h p f r I x| ≤ 2 * M := by
  have a := cell_abs (S := S) hM hI x
  have b : |psi h p f r I x| ≤ M := by
    unfold psi
    rw [abs_div, abs_of_pos (prof_pos r I), div_le_iff₀ (prof_pos r I)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun J hJ => cell_abs hM ((like_card (mem_filter.1 hJ).2).trans hI) x).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  unfold resid; exact (abs_sub _ _).trans (by linarith)

lemma resid_mean {F : Finset S → ℝ} (hF : Inv r F) (I : Finset S) : ∑ x, lam p x * (F x * resid h p f r I x) = 0 := by
  unfold resid
  simp only [mul_sub, sum_sub_distrib, psi_mean hF, sub_self]

lemma resid_dev (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) {I : Finset S} (hI : #I = h) (i : S) :
    ∑ x, lam p x * (resid h p f r I x * dev r i x) = 0 := by
  have a : ∑ x, lam p x * (share r i x * resid h p f r I x) = 0 := resid_mean (share_inv i) I
  have b : ∑ x, lam p x * (cell h p f I x * ind i x) = 0 := cell_bit p0 p1 hf hI i
  have c : ∑ x, lam p x * (psi h p f r I x * ind i x) = 0 := by
    have : ∀ x, lam p x * (psi h p f r I x * ind i x) = (∑ J with Like r I J, lam p x * (cell h p f J x * ind i x)) / #{J | Like r I J} := by
      intro x; unfold psi; rw [div_mul_eq_mul_div, mul_div_assoc', sum_mul, mul_sum]
    have c0 : ∀ J, Like r I J → ∑ x, lam p x * (cell h p f J x * ind i x) = 0 := fun J e => cell_bit p0 p1 hf ((like_card e).trans hI) i
    rw [sum_congr rfl fun x _ => this x, ← sum_div, sum_comm, sum_eq_zero fun J hJ => c0 J (mem_filter.1 hJ).2, zero_div]
  have e : ∀ x, lam p x * (resid h p f r I x * dev r i x) =
      lam p x * (cell h p f I x * ind i x) - lam p x * (psi h p f r I x * ind i x) - lam p x * (share r i x * resid h p f r I x) := by
    intro x; unfold resid dev; ring
  rw [sum_congr rfl fun x _ => e x, sum_sub_distrib, sum_sub_distrib, a, b, c]; ring

lemma resid_cov (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) {I J : Finset S} (hI : #I = h) (hJ : #J = h) :
    ∑ x, lam p x * (resid h p f r I x * resid h p f r J x) =
      BallsGumbel.rho h p f #(I ∩ J) - ∑ x, lam p x * (psi h p f r I x * psi h p f r J x) := by
  have a := cell_cov p0 p1 hf hI hJ
  have b := psi_mean (h := h) (p := p) (f := f) (psi_inv (h := h) (p := p) (f := f) (r := r) I) J
  have c := psi_mean (h := h) (p := p) (f := f) (psi_inv (h := h) (p := p) (f := f) (r := r) J) I
  have e : ∀ x, lam p x * (resid h p f r I x * resid h p f r J x) = lam p x * (cell h p f I x * cell h p f J x) -
      lam p x * (psi h p f r I x * cell h p f J x) - lam p x * (psi h p f r J x * cell h p f I x) + lam p x * (psi h p f r I x * psi h p f r J x) := by
    intro x; unfold resid; ring
  rw [sum_congr rfl fun x _ => e x, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, a, ← b, ← c]
  have : ∑ x, lam p x * (psi h p f r J x * psi h p f r I x) = ∑ x, lam p x * (psi h p f r I x * psi h p f r J x) :=
    sum_congr rfl fun x _ => by ring
  rw [this]; ring

/-- A law on words close to independent bits. -/
structure Near (p δ : ℝ) (r : S → Γ) (m θ : Finset S → ℝ) : Prop where
  eq : ∀ x, m x = lam p x * θ x
  inv : Inv r θ
  close : ∀ x, |θ x - 1| ≤ δ

variable {m θ : Finset S → ℝ} {δ : ℝ}

lemma near_sum (p0 : 0 < p) (p1 : p < 1) (H : Near p δ r m θ) {F : Finset S → ℝ} {B : ℝ} (hB : ∀ x, |F x| ≤ B) :
    |∑ x, m x * F x - ∑ x, lam p x * F x| ≤ δ * B := by
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ x, |m x * F x - lam p x * F x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, lam p x * (δ * B) := by
        refine sum_le_sum fun x _ => ?_
        have : m x * F x - lam p x * F x = lam p x * ((θ x - 1) * F x) := by rw [H.eq]; ring
        rw [this, abs_mul, abs_of_pos (lam_pos p0 p1 x), abs_mul]
        have := lam_pos p0 p1 x
        have d0 : 0 ≤ δ := (abs_nonneg _).trans (H.close x)
        gcongr
        exacts [H.close x, hB x]
    _ = _ := by rw [← sum_mul, lam_sum, one_mul]

/-- The projection off the retained bits. -/
theorem project (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) (H : Near p δ r m θ) (hδ : δ ≤ 1 / 2) {K : ℕ} (hK : ∀ i, size r i ≤ K + 1)
    {Z : Finset S} (hZ : ∀ i, ∃ z ∈ Z, r z = r i) {M : ℝ} (hM : ∀ t ≤ h, |res h p f t| ≤ M) {I : Finset S} (hI : #I = h) :
    ∃ a : S → ℝ, (∀ z ∈ Z, a z = 0) ∧ (∀ i, i ∉ Z → ∑ x, m x * ((resid h p f r I x - comb r a x) * dev r i x) = 0) ∧
      ∑ x, m x * comb r a x ^ 2 ≤ Fintype.card S * (2 * M * δ) ^ 2 * (4 * (K + 2) / (p * (1 - p))) := by
  have q0 : 0 < 1 - p := by linarith
  have s0 : 0 < p * (1 - p) := by positivity
  set κ : ℝ := p * (1 - p) / (4 * (K + 2)) with hκ
  have κ0 : 0 < κ := by positivity
  have coer : ∀ a : S → ℝ, (∀ z ∈ Z, a z = 0) → κ * ∑ i, a i ^ 2 ≤ ∑ x, m x * comb r a x ^ 2 := by
    intro a ha
    have b1 := cen_bound hK hZ ha
    have b2 := comb_square (r := r) p0 p1 a
    have b3 : 1 / 2 * ∑ x, lam p x * comb r a x ^ 2 ≤ ∑ x, m x * comb r a x ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [H.eq]
      have := (abs_le.1 (H.close x)).1
      have := lam_pos p0 p1 x
      have : 1 / 2 * lam p x ≤ lam p x * θ x := by nlinarith
      nlinarith [sq_nonneg (comb r a x)]
    refine le_trans ?_ b3
    rw [b2]
    calc κ * ∑ i, a i ^ 2 ≤ κ * (2 * (K + 2) * ∑ i, cen r a i ^ 2) := by gcongr
      _ = _ := by rw [hκ]; field_simp; ring
  let R := {i // i ∉ Z}
  let ext : (R → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun a i => if hi : i ∉ Z then a ⟨i, hi⟩ else 0
      map_add' := fun a b => by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c a => by funext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }
  have ext0 : ∀ a, ∀ z ∈ Z, ext a z = 0 := fun a z hz => dite_eq_right (not_not.2 hz)
  have ext1 : ∀ a (i : R), ext a i.1 = a i := fun a i => dite_eq_left i.2
  have esum : ∀ (a : R → ℝ) (F : S → ℝ), ∑ i, ext a i * F i = ∑ i : R, a i * F i.1 := by
    intro a F
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∉ Z)]
    rw [sum_eq_zero (s := univ.filter fun i => ¬ i ∉ Z) fun i hi => by rw [ext0 a i (not_not.1 (mem_filter.1 hi).2), zero_mul], add_zero]
    rw [sum_subtype (univ.filter fun i => i ∉ Z) (p := fun i => i ∉ Z) (by simp)]
    exact sum_congr rfl fun i _ => by rw [ext1]
  let T : (R → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun a i => ∑ x, m x * (comb r (ext a) x * dev r i.1 x)
      map_add' := fun a b => by
        funext i; simp only [Pi.add_apply, comb, map_add, add_mul, sum_add_distrib, mul_add]
      map_smul' := fun c a => by
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, comb, map_smul, mul_assoc, ← mul_sum]
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring }
  have quad : ∀ a b : R → ℝ, ∑ i : R, b i * T a i = ∑ x, m x * (comb r (ext a) x * comb r (ext b) x) := by
    intro a b
    change ∑ i : R, b i * ∑ x, m x * (comb r (ext a) x * dev r i.1 x) = _
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have := esum b fun i => m x * (comb r (ext a) x * dev r i x)
    rw [← this]
    have : comb r (ext b) x = ∑ i, ext b i * dev r i x := rfl
    rw [this, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 := quad a a
    rw [ha] at h1
    have h2 := coer (ext a) (ext0 a)
    have h3 : ∑ x, m x * comb r (ext a) x ^ 2 = 0 := by
      have : ∑ i : R, a i * (0 : R → ℝ) i = 0 := by simp
      rw [this] at h1; rw [h1]; exact sum_congr rfl fun x _ => by rw [sq]
    rw [h3] at h2
    have h4 : ∑ i, ext a i ^ 2 = 0 := le_antisymm (by nlinarith) (sum_nonneg fun _ _ => sq_nonneg _)
    funext i
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h4 i.1 (mem_univ _)
    rw [ext1] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 inj) fun i => ∑ x, m x * (resid h p f r I x * dev r i.1 x)
  refine ⟨ext a, ext0 a, fun i hi => ?_, ?_⟩
  · have := congrFun ha ⟨i, hi⟩
    change ∑ x, m x * (comb r (ext a) x * dev r i x) = ∑ x, m x * (resid h p f r I x * dev r i x) at this
    simp only [sub_mul, mul_sub, sum_sub_distrib, this, sub_self]
  · set b : R → ℝ := fun i => ∑ x, m x * (resid h p f r I x * dev r i.1 x) with hb
    set N := ∑ x, m x * comb r (ext a) x ^ 2 with hN
    have e1 : N = ∑ i : R, a i * b i := by
      rw [← ha, quad a a]; exact sum_congr rfl fun x _ => by rw [sq]
    have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
    have bb : ∀ i : R, |b i| ≤ 2 * M * δ := by
      intro i
      have := near_sum p0 p1 H (F := fun x => resid h p f r I x * dev r i.1 x) (B := 2 * M) fun x => by
        rw [abs_mul]
        calc _ ≤ 2 * M * 1 := mul_le_mul (resid_abs hM hI x) (dev_abs _ x) (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
      rw [resid_dev p0 p1 hf hI, sub_zero] at this
      linarith
    have e2 : ∑ i : R, a i ^ 2 = ∑ i, ext a i ^ 2 := by
      have := esum a fun i => ext a i
      simp only [ext1] at this
      simp only [sq]; exact this.symm
    have e3 : ∑ i : R, a i * b i ≤ κ / 2 * ∑ i : R, a i ^ 2 + (∑ _i : R, (2 * M * δ) ^ 2) / (2 * κ) := by
      rw [mul_sum, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have h1 : b i ^ 2 ≤ (2 * M * δ) ^ 2 := sq_le_sq' (abs_le.1 (bb i)).1 (abs_le.1 (bb i)).2
      have h2 : a i * b i ≤ κ / 2 * a i ^ 2 + b i ^ 2 / (2 * κ) := by
        have : 0 ≤ (κ * a i - b i) ^ 2 / (2 * κ) := by positivity
        have e : (κ * a i - b i) ^ 2 / (2 * κ) = κ / 2 * a i ^ 2 + b i ^ 2 / (2 * κ) - a i * b i := by field_simp; ring
        linarith
      refine h2.trans ?_
      gcongr
    have e4 := coer (ext a) (ext0 a)
    rw [← e2, ← hN] at e4
    have c1 : (∑ _i : R, (2 * M * δ) ^ 2) ≤ Fintype.card S * (2 * M * δ) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, card_univ]; gcongr; exact Fintype.card_subtype_le _
    have c2 : N ≤ (∑ _i : R, (2 * M * δ) ^ 2) / κ := by
      have : (∑ _i : R, (2 * M * δ) ^ 2) / κ = 2 * ((∑ _i : R, (2 * M * δ) ^ 2) / (2 * κ)) := by field_simp
      rw [this]; linarith
    refine c2.trans ?_
    calc _ ≤ (Fintype.card S * (2 * M * δ) ^ 2) / κ := by gcongr
      _ = _ := by rw [hκ]; field_simp

/-- The covariance on the slice. -/
theorem pair_cov (p0 : 0 < p) (p1 : p < 1) (hf : Nonaffine h f) (H : Near p δ r m θ) (hδ : δ ≤ 1 / 2) {K : ℕ} (hK2 : 2 ≤ K) (hK' : ∀ i, K ≤ size r i)
    {Z : Finset S} {M E : ℝ} (hM : ∀ t ≤ h, |res h p f t| ≤ M) {I J : Finset S} (hI : #I = h) (hJ : #J = h) {a b : S → ℝ}
    (ha0 : ∀ z ∈ Z, a z = 0) (hb0 : ∀ z ∈ Z, b z = 0)
    (ha : ∀ i, i ∉ Z → ∑ x, m x * ((resid h p f r I x - comb r a x) * dev r i x) = 0)
    (hb : ∀ i, i ∉ Z → ∑ x, m x * ((resid h p f r J x - comb r b x) * dev r i x) = 0)
    (na : ∑ x, m x * comb r a x ^ 2 ≤ E) (nb : ∑ x, m x * comb r b x ^ 2 ≤ E) :
    |∑ x, m x * ((resid h p f r I x - comb r a x) * (resid h p f r J x - comb r b x)) - BallsGumbel.rho h p f #(I ∩ J)| ≤
      δ * (2 * M * (2 * M)) + (h : ℝ) ^ 4 / (K * (K - 1)) + E := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
  have ortho : ∀ {F : Finset S → ℝ} {c : S → ℝ}, (∀ z ∈ Z, c z = 0) → (∀ i, i ∉ Z → ∑ x, m x * (F x * dev r i x) = 0) →
      ∑ x, m x * (F x * comb r c x) = 0 := by
    intro F c hc hF
    have : ∀ x, m x * (F x * comb r c x) = ∑ i, c i * (m x * (F x * dev r i x)) := fun x => by
      unfold comb; rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl fun x _ => this x, sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum]
    by_cases hi : i ∈ Z
    · rw [hc i hi, zero_mul]
    · rw [hF i hi, mul_zero]
  have o1 := ortho hb0 ha
  have o2 := ortho ha0 hb
  have m0 : ∀ x, 0 ≤ m x := fun x => by
    rw [H.eq]; have := (abs_le.1 (H.close x)).1
    exact mul_nonneg (lam_pos p0 p1 x).le (by linarith)
  have e : ∀ x, m x * ((resid h p f r I x - comb r a x) * (resid h p f r J x - comb r b x)) =
      m x * (resid h p f r I x * resid h p f r J x) - m x * (comb r a x * comb r b x) - m x * ((resid h p f r I x - comb r a x) * comb r b x) -
        m x * ((resid h p f r J x - comb r b x) * comb r a x) := fun x => by ring
  rw [sum_congr rfl fun x _ => e x, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, o1, o2, sub_zero, sub_zero]
  have n1 := near_sum p0 p1 H (F := fun x => resid h p f r I x * resid h p f r J x) (B := 2 * M * (2 * M)) fun x => by
    rw [abs_mul]; exact mul_le_mul (resid_abs hM hI x) (resid_abs hM hJ x) (abs_nonneg _) (by positivity)
  rw [resid_cov p0 p1 hf hI hJ] at n1
  have amgm : ∀ {w u v : Finset S → ℝ} {B : ℝ}, (∀ x, 0 ≤ w x) → ∑ x, w x * u x ^ 2 ≤ B → ∑ x, w x * v x ^ 2 ≤ B → |∑ x, w x * (u x * v x)| ≤ B := by
    intro w u v B hw hu hv
    calc _ ≤ ∑ x, |w x * (u x * v x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (w x * u x ^ 2 + w x * v x ^ 2) / 2 := by
          refine sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hw x), ← mul_add, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hw x)
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u x + v x), sq_nonneg (u x - v x)]
      _ ≤ _ := by rw [← sum_div, sum_add_distrib]; linarith
  have n2 := amgm (fun x => (lam_pos p0 p1 x).le) (psi_small p0 p1 hf hK2 hK' hI) (psi_small p0 p1 hf hK2 hK' hJ)
  have n3 := amgm m0 na nb
  rw [abs_le] at n1 n2 n3 ⊢
  constructor <;> linarith [n1.1, n1.2, n2.1, n2.2, n3.1, n3.2]

end BallsSlice
