module

public import Review.BallsCellsProof.Multi

@[expose] public section

/-! Coordinates on the slice of all counts with given class sizes and constraints. -/

noncomputable section
namespace BallsCell
open Finset BallsNormal
open scoped Classical

variable {J G ι R : Type} [Fintype J] [Fintype G] [Fintype ι] [Fintype R]

/-- The constraint matrix after elimination of the reference cells. -/
def red (kd : ι → G) (ref : G → ι) (A : R → ι → ℤ) (r : R) (i : ι) : ℤ := A r i - A r (ref (kd i))

abbrev Free (kd : ι → G) (ref : G → ι) (pv : R → ι) := {i : ι // i ≠ ref (kd i) ∧ ∀ r, pv r ≠ i}

variable (kd : ι → G) (ref : G → ι) (A : R → ι → ℤ) (pv : R → ι)

/-- The values off the reference cells. -/
def part (u : Free kd ref pv → ℝ) (e : R → ℝ) (i : ι) : ℝ :=
  if h : i ≠ ref (kd i) ∧ ∀ r, pv r ≠ i then u ⟨i, h⟩ else
    ∑ r, if pv r = i then e r - ∑ f : Free kd ref pv, (red kd ref A r f.1 : ℝ) * u f else 0

/-- The reference cells complete the class totals. -/
def comp (T : G → ℝ) (p : ι → ℝ) (i : ι) : ℝ := p i + if i = ref (kd i) then T (kd i) - ∑ j with kd j = kd i, p j else 0

variable {kd ref A pv}

structure Good (kd : ι → G) (ref : G → ι) (A : R → ι → ℤ) (pv : R → ι) : Prop where
  ref_kd : ∀ g, kd (ref g) = g
  minor : ∀ r r', red kd ref A r (pv r') = if r = r' then 1 else 0

lemma sum_ref (h : Good kd ref A pv) (F : ι → ℝ) : (∑ i, if i = ref (kd i) then F i else 0) = ∑ g, F (ref g) := by
  rw [← sum_filter]
  refine sum_nbij' kd ref (fun _ _ => mem_univ _) (fun g _ => mem_filter.2 ⟨mem_univ _, by rw [h.ref_kd]⟩) ?_ (fun g _ => h.ref_kd g) ?_
  · intro i hi; exact ((mem_filter.1 hi).2).symm
  · intro i hi; rw [← (mem_filter.1 hi).2]

lemma comp_class (h : Good kd ref A pv) (T : G → ℝ) (p : ι → ℝ) (g : G) : ∑ i with kd i = g, comp kd ref T p i = T g := by
  unfold comp
  rw [sum_add_distrib]
  have : ∑ i with kd i = g, (if i = ref (kd i) then T (kd i) - ∑ j with kd j = kd i, p j else 0) = T g - ∑ j with kd j = g, p j := by
    rw [sum_eq_single (ref g)]
    · rw [h.ref_kd, ite_eq_left rfl]
    · intro i hi hne
      have hi := (mem_filter.1 hi).2
      rw [ite_eq_right]; rw [hi]; exact hne
    · intro h2; exact (h2 (by simp [h.ref_kd])).elim
  rw [this]; ring

lemma sum_red (p : ι → ℝ) (r : R) :
    ∑ i, (red kd ref A r i : ℝ) * p i = ∑ i, (A r i : ℝ) * p i - ∑ g, (A r (ref g) : ℝ) * ∑ i with kd i = g, p i := by
  have : ∑ g, (A r (ref g) : ℝ) * ∑ i with kd i = g, p i = ∑ i, (A r (ref (kd i)) : ℝ) * p i := by
    rw [← sum_fiberwise (s := (univ : Finset ι)) (g := kd)]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  rw [this, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold red; push_cast; ring

lemma comp_constraint (h : Good kd ref A pv) (T : G → ℝ) (p : ι → ℝ) (r : R) :
    ∑ i, (A r i : ℝ) * comp kd ref T p i = ∑ i, (red kd ref A r i : ℝ) * p i + ∑ g, (A r (ref g) : ℝ) * T g := by
  unfold comp
  simp only [mul_add, mul_ite, mul_zero]
  rw [sum_add_distrib, sum_ref h, sum_red]
  simp only [h.ref_kd, mul_sub, sum_sub_distrib]; ring

lemma pv_inj (h : Good kd ref A pv) : Function.Injective pv := by
  intro r r' he
  have h1 := h.minor r r'
  rw [← he, h.minor r r] at h1
  by_contra hne; simp [hne] at h1

lemma pv_ref (h : Good kd ref A pv) (r : R) : pv r ≠ ref (kd (pv r)) := by
  intro he
  have h1 := h.minor r r
  unfold red at h1
  rw [← he] at h1; simp at h1

lemma part_free (u : Free kd ref pv → ℝ) (e : R → ℝ) (f : Free kd ref pv) : part kd ref A pv u e f.1 = u f := by
  unfold part; rw [dite_eq_left f.2]

lemma part_ref (h : Good kd ref A pv) (u : Free kd ref pv → ℝ) (e : R → ℝ) {i : ι} (hi : i = ref (kd i)) : part kd ref A pv u e i = 0 := by
  unfold part; rw [dite_eq_right (fun h2 => h2.1 hi)]
  refine sum_eq_zero fun r _ => ite_eq_right ?_
  rintro rfl; exact pv_ref h r hi

lemma part_pv (h : Good kd ref A pv) (u : Free kd ref pv → ℝ) (e : R → ℝ) (r : R) :
    part kd ref A pv u e (pv r) = e r - ∑ f : Free kd ref pv, (red kd ref A r f.1 : ℝ) * u f := by
  unfold part; rw [dite_eq_right (fun h2 => h2.2 r rfl), sum_eq_single r]
  · rw [ite_eq_left rfl]
  · intro r' _ hne; exact ite_eq_right fun he => hne (pv_inj h he)
  · intro h2; exact absurd (mem_univ _) h2

/-- The reduced row applied to a vector: free cells and one pivot. -/
lemma red_split (h : Good kd ref A pv) (p : ι → ℝ) (r : R) :
    ∑ i, (red kd ref A r i : ℝ) * p i = ∑ f : Free kd ref pv, (red kd ref A r f.1 : ℝ) * p f.1 + p (pv r) := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => i ≠ ref (kd i) ∧ ∀ r, pv r ≠ i)]
  congr 1
  · exact sum_subtype _ (by simp) _
  · rw [sum_eq_single (pv r)]
    · rw [h.minor, ite_eq_left rfl]; simp
    · intro i hi hne
      have hi := (mem_filter.1 hi).2
      by_cases h1 : i = ref (kd i)
      · have : red kd ref A r i = 0 := by unfold red; rw [← h1]; ring
        rw [this]; simp
      · have : ∃ r', pv r' = i := by by_contra h2; push Not at h2; exact hi ⟨h1, h2⟩
        obtain ⟨r', rfl⟩ := this
        rw [h.minor, ite_eq_right (fun he => hne (by rw [he]))]; simp
    · intro h2; exact absurd (mem_filter.2 ⟨mem_univ _, fun h3 => h3.2 r rfl⟩) h2

lemma part_red (h : Good kd ref A pv) (u : Free kd ref pv → ℝ) (e : R → ℝ) (r : R) :
    ∑ i, (red kd ref A r i : ℝ) * part kd ref A pv u e i = e r := by
  rw [red_split h, part_pv h]; simp only [part_free]; ring

/-- A vector with given class totals and constraint values is determined by its free coordinates. -/
lemma rebuild (h : Good kd ref A pv) {w : ι → ℝ} {T : G → ℝ} (hT : ∀ g, ∑ i with kd i = g, w i = T g) {e : R → ℝ}
    (he : ∀ r, ∑ i, (A r i : ℝ) * w i = e r + ∑ g, (A r (ref g) : ℝ) * T g) :
    w = comp kd ref T (part kd ref A pv (fun f => w f.1) e) := by
  have hr : ∀ r, ∑ i, (red kd ref A r i : ℝ) * w i = e r := by
    intro r; rw [sum_red, he]; simp only [hT]; ring
  have off : ∀ i, i ≠ ref (kd i) → part kd ref A pv (fun f => w f.1) e i = w i := by
    intro i hi
    by_cases h2 : ∀ r, pv r ≠ i
    · exact part_free (fun f : Free kd ref pv => w f.1) e ⟨i, hi, h2⟩
    · push Not at h2
      obtain ⟨r, rfl⟩ := h2
      rw [part_pv h, ← hr r, red_split h]; ring
  funext i
  unfold comp
  by_cases hi : i = ref (kd i)
  · rw [ite_eq_left hi, part_ref h _ _ hi, ← hT (kd i), zero_add, ← sum_sub_distrib, sum_eq_single i]
    · rw [part_ref h _ _ hi, sub_zero]
    · intro j hj hne
      have hj := (mem_filter.1 hj).2
      rw [off j (by rw [hj, ← hi]; exact hne), sub_self]
    · intro h2; exact (h2 (by simp)).elim
  · rw [ite_eq_right hi, off i hi, add_zero]

/-- The linear map from free coordinates to the slice. -/
def lin (kd : ι → G) (ref : G → ι) (A : R → ι → ℤ) (pv : R → ι) : (Free kd ref pv → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun u := comp kd ref 0 (part kd ref A pv u 0)
  map_add' u v := by
    have : part kd ref A pv (u + v) 0 = part kd ref A pv u 0 + part kd ref A pv v 0 := by
      funext i; unfold part
      simp only [Pi.add_apply, Pi.zero_apply]
      split_ifs with h
      · rfl
      · rw [← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
        split_ifs
        · simp only [mul_add, sum_add_distrib]; ring
        · simp
    rw [this]; funext i; unfold comp
    simp only [Pi.add_apply, Pi.zero_apply, sum_add_distrib]; split_ifs <;> ring
  map_smul' c u := by
    have : part kd ref A pv (c • u) 0 = c • part kd ref A pv u 0 := by
      funext i; unfold part
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      split_ifs with h
      · rfl
      · rw [mul_sum]; refine sum_congr rfl fun r _ => ?_
        split_ifs
        · rw [zero_sub, zero_sub, mul_neg, mul_sum]; congr 1; exact sum_congr rfl fun f _ => by ring
        · simp
    rw [this]; funext i; unfold comp
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, RingHom.id_apply, ← mul_sum]; split_ifs <;> ring

lemma part_add (u : Free kd ref pv → ℝ) (e : R → ℝ) : part kd ref A pv u e = part kd ref A pv u 0 + part kd ref A pv 0 e := by
  funext i; unfold part
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs with h
  · simp
  · rw [← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
    split_ifs
    · simp; ring
    · simp

lemma comp_add (u : Free kd ref pv → ℝ) (e : R → ℝ) :
    comp kd ref 0 (part kd ref A pv u e) = lin kd ref A pv u + comp kd ref 0 (part kd ref A pv 0 e) := by
  funext i
  change _ = comp kd ref 0 (part kd ref A pv u 0) i + _
  rw [part_add]; unfold comp
  simp only [Pi.add_apply, Pi.zero_apply, sum_add_distrib]; split_ifs <;> ring

lemma lin_free (u : Free kd ref pv → ℝ) (f : Free kd ref pv) : lin kd ref A pv u f.1 = u f := by
  change comp kd ref 0 (part kd ref A pv u 0) f.1 = _
  unfold comp; rw [ite_eq_right f.2.1, part_free, add_zero]

/-- The slice through the origin. -/
def slice (kd : ι → G) (A : R → ι → ℤ) : Set (ι → ℝ) :=
  {w | (∀ g, ∑ i with kd i = g, w i = 0) ∧ ∀ r, ∑ i, (A r i : ℝ) * w i = 0}

lemma lin_range (h : Good kd ref A pv) : Set.range (lin kd ref A pv) = slice kd A := by
  ext w; constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun g => comp_class h 0 _ g, fun r => ?_⟩
    change ∑ i, (A r i : ℝ) * comp kd ref 0 (part kd ref A pv u 0) i = 0
    rw [comp_constraint h, part_red h]; simp
  · rintro ⟨h1, h2⟩
    exact ⟨fun f => w f.1, (rebuild h (T := 0) (e := 0) h1 fun r => by rw [h2]; simp).symm⟩

lemma part_bound (h : Good kd ref A pv) {B P : ℝ} (hB : 1 ≤ B) (hP : 1 ≤ P) (hι : (Fintype.card ι : ℝ) ≤ P)
    (hA : ∀ r i, |(A r i : ℝ)| ≤ B) {u : Free kd ref pv → ℝ} {e : R → ℝ} {m c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hu : ∀ f, |u f| ≤ m) (he : ∀ r, |e r| ≤ c) (i : ι) :
    |comp kd ref 0 (part kd ref A pv u e) i| ≤ 2 * P * (c + 3 * B * P * m) := by
  have hF : (Fintype.card (Free kd ref pv) : ℝ) ≤ P :=
    le_trans (by exact_mod_cast Fintype.card_le_of_injective _ Subtype.val_injective) hι
  have h1 : ∀ i, |part kd ref A pv u e i| ≤ c + 3 * B * P * m := by
    intro i
    have b0 : 0 ≤ 3 * B * P * m := by positivity
    by_cases hi : i = ref (kd i)
    · rw [part_ref h _ _ hi]; simp; positivity
    by_cases h2 : ∀ r, pv r ≠ i
    · have := part_free (A := A) u e ⟨i, hi, h2⟩
      rw [this]
      have a1 := hu ⟨i, hi, h2⟩
      have : m ≤ 3 * B * P * m := by
        have : 1 ≤ 3 * B * P := by nlinarith
        nlinarith
      linarith
    · push Not at h2
      obtain ⟨r, rfl⟩ := h2
      rw [part_pv h]
      have a2 : |∑ f : Free kd ref pv, (red kd ref A r f.1 : ℝ) * u f| ≤ P * (2 * B * m) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * B * m) fun f _ => ?_).trans ?_)
        · rw [abs_mul]
          refine mul_le_mul ?_ (hu f) (abs_nonneg _) (by positivity)
          unfold red; push_cast
          exact (abs_sub _ _).trans (by have := hA r f.1; have := hA r (ref (kd f.1)); linarith)
        · rw [nsmul_eq_mul, card_univ]; exact mul_le_mul_of_nonneg_right hF (by positivity)
      have := he r
      refine (abs_sub _ _).trans ?_
      nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ B) (by linarith : 0 ≤ P)) hm]
  obtain ⟨b, hb⟩ : ∃ b, b = c + 3 * B * P * m := ⟨_, rfl⟩
  rw [← hb] at h1 ⊢
  have b0 : 0 ≤ b := by rw [hb]; positivity
  unfold comp
  simp only [Pi.zero_apply, zero_sub]
  have h3 : |if i = ref (kd i) then -∑ j with kd j = kd i, part kd ref A pv u e j else 0| ≤ P * b := by
    split_ifs
    · rw [abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b fun j _ => h1 j).trans ?_)
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hι) b0
      exact_mod_cast (card_filter_le _ _)
    · rw [abs_zero]; positivity
  refine (abs_add_le _ _).trans ?_
  have := h1 i
  nlinarith

end BallsCell
