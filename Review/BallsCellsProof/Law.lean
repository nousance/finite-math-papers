module

public import Review.BallsCellsProof.Param

@[expose] public section

/-! The conditional law of the counts is a sum over lattice points of the slice. -/

noncomputable section
namespace BallsCell
open Finset BallsNormal
open scoped Classical

variable {J G ι R : Type} [Fintype J] [Fintype G] [Fintype ι] [Fintype R]

/-- The number of trials in the class g. -/
def size (cl : J → G) (g : G) : ℕ := #{j | cl j = g}

/-- The mean number of trials in the cell i. -/
def mean (cl : J → G) (kd : ι → G) (q : ι → ℝ) (i : ι) : ℝ := size cl (kd i) * q i

variable (cl : J → G) (kd : ι → G) (ref : G → ι) (q : ι → ℝ) (A : R → ι → ℤ) (v : R → ℤ) (pv : R → ι)

/-- The offsets of the prescribed values from the means. -/
def off (r : R) : ℝ := v r - ∑ i, (A r i : ℝ) * mean cl kd q i

/-- The real counts with free coordinates y. -/
def point (y : Free kd ref pv → ℤ) (i : ι) : ℝ :=
  mean cl kd q i + lin kd ref A pv ((fun f => (y f : ℝ)) - fun f => mean cl kd q f.1) i +
    comp kd ref 0 (part kd ref A pv 0 (off cl kd q A v)) i

def pts : Finset (Free kd ref pv → ℤ) :=
  (Fintype.piFinset fun _ => Icc (0 : ℤ) (Fintype.card J)).filter fun y => ∀ i, 0 ≤ point cl kd ref q A v pv y i

def nat (y : Free kd ref pv → ℤ) (i : ι) : ℕ := ⌊point cl kd ref q A v pv y i⌋₊

variable {cl kd ref q A v pv}

lemma mean_class (hq : ∀ g, ∑ i with kd i = g, q i = 1) (g : G) : ∑ i with kd i = g, mean cl kd q i = size cl g := by
  unfold mean
  rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]), ← mul_sum, hq, mul_one]

lemma of_counts (h : Good kd ref A pv) (hq : ∀ g, ∑ i with kd i = g, q i = 1) {w : ι → ℝ}
    (h1 : ∀ g, ∑ i with kd i = g, w i = size cl g) (h2 : ∀ r, ∑ i, (A r i : ℝ) * w i = v r)
    {y : Free kd ref pv → ℤ} (hy : ∀ f, w f.1 = y f) : point cl kd ref q A v pv y = w := by
  have h3 := rebuild h (w := fun i => w i - mean cl kd q i) (T := 0) (e := off cl kd q A v)
    (fun g => by rw [sum_sub_distrib, h1, mean_class hq]; simp)
    (fun r => by simp only [mul_sub, sum_sub_distrib, h2, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]; rfl)
  rw [comp_add] at h3
  funext i
  have h4 := congrFun h3 i
  have h5 : (fun f : Free kd ref pv => w f.1 - mean cl kd q f.1) = (fun f => (y f : ℝ)) - fun f => mean cl kd q f.1 := by
    funext f; simp [hy f]
  rw [h5] at h4
  simp only [Pi.add_apply] at h4
  unfold point; linarith

lemma integral (h : Good kd ref A pv) (hq : ∀ g, ∑ i with kd i = g, q i = 1) (y : Free kd ref pv → ℤ) :
    ∃ m : ι → ℤ, (∀ i, point cl kd ref q A v pv y i = m i) ∧ (∀ g, ∑ i with kd i = g, m i = size cl g) ∧ ∀ r, ∑ i, A r i * m i = v r := by
  obtain ⟨e, he⟩ : ∃ e : R → ℝ, e = fun r => (v r : ℝ) - ∑ g, (A r (ref g) : ℝ) * size cl g := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = comp kd ref (fun g => (size cl g : ℝ)) (part kd ref A pv (fun f => (y f : ℝ)) e) := ⟨_, rfl⟩
  have int : ∀ i, ∃ m : ℤ, w i = m := by
    have p1 : ∀ i, ∃ m : ℤ, part kd ref A pv (fun f => (y f : ℝ)) e i = m := by
      intro i
      by_cases hi : i ≠ ref (kd i) ∧ ∀ r, pv r ≠ i
      · exact ⟨y ⟨i, hi⟩, part_free (A := A) (fun f => (y f : ℝ)) e ⟨i, hi⟩⟩
      · by_cases h1 : i = ref (kd i)
        · exact ⟨0, by rw [part_ref h _ _ h1]; simp⟩
        · have : ∃ r', pv r' = i := by by_contra h2; push Not at h2; exact hi ⟨h1, h2⟩
          obtain ⟨r, rfl⟩ := this
          refine ⟨v r - ∑ g, A r (ref g) * size cl g - ∑ f : Free kd ref pv, red kd ref A r f.1 * y f, ?_⟩
          rw [part_pv h, he]; push_cast; ring
    choose m hm using p1
    intro i
    refine ⟨m i + if i = ref (kd i) then (size cl (kd i) : ℤ) - ∑ j with kd j = kd i, m j else 0, ?_⟩
    rw [hw]; unfold comp; simp only [hm]; split_ifs <;> push_cast <;> ring
  choose m hm using int
  have c1 : ∀ g, ∑ i with kd i = g, w i = size cl g := fun g => by rw [hw]; exact comp_class h _ _ g
  have c2 : ∀ r, ∑ i, (A r i : ℝ) * w i = v r := by
    intro r; rw [hw, comp_constraint h, part_red h, he]; ring
  have hp : point cl kd ref q A v pv y = w := of_counts h hq c1 c2 fun f => by
    rw [hw]; unfold comp; rw [ite_eq_right f.2.1, part_free, add_zero]
  refine ⟨m, fun i => by rw [hp, hm], fun g => ?_, fun r => ?_⟩
  · have := c1 g; simp only [hm] at this; exact_mod_cast this
  · have := c2 r; simp only [hm] at this; exact_mod_cast this

lemma nat_eq (h : Good kd ref A pv) (hq : ∀ g, ∑ i with kd i = g, q i = 1) {y : Free kd ref pv → ℤ} (hy : ∀ i, 0 ≤ point cl kd ref q A v pv y i) :
    (∀ i, (nat cl kd ref q A v pv y i : ℝ) = point cl kd ref q A v pv y i) ∧
      (∀ g, ∑ i with kd i = g, nat cl kd ref q A v pv y i = size cl g) ∧
        ∀ r, ∑ i, A r i * (nat cl kd ref q A v pv y i : ℤ) = v r := by
  obtain ⟨m, h1, h2, h3⟩ := integral (cl := cl) (v := v) h hq y
  have e : ∀ i, (nat cl kd ref q A v pv y i : ℤ) = m i := by
    intro i
    have h0 := hy i
    unfold nat; rw [h1] at h0 ⊢
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast h0 : 0 ≤ m i)
    rw [hk]; simp
  refine ⟨fun i => ?_, fun g => ?_, fun r => ?_⟩
  · rw [h1, ← e]; simp
  · have := h2 g; simp only [← e] at this; exact_mod_cast this
  · simp only [e]; exact h3 r

lemma nat_le (h : Good kd ref A pv) (hq : ∀ g, ∑ i with kd i = g, q i = 1) {y : Free kd ref pv → ℤ} (hy : ∀ i, 0 ≤ point cl kd ref q A v pv y i) (i : ι) :
    nat cl kd ref q A v pv y i ≤ Fintype.card J := by
  have h1 := (nat_eq h hq hy).2.1 (kd i)
  have h2 : nat cl kd ref q A v pv y i ≤ ∑ j with kd j = kd i, nat cl kd ref q A v pv y j :=
    single_le_sum (f := nat cl kd ref q A v pv y) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)
  rw [h1] at h2
  exact h2.trans (card_le_univ _)

lemma mem_pts (h : Good kd ref A pv) (hq : ∀ g, ∑ i with kd i = g, q i = 1) {y : Free kd ref pv → ℤ} :
    y ∈ pts cl kd ref q A v pv ↔ ∀ i, 0 ≤ point cl kd ref q A v pv y i := by
  refine ⟨fun h => (mem_filter.1 h).2, fun hy => mem_filter.2 ⟨Fintype.mem_piFinset.2 fun f => ?_, hy⟩⟩
  have e : (nat cl kd ref q A v pv y f.1 : ℝ) = y f := by
    rw [(nat_eq h hq hy).1]; unfold point
    have h1 := lin_free (A := A) ((fun f => (y f : ℝ)) - fun f : Free kd ref pv => mean cl kd q f.1) f
    rw [h1]
    have h2 : comp kd ref 0 (part kd ref A pv 0 (off cl kd q A v)) f.1 = 0 := by
      unfold comp; rw [ite_eq_right f.2.1, part_free]; simp
    rw [h2]; simp
  have e2 : (nat cl kd ref q A v pv y f.1 : ℤ) = y f := by exact_mod_cast e
  have h3 := nat_le h hq hy f.1
  rw [mem_Icc]; omega

/-- The probability of an event of the counts, given the prescribed values of the constraints. -/
def cond (cl : J → G) (kd : ι → G) (q : ι → ℝ) (A : R → ι → ℤ) (v : R → ℤ) (E : (ι → ℕ) → Prop) : ℝ :=
  (∑ ω : J → ι with (∀ r, ∑ i, A r i * (times ω i : ℤ) = v r) ∧ E (times ω), chance cl kd q ω) /
    ∑ ω : J → ι with ∀ r, ∑ i, A r i * (times ω i : ℤ) = v r, chance cl kd q ω

lemma sum_chance (h : Good kd ref A pv) (hq0 : ∀ i, 0 < q i) (hq : ∀ g, ∑ i with kd i = g, q i = 1) (hcl : ∀ i, 0 < size cl (kd i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : (ι → ℕ) → Prop,
      ∑ ω : J → ι with (∀ r, ∑ i, A r i * (times ω i : ℤ) = v r) ∧ E (times ω), chance cl kd q ω =
        C * ∑ y ∈ pts cl kd ref q A v pv with E (nat cl kd ref q A v pv y), wt (mean cl kd q) (nat cl kd ref q A v pv) y := by
  obtain ⟨C, C0, hC⟩ := chance_counts cl kd hq0 hcl
  refine ⟨C, C0, fun E => ?_⟩
  have h1 : ∀ y ∈ (pts cl kd ref q A v pv).filter (fun y => E (nat cl kd ref q A v pv y)),
      C * wt (mean cl kd q) (nat cl kd ref q A v pv) y = ∑ ω : J → ι with times ω = nat cl kd ref q A v pv y, chance cl kd q ω := by
    intro y hy
    have hy := (mem_pts h hq).1 (mem_filter.1 hy).1
    rw [hC _ (nat_eq h hq hy).2.1]; rfl
  rw [mul_sum, sum_congr rfl h1, sum_sigma']
  symm
  refine sum_bij_ne_zero (fun x _ _ => x.2) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro x hx _
    have hx := mem_sigma.1 hx
    have hy := mem_filter.1 hx.1
    have ht := (mem_filter.1 hx.2).2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [ht]; exact (nat_eq h hq ((mem_pts h hq).1 hy.1)).2.2
    · rw [ht]; exact hy.2
  · rintro ⟨y, ω⟩ hx _ ⟨y', ω'⟩ hx' _ he
    simp only at he; subst he
    have hx := mem_sigma.1 hx
    have hx' := mem_sigma.1 hx'
    have t1 := (mem_filter.1 hx.2).2
    have t2 := (mem_filter.1 hx'.2).2
    have hy := (mem_pts h hq).1 (mem_filter.1 hx.1).1
    have hy' := (mem_pts h hq).1 (mem_filter.1 hx'.1).1
    simp only at t1 t2 hy hy'
    have key : ∀ (y : Free kd ref pv → ℤ), (∀ i, 0 ≤ point cl kd ref q A v pv y i) → ∀ f : Free kd ref pv, (nat cl kd ref q A v pv y f.1 : ℝ) = y f := by
      intro y hy f
      rw [(nat_eq h hq hy).1]; unfold point
      have h1 := lin_free (A := A) ((fun f => (y f : ℝ)) - fun f : Free kd ref pv => mean cl kd q f.1) f
      rw [h1]
      have h2 : comp kd ref 0 (part kd ref A pv 0 (off cl kd q A v)) f.1 = 0 := by
        unfold comp; rw [ite_eq_right f.2.1, part_free]; simp
      rw [h2]; simp
    have : y = y' := by
      funext f
      have a1 := key y hy f
      have a2 := key y' hy' f
      rw [← t1] at a1; rw [← t2] at a2
      rw [a1] at a2; exact_mod_cast a2
    subst this; rfl
  · intro ω hω hne
    obtain ⟨-, hA, hE⟩ := mem_filter.1 hω
    have hc : ∀ j, kd (ω j) = cl j := by by_contra h2; exact hne (by unfold chance; rw [ite_eq_right h2])
    have hs : ∀ g, ∑ i with kd i = g, times ω i = size cl g := by
      intro g
      unfold size
      rw [card_eq_sum_card_fiberwise (f := ω) (t := {i | kd i = g})]
      · refine sum_congr rfl fun i hi => ?_
        unfold times; congr 1; ext j
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun h3 => ⟨by rw [← hc, h3]; exact (mem_filter.1 hi).2, h3⟩, fun h3 => h3.2⟩
      · intro j hj; exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hc j).trans (mem_filter.1 (mem_coe.1 hj)).2⟩)
    have hp : point cl kd ref q A v pv (fun f => (times ω f.1 : ℤ)) = fun i => (times ω i : ℝ) :=
      of_counts h hq (fun g => by exact_mod_cast hs g) (fun r => by exact_mod_cast hA r) fun f => by simp
    have hn : nat cl kd ref q A v pv (fun f => (times ω f.1 : ℤ)) = times ω := by
      funext i; unfold nat; rw [hp]; simp
    refine ⟨⟨fun f => (times ω f.1 : ℤ), ω⟩, mem_sigma.2 ⟨mem_filter.2 ⟨(mem_pts h hq).2 fun i => by rw [hp]; positivity, by rw [hn]; exact hE⟩,
      mem_filter.2 ⟨mem_univ _, hn.symm⟩⟩, hne, rfl⟩

theorem cond_eq (h : Good kd ref A pv) (hq0 : ∀ i, 0 < q i) (hq : ∀ g, ∑ i with kd i = g, q i = 1) (hcl : ∀ i, 0 < size cl (kd i))
    (U : Set (ι → ℝ)) :
    cond cl kd q A v (fun k => (fun i => (k i : ℝ) - mean cl kd q i) ∈ U) =
      pc (mean cl kd q) (pts cl kd ref q A v pv) (nat cl kd ref q A v pv) U := by
  obtain ⟨C, C0, hC⟩ := sum_chance (cl := cl) (v := v) h hq0 hq hcl
  unfold cond pc
  have h2 := hC fun _ => True
  simp only [and_true, filter_true] at h2
  have h3 := hC fun k => (fun i => (k i : ℝ) - mean cl kd q i) ∈ U
  refine Eq.trans (congrArg₂ (· / ·) (Eq.trans (by congr!) h3) (Eq.trans (by congr!) h2)) ?_
  change _ / _ = _
  rw [mul_div_mul_left _ _ C0.ne']; rfl

end BallsCell
