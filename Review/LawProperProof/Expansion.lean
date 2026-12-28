module

public import Review.LawProperProof.Pairs
public import FiniteMath.FiniteLaw.Moving.Final

/-! Inclusion and exclusion over the patterns, near one law. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper

open Matrix Finset Filter Shannon JSS.Sparse JSS.Moving
open scoped Classical Topology

variable {m n k : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {F : Type*} [Field F] {a : ι → F}

/-- The expected number of patterns with `k` marked rows. -/
def expected (a : ι → F) (v : ι → ℝ) (k m n : ℕ) : ℝ :=
  Count.total (blockSize k) (blockLoss k) (blockWeight k (atom a v 0 ^ n) (blockSum a v n)) m k

def rectTail (a : ι → F) (v : ι → ℝ) (k m n : ℕ) : ℝ :=
  mass v (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m)

abbrev PatternSet (a : ι → F) (m k : ℕ) := {f : Row (Fin m) a // f ∈ patterns univ k}

theorem expected_eq (hs : ∑ i, w i = 1) (a : ι → F) (k m n : ℕ) :
    ∑ f : PatternSet a m k, mass w (fun X : Matrix (Fin m) (Fin n) ι => Hit f.val X) =
      expected a w k m n := by
  have h := colMass_sum (α := Fin m) (a := a) hs n k k le_rfl
  rw [Fintype.card_fin] at h
  unfold expected
  rw [← h,← sum_coe_sort (patterns (α := Fin m) (G := ratios a) univ k)]
  exact sum_congr rfl fun f _ => hit_mass f.val n

/-- The total weight of an event. -/
def tot {Ω : Type} [Fintype Ω] (v : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ x, if E x then v x else 0

theorem tot_eq {Ω : Type} [Fintype Ω] (v : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    tot v E = ∑ x, if E x then v x else 0 := by
  unfold tot
  apply sum_congr rfl
  intro x _
  by_cases h : E x
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]

/-- The mean distance between a count and the indicator of an event. -/
def spread {Ω : Type} [Fintype Ω] (v : Ω → ℝ) (N : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x, v x * |N x - if E x then 1 else 0|

/-- The number of events that hold. -/
def tally {Ω : Type} {L : Type*} [Fintype L] (E : L → Ω → Prop) (x : Ω) : ℝ := ∑ l, if E l x then 1 else 0

theorem spread_le {Ω : Type} {L : Type*} [Fintype Ω] [Fintype L] (v : Ω → ℝ) (hv : ∀ x, 0 ≤ v x)
    (E : L → Ω → Prop) (T : Ω → Prop) (hT : ∀ l x, E l x → T x) {β t : ℝ} (hβ : 0 ≤ β)
    (hpair : ∀ l l', l ≠ l' → tot v (fun x => E l x ∧ E l' x) ≤ β)
    (hrest : tot v (fun x => T x ∧ ¬∃ l, E l x) ≤ t) :
    spread v (tally E) T ≤ (Fintype.card L : ℝ)^2 * β + t := by
  rw [tot_eq] at hrest
  simp_rw [tot_eq] at hpair
  have point (x : Ω) : |tally E x - if T x then 1 else 0| ≤
      (∑ l, ∑ l', if l ≠ l' ∧ E l x ∧ E l' x then (1:ℝ) else 0) + if T x ∧ ¬∃ l, E l x then 1 else 0 := by
    have hd : 0 ≤ ∑ l, ∑ l', if l ≠ l' ∧ E l x ∧ E l' x then (1:ℝ) else 0 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
    by_cases hex : ∃ l, E l x
    · obtain ⟨l₀,hl₀⟩ := hex
      have hTx := hT l₀ x hl₀
      have h1 : tally E x - 1 = ∑ l', if l₀ ≠ l' ∧ E l₀ x ∧ E l' x then (1:ℝ) else 0 := by
        unfold tally
        rw [← add_sum_erase _ _ (mem_univ l₀),ite_eq_left hl₀,add_sub_cancel_left,
          ← add_sum_erase univ (fun l' => if l₀ ≠ l' ∧ E l₀ x ∧ E l' x then (1:ℝ) else 0) (mem_univ l₀)]
        simp only [ne_eq,not_true_eq_false,false_and,ite_false,zero_add]
        apply sum_congr rfl
        intro l hl
        simp [(ne_of_mem_erase hl).symm,hl₀]
      have h2 : 0 ≤ tally E x - 1 := by
        rw [h1]
        exact sum_nonneg fun _ _ => by split <;> norm_num
      rw [ite_eq_left hTx,abs_of_nonneg h2,h1,ite_eq_right (fun h => h.2 ⟨l₀,hl₀⟩),add_zero]
      exact single_le_sum (f := fun l => ∑ l', if l ≠ l' ∧ E l x ∧ E l' x then (1:ℝ) else 0)
        (fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num) (mem_univ l₀)
    · have h0 : tally E x = 0 := by
        unfold tally
        exact sum_eq_zero fun l _ => ite_eq_right fun h => hex ⟨l,h⟩
      rw [h0,zero_sub,abs_neg]
      by_cases hTx : T x
      · simp only [hTx,hex,not_false_eq_true,and_self,ite_true,abs_one]
        linarith
      · simp only [hTx,false_and,ite_false,abs_zero,add_zero]
        exact hd
  calc
    _ ≤ ∑ x, v x * ((∑ l, ∑ l', if l ≠ l' ∧ E l x ∧ E l' x then (1:ℝ) else 0) +
        if T x ∧ ¬∃ l, E l x then 1 else 0) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x) (hv x)
    _ = (∑ l, ∑ l', ∑ x, if l ≠ l' ∧ E l x ∧ E l' x then v x else 0) +
        ∑ x, if T x ∧ ¬∃ l, E l x then v x else 0 := by
      simp_rw [mul_add,sum_add_distrib,mul_sum,mul_ite,mul_one,mul_zero]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_comm]
    _ ≤ (∑ _l : L, ∑ _l' : L, β) + t := by
      refine add_le_add (sum_le_sum fun l _ => sum_le_sum fun l' _ => ?_) hrest
      by_cases h : l ≠ l'
      · simpa [h] using hpair l l' h
      · simpa [h] using hβ
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      ring

theorem spread_nonneg {Ω : Type} [Fintype Ω] {v : Ω → ℝ} (hv : ∀ x, 0 ≤ v x) (N : Ω → ℝ) (E : Ω → Prop) :
    0 ≤ spread v N E := sum_nonneg fun x _ => mul_nonneg (hv x) (abs_nonneg _)

/-- Pass from an event to a smaller one. -/
theorem spread_sub {Ω : Type} [Fintype Ω] {v : Ω → ℝ} (hv : ∀ x, 0 ≤ v x) (N : Ω → ℝ) {E D R : Ω → Prop}
    (h : ∀ x, E x ↔ D x ∨ R x) : spread v N D ≤ spread v N E + ∑ x, if R x then v x else 0 := by
  unfold spread
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have : |N x - if D x then 1 else 0| ≤ |N x - if E x then 1 else 0| + if R x then 1 else 0 := by
    have hx := h x
    by_cases d : D x
    · have e : E x := hx.mpr (Or.inl d)
      simp only [d,e,ite_true]
      exact le_add_of_nonneg_right (by split <;> norm_num)
    · by_cases r : R x
      · have e : E x := hx.mpr (Or.inr r)
        simp only [d,e,r,ite_true,ite_false,sub_zero]
        have := abs_add_le (N x - 1) 1
        simpa using this
      · have e : ¬E x := fun e => (hx.mp e).elim d r
        simp [d,e,r]
  refine (mul_le_mul_of_nonneg_left this (hv x)).trans_eq ?_
  rw [mul_add]
  simp only [mul_ite,mul_one,mul_zero]

theorem abs_mass_le {Ω : Type} {L : Type*} [Fintype Ω] [Fintype L] {v : Ω → ℝ} (hv : ∀ x, 0 ≤ v x)
    (E : L → Ω → Prop) (T : Ω → Prop) :
    |(∑ x, if T x then v x else 0) - ∑ l, ∑ x, if E l x then v x else 0| ≤ spread v (tally E) T := by
  have : (∑ x, if T x then v x else 0) - (∑ l, ∑ x, if E l x then v x else 0) =
      -∑ x, v x * (tally E x - if T x then 1 else 0) := by
    rw [sum_comm,← sum_sub_distrib,← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    unfold tally
    rw [mul_sub,mul_sum]
    simp only [mul_ite,mul_one,mul_zero]
    ring
  rw [this,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (hv x)]

/-- The patterns on the rows of a rectangle that a matrix satisfies. -/
def rowTally (a : ι → F) (k : ℕ) (X : Matrix (Fin m) (Fin n) ι) : ℝ :=
  tally (fun f : PatternSet a m k => fun X : Matrix (Fin m) (Fin n) ι => Hit f.val X) X

/-- A pattern on the rows or on the columns of a square. -/
def sideHit (l : Bool × PatternSet a n k) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  Hit l.2.val (if l.1 then Xᵀ else X)

def bothTally (a : ι → F) (k : ℕ) (X : Matrix (Fin n) (Fin n) ι) : ℝ :=
  tally (fun l : Bool × PatternSet a n k => sideHit l) X

theorem rect_error (hp : ∀ i, 0 < w i) {β t : ℝ} (hβ : 0 ≤ β)
    (hpair : ∀ f f' : PatternSet a m k, f ≠ f' →
      mass w (fun X : Matrix (Fin m) (Fin n) ι => Hit f.val X ∧ Hit f'.val X) ≤ β)
    (hrest : mass w (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m ∧ ¬Occurs a k X) ≤ t) :
    spread (weight w) (rowTally a k) (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m) ≤
      (Fintype.card (PatternSet a m k) : ℝ)^2 * β + t := by
  refine spread_le (weight w) (fun X => (weight_pos hp X).le)
    (fun f : PatternSet a m k => fun X : Matrix (Fin m) (Fin n) ι => Hit f.val X)
    (fun X => (X.map a).rank + k ≤ m) (fun f X hX => by
      simpa only [Fintype.card_fin] using hX.rank f.property) hβ hpair (le_trans (le_of_eq ?_) hrest)
  change mass w _ = mass w _
  congr 1
  funext X
  apply propext
  refine and_congr_right fun _ => not_congr ?_
  exact ⟨fun ⟨f,h⟩ => ⟨f.val,f.property,h⟩,fun ⟨f,h,h'⟩ => ⟨⟨f,h⟩,h'⟩⟩

theorem sideHit_rank {l : Bool × PatternSet a n k} {X : Matrix (Fin n) (Fin n) ι} (hX : sideHit l X)
    (hk : 0 < k) (hn : k+2 ≤ n) : (X.map a).rank + k ≤ n ∧ Minor (n-k) (X.map a) := by
  rcases l with ⟨u,f⟩
  cases u
  · have hX : Hit f.val X := hX
    exact ⟨by simpa only [Fintype.card_fin] using hX.rank f.property,hX.minor f.property hk hn⟩
  · have hX : Hit f.val Xᵀ := hX
    have h1 := hX.rank f.property
    have h2 := (hX.minor f.property hk hn).transpose
    rw [Matrix.transpose_map,Matrix.rank_transpose,Fintype.card_fin] at h1
    rw [Matrix.transpose_map,Matrix.transpose_transpose] at h2
    exact ⟨h1,h2⟩

theorem square_error (hp : ∀ i, 0 < w i) (hk : 0 < k) (hn : k+2 ≤ n)
    {β t : ℝ} (hβ : 0 ≤ β)
    (hsame : ∀ f f' : PatternSet a n k, f ≠ f' →
      mass w (fun X : Matrix (Fin n) (Fin n) ι => Hit f.val X ∧ Hit f'.val X) ≤ β)
    (hopp : ∀ f f' : PatternSet a n k,
      mass w (fun X : Matrix (Fin n) (Fin n) ι => Hit f.val X ∧ Hit f'.val Xᵀ) ≤ β)
    (hrest : mass w (fun X : Matrix (Fin n) (Fin n) ι =>
      ((X.map a).rank + k ≤ n ∧ Minor (n-k) (X.map a)) ∧ ¬(Occurs a k X ∨ Occurs a k Xᵀ)) ≤ t) :
    spread (weight w) (bothTally a k) (fun X : Matrix (Fin n) (Fin n) ι =>
        (X.map a).rank + k ≤ n ∧ Minor (n-k) (X.map a)) ≤
      (2 * Fintype.card (PatternSet a n k) : ℝ)^2 * β + t := by
  let L := Bool × PatternSet a n k
  have htr (D : Matrix (Fin n) (Fin n) ι → Prop) : mass w (fun X => D Xᵀ) = mass w D := mass_transpose D
  have hpair : ∀ l l' : L, l ≠ l' → mass w (fun X => sideHit l X ∧ sideHit l' X) ≤ β := by
    rintro ⟨u,f⟩ ⟨u',f'⟩ hne
    cases u <;> cases u'
    · exact hsame f f' fun e => hne (by rw [e])
    · exact hopp f f'
    · have : (fun X => sideHit (true,f) X ∧ sideHit (false,f') X) =
          fun X => Hit f'.val X ∧ Hit f.val Xᵀ := by
        funext X
        exact propext and_comm
      rw [this]
      exact hopp f' f
    · have := htr (fun X => Hit f.val X ∧ Hit f'.val X)
      exact this.le.trans (hsame f f' fun e => hne (by rw [e]))
  have h := spread_le (weight w) (fun X => (weight_pos hp X).le) (fun l : L => sideHit l)
    (fun X => (X.map a).rank + k ≤ n ∧ Minor (n-k) (X.map a)) (fun l X (hX : sideHit l X) => sideHit_rank hX hk hn)
    hβ hpair (t := t) (le_trans (le_of_eq (by
      change mass w _ = mass w _
      congr 1
      funext X
      apply propext
      refine and_congr_right fun _ => not_congr ?_
      constructor
      · rintro ⟨⟨u,f⟩,h⟩
        cases u
        · exact Or.inl ⟨f.val,f.property,h⟩
        · exact Or.inr ⟨f.val,f.property,h⟩
      · rintro (⟨f,h,h'⟩ | ⟨f,h,h'⟩)
        · exact ⟨(false,⟨f,h⟩),h'⟩
        · exact ⟨(true,⟨f,h⟩),h'⟩)) hrest)
  refine h.trans (le_of_eq ?_)
  simp [L,Fintype.card_prod]

/-- All four mean distances are at most `e`. -/
structure Good (a : ι → F) (v : ι → ℝ) (k n : ℕ) (e : ℝ) : Prop where
  rect_tail : ∀ m < n, spread (weight v) (rowTally a k)
    (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m) ≤ e
  rect_exact : ∀ m < n, spread (weight v) (rowTally a k)
    (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k = m) ≤ e
  square_tail : spread (weight v) (bothTally a k)
    (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k ≤ n ∧ Minor (n-k) (X.map a)) ≤ e
  square_exact : spread (weight v) (bothTally a k)
    (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k = n ∧ Minor (n-k) (X.map a)) ≤ e

theorem weight_nonneg {I J : Type} [Fintype I] [Fintype J] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (X : Matrix I J ι) : 0 ≤ weight v X := prod_nonneg fun _ _ => prod_nonneg fun _ _ => hv _

theorem rect_abs {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (T : Matrix (Fin m) (Fin n) ι → Prop) :
    |mass v T - expected a v k m n| ≤ spread (weight v) (rowTally a k) T := by
  rw [← expected_eq hs a k m n]
  exact abs_mass_le (weight_nonneg hv) (fun f : PatternSet a m k => fun X => Hit f.val X) T

theorem square_abs {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (T : Matrix (Fin n) (Fin n) ι → Prop) :
    |mass v T - 2 * expected a v k n n| ≤ spread (weight v) (bothTally a k) T := by
  have hsum : (∑ l : Bool × PatternSet a n k, mass v (sideHit l)) = 2 * expected a v k n n := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,← expected_eq hs a k n n,two_mul]
    congr 1
    exact sum_congr rfl fun f _ => mass_transpose (w := v)
      (fun X : Matrix (Fin n) (Fin n) ι => Hit f.val X)
  rw [← hsum]
  exact abs_mass_le (weight_nonneg hv) (fun l : Bool × PatternSet a n k => sideHit l) T

theorem occurs_label {X : Matrix (Fin n) (Fin n) ι} (h : occurs a k X) :
    Occurs a k X ∨ Occurs a k Xᵀ := by
  have main (Z : Matrix (Fin n) (Fin n) ι) (L : Multiplicity.RowLabel (ratios a) n k)
      (hL : Multiplicity.rowEvent L (Z.map a)) : Occurs a k Z := by
    rcases L with ⟨S,hS⟩ | P
    · exact occurs_of_rows S hS fun i hi => Or.inl fun j => hL j i hi
    · let s := Multiplicity.anchor P.1
      refine occurs_of_rows (P.1.val.erase s) (Multiplicity.card_erase_anchor P.1) fun i hi => Or.inr ?_
      exact ⟨s,notMem_erase _ _,Multiplicity.propMultiplier P i,fun j => hL j i (mem_of_mem_erase hi)⟩
  obtain ⟨⟨u,L⟩,h⟩ := h
  cases u
  · exact Or.inl (main X L (by simpa [Multiplicity.labelEvent] using h))
  · exact Or.inr (main Xᵀ L (by simpa [Multiplicity.labelEvent,Matrix.transpose_map] using h))

variable [Algebra ℚ F]

theorem complement_square (law : Law w) (two : Two w) (ha : Function.Injective a) (hk : 0 < k) :
    ∃ T : ℝ, 0 < T ∧ T < Exact.base a w k ∧ ∀ᶠ p in moving w,
      mass p.1 (fun X : Matrix (Fin p.2) (Fin p.2) ι =>
        ((X.map a).rank + k ≤ p.2 ∧ Minor (p.2-k) (X.map a)) ∧
          ¬(Occurs a k X ∨ Occurs a k Xᵀ)) ≤ T^p.2 := by
  by_cases flat : Flat w
  · exact complement_flat law two flat ha hk
  · have neq : Unequal w := by
      unfold Flat at flat
      push Not at flat
      obtain ⟨i,j,h1,h2,h3⟩ := flat
      exact ⟨i,j,h1,h2,h3⟩
    obtain ⟨T,hT,hTM,h⟩ := complement law neq hk a ha
    refine ⟨T,hT,hTM,?_⟩
    filter_upwards [tendsto_fst.eventually (eventually_positive w),h] with p hv hp
    exact (mass_mono hv.1 (fun X hX => ⟨hX.1.1,fun h => hX.2 (occurs_label h)⟩)).trans hp

theorem local_expansion (law : Law w) (two : Two w) (ha : Function.Injective a) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ B < Exact.base a w k ∧ ∀ᶠ p in moving w, Good a p.1 k p.2 (B^p.2) := by
  obtain ⟨q,hq,_,A,heq,hz,_,hprod,_⟩ := exists_specialization_multiplicative a (Fintype.card ι)
  have : Fact q.Prime := hq
  let b := fun i => PadicInt.toZMod (A i)
  have hb : Function.Injective b := fun i j h => ha ((heq i j).mp h)
  have ref : SameProducts a b := ⟨hz,hprod⟩
  obtain ⟨T₁,hT₁,hT₁M,h₁⟩ := complement_all law two ha hk
  obtain ⟨T₂,hT₂,hT₂M,h₂⟩ := complement_square law two ha hk
  have hM := law.base_pos a k
  have hM1 := base_small law two ha hk
  obtain ⟨U,hU,hUM⟩ := exists_between (drop_base law two ha k)
  have hU0 : 0 < U := (law.base_pos a _).trans hU
  have hnext := local_upper a ha law (Nat.succ_pos k) hU
  obtain ⟨M,hMl,hM1',hMs⟩ : ∃ M, Exact.base a w k < M ∧ M < 1 ∧ M^2 < Exact.base a w k := by
    have h : Continuous (fun z : ℝ => z^2) := by fun_prop
    have small : (Exact.base a w k)^2 < Exact.base a w k := by nlinarith
    have win : ∀ᶠ M : ℝ in 𝓝[>] (Exact.base a w k), Exact.base a w k < M ∧ M < 1 ∧
        M^2 < Exact.base a w k := by
      filter_upwards [eventually_mem_nhdsWithin,
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hM1,
        (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const small]
        with M h₁ h₂ h₃
      exact ⟨h₁,h₂,h₃⟩
    exact win.exists
  have hM0 := hM.trans hMl
  have c₀ : ∀ᶠ v in near w, Exact.base a v k < M :=
    ((continuous_base a k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hMl
  have c₁ : ∀ᶠ v in near w, Exact.base a v (k+1) < U :=
    ((continuous_base a (k+1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hU
  let s := max (max T₁ T₂) (max U (M^2))
  have hsM : s < Exact.base a w k := max_lt (max_lt hT₁M hT₂M) (max_lt hUM hMs)
  have hT₁s : T₁ ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hT₂s : T₂ ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hUs : U ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hMss : M^2 ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hs0 : 0 < s := hU0.trans_le hUs
  obtain ⟨B,hsB,hBM⟩ := exists_between hsM
  let R := Fintype.card (ratios a)
  let Q : ℝ := (M^(2*k))⁻¹
  have hQ : 1 ≤ Q := (one_le_inv₀ (pow_pos hM0 _)).mpr (pow_le_one₀ hM0.le hM1'.le)
  let D : ℝ := (2 * ((R:ℝ)+2)^k)^2 * Q + 2
  have habs := polynomial_absorption hs0.le hsB (C := D) (by unfold D; positivity) (4*k)
  refine ⟨B,hs0.trans hsB,hBM,?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_positive w),h₁,h₂,hnext,
    tendsto_fst.eventually c₀,tendsto_fst.eventually c₁,tendsto_snd.eventually habs,
    tendsto_snd.eventually (eventually_ge_atTop (2*k+2))] with p hv h₁ h₂ hnext c₀ c₁ hab hn
  rcases p with ⟨v,n⟩
  dsimp only at hv h₁ h₂ hnext c₀ c₁ hab hn ⊢
  have law' : Law v := ⟨fun i => (hv.1 i).le,hv.2⟩
  have hsn : 0 ≤ s^n := pow_nonneg hs0.le n
  have hUn : U^n ≤ s^n := pow_le_pow_left₀ hU0.le hUs n
  have hbU : Exact.base a v (k+1) ^ n ≤ s^n :=
    (pow_le_pow_left₀ (law'.base_pos a _).le c₁.le n).trans hUn
  have hcard (m : ℕ) (hm : m ≤ n) :
      (Fintype.card (PatternSet a m k) : ℝ) ≤ ((R:ℝ)+2)^k * ((n:ℝ)+1)^(2*k) := by
    have h2 : (Fintype.card (PatternSet a m k) : ℝ) ≤ (((R:ℝ)+2) * ((m:ℝ)+1)^2)^k := by
      rw [Fintype.card_coe]
      exact_mod_cast card_patterns (ratios a) m k
    refine h2.trans ?_
    rw [mul_pow,← pow_mul]
    have : (m:ℝ)+1 ≤ (n:ℝ)+1 := by
      have : (m:ℝ) ≤ n := by exact_mod_cast hm
      linarith
    gcongr
  let P : ℝ := ((n:ℝ)+1)^(4*k)
  have hP : 1 ≤ P := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hP2 : (((n:ℝ)+1)^(2*k))^2 = P := by rw [← pow_mul]; congr 1; ring
  have hR0 : 0 ≤ ((R:ℝ)+2)^k := by positivity
  -- a common bound for tails, with room for the next tail
  have room {x y t : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * (((R:ℝ)+2)^k * ((n:ℝ)+1)^(2*k))) (hy0 : 0 ≤ y)
      (hy : y ≤ Q * s^n) (ht : t ≤ s^n) : x^2 * y + t + s^n ≤ B^n := by
    refine le_trans ?_ hab
    have h1 : x^2 ≤ (2 * ((R:ℝ)+2)^k)^2 * P := by
      calc
        x^2 ≤ (2 * (((R:ℝ)+2)^k * ((n:ℝ)+1)^(2*k)))^2 := pow_le_pow_left₀ hx0 hx 2
        _ = _ := by rw [← hP2]; ring
    have h2 : x^2 * y ≤ ((2 * ((R:ℝ)+2)^k)^2 * P) * (Q * s^n) :=
      mul_le_mul h1 hy hy0 (by positivity)
    have h3 : s^n ≤ P * s^n := le_mul_of_one_le_left hsn hP
    calc
      _ ≤ ((2 * ((R:ℝ)+2)^k)^2 * P) * (Q * s^n) + P * s^n + P * s^n := by linarith
      _ = _ := by unfold D P; ring
  have hsQ : s^n ≤ Q * s^n := le_mul_of_one_le_left hsn hQ
  have next (m : ℕ) (hm : m ≤ n) : rectTail a v (k+1) m n ≤ s^n := by
    refine le_trans ?_ (hnext.trans hUn)
    have e := mass_submatrix (w := v) (Fin.castLEEmb hm) (Function.Embedding.refl (Fin n)) hv.1 hv.2
      (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + (k+1) ≤ m)
    have e' : mass v (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + (k+1) ≤ n) =
        Exact.tail a v (k+1) n := mass_eq v _
    unfold rectTail
    rw [← e,← e']
    apply mass_mono hv.1
    intro Y hY
    have := rank_top hm Y a
    change ((top hm Y).map a).rank + (k+1) ≤ m at hY
    omega
  have rect (m : ℕ) (hm : m < n) :
      spread (weight v) (rowTally a k) (fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m) +
        rectTail a v (k+1) m n ≤ B^n := by
    have h := rect_error (a := a) (k := k) (m := m) (n := n) hv.1 (β := s^n) hsn
      (fun f f' hne => (same_side hv.1 hv.2 hb ref f.property f'.property
        (fun e => hne (Subtype.ext e)) n).trans hbU)
      ((h₁ m hm).trans (pow_le_pow_left₀ hT₁.le hT₁s n))
    have hc := hcard m hm.le
    have := room (x := Fintype.card (PatternSet a m k)) (Nat.cast_nonneg _)
      (hc.trans (by nlinarith [show 0 ≤ ((R:ℝ)+2)^k * ((n:ℝ)+1)^(2*k) by positivity])) hsn hsQ (le_refl (s^n))
    linarith [next m hm.le]
  have square : spread (weight v) (bothTally a k) (fun X : Matrix (Fin n) (Fin n) ι =>
      (X.map a).rank + k ≤ n ∧ Minor (n-k) (X.map a)) + rectTail a v (k+1) n n ≤ B^n := by
    have h := square_error (a := a) (k := k) (n := n) hv.1 hk (by omega) (β := Q * s^n)
      (by positivity)
      (fun f f' hne => ((same_side hv.1 hv.2 hb ref f.property f'.property
        (fun e => hne (Subtype.ext e)) n).trans hbU).trans hsQ)
      (fun f f' => (opposite_sides hv.1 hv.2 hb ref f.property f'.property c₀.le hM0 hM1'.le
        (by omega)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sq_nonneg M) hMss n) (zero_le_one.trans hQ)))
      (h₂.trans (pow_le_pow_left₀ hT₂.le hT₂s n))
    have hc := hcard n le_rfl
    have := room (x := 2 * Fintype.card (PatternSet a n k)) (by positivity)
      (mul_le_mul_of_nonneg_left hc (by norm_num)) (y := Q * s^n) (by positivity) le_rfl (le_refl (s^n))
    linarith [next n le_rfl]
  have nn (m : ℕ) : 0 ≤ rectTail a v (k+1) m n := mass_nonneg hv.1 _
  have hw0 {m : ℕ} : ∀ X : Matrix (Fin m) (Fin n) ι, 0 ≤ weight v X := fun X => (weight_pos hv.1 X).le
  refine ⟨fun m hm => ?_,fun m hm => ?_,?_,?_⟩
  · linarith [rect m hm,nn m]
  · have h := spread_sub hw0 (rowTally a k)
      (E := fun X : Matrix (Fin m) (Fin n) ι => (X.map a).rank + k ≤ m)
      (D := fun X => (X.map a).rank + k = m) (R := fun X => (X.map a).rank + (k+1) ≤ m) (fun X => by omega)
    exact h.trans (rect m hm)
  · linarith [square,nn n]
  · have h := spread_sub hw0 (bothTally a k)
      (E := fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k ≤ n ∧ Minor (n-k) (X.map a))
      (D := fun X => (X.map a).rank + k = n ∧ Minor (n-k) (X.map a))
      (R := fun X => (X.map a).rank + (k+1) ≤ n ∧ Minor (n-k) (X.map a)) (fun X => by
        by_cases h : Minor (n-k) (X.map a)
        · simp only [h,and_true]; omega
        · simp [h])
    refine h.trans (le_trans (add_le_add le_rfl ?_) square)
    exact mass_mono hv.1 fun X hX => hX.1

end JSS.Proper
