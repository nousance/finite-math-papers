module

public import Mathlib.Order.Partition.Finpartition
public import Review.WalkNextProof.Classify

@[expose] public section

/-!
# Partitions and labellings, and the bound for probabilities

A partition is a labelling by its parts. The products of costs differ from the products in
odds by the probability that all steps stay put.
-/

noncomputable section
namespace FiniteMath.WalkNext

open Finset Module
open scoped Classical
open LazyWalk
open WalkExtra (unit unit_sq unit_ne)

variable {I N : Type} [Fintype I]

/-! ### Labels of the parts -/

section Labels

variable (P : Finpartition (univ : Finset I))

def toLabel (i : I) : P.parts := ⟨P.part i, P.part_mem.mpr (mem_univ i)⟩

theorem toLabel_iff {i : I} {C : P.parts} : toLabel P i = C ↔ i ∈ C.1 := by
  rw [Subtype.ext_iff]
  exact P.part_eq_iff_mem C.2

theorem toLabel_surjective : Function.Surjective (toLabel P) := fun C => by
  obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts C.2
  exact ⟨i, (toLabel_iff P).mpr hi⟩

theorem fib_toLabel (u : I → ℝ) (C : P.parts) : fib u (toLabel P) C = ∏ i ∈ C.1, u i := by
  simp only [fib, toLabel_iff]
  rw [prod_ite_mem, univ_inter]

variable {B : Type} [Fintype B] {f : I → B}

/-- The partition into the sets with a common label. -/
def ofLabel (f : I → B) (hf : Function.Surjective f) : Finpartition (univ : Finset I) :=
  Finpartition.ofExistsUnique (univ.image fun c => univ.filter fun i => f i = c)
    (fun _ _ => subset_univ _)
    (fun i _ => ⟨univ.filter fun j => f j = f i, by simp, by
      rintro C ⟨hC, hi⟩
      obtain ⟨c, _, rfl⟩ := mem_image.mp hC
      rw [(mem_filter.mp hi).2]⟩)
    (fun h => by
      obtain ⟨c, _, hc⟩ := mem_image.mp h
      obtain ⟨i, hi⟩ := hf c
      exact notMem_empty i (hc ▸ mem_filter.mpr ⟨mem_univ i, hi⟩))

theorem ofLabel_parts (hf : Function.Surjective f) :
    (ofLabel f hf).parts = univ.image fun c => univ.filter fun i => f i = c := rfl

omit [Fintype B] in
theorem label_sets_injective (hf : Function.Surjective f) :
    Function.Injective fun c => univ.filter fun i => f i = c := by
  intro c c' h
  obtain ⟨i, hi⟩ := hf c
  have h : (univ.filter fun i => f i = c) = univ.filter fun i => f i = c' := h
  have : i ∈ univ.filter fun i => f i = c := mem_filter.mpr ⟨mem_univ i, hi⟩
  rw [h] at this
  exact hi.symm.trans (mem_filter.mp this).2

theorem ofLabel_card (hf : Function.Surjective f) :
    (ofLabel f hf).parts.card = Fintype.card B := by
  rw [ofLabel_parts, card_image_of_injective _ (label_sets_injective hf), card_univ]

end Labels

/-! ### Costs -/

def cost (p : I → ℝ) (B : Finset I) : ℝ := ∏ i ∈ B, (1 - 2 * p i) + 2 * ∏ i ∈ B, p i

def total (p : I → ℝ) (P : Finpartition (univ : Finset I)) : ℝ := ∏ B ∈ P.parts, cost p B

def least (p : I → ℝ) (a : ℕ) : ℝ :=
  if a = 0 then ∏ i, (1 - 2 * p i)
  else sInf {K : ℝ | ∃ P : Finpartition (univ : Finset I), P.parts.card = a ∧ total p P = K}

/-- The odds of a move. -/
def ratio (p : ℝ) : ℝ := p / (1 - 2*p)

theorem ratio_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/32) : 0 ≤ ratio p :=
  div_nonneg h0 (by linarith)

theorem ratio_pos {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1/32) : 0 < ratio p :=
  div_pos h0 (by linarith)

theorem ratio_le {p : ℝ} (h1 : p ≤ 1/32) : ratio p ≤ 1/30 := by
  rw [ratio, div_le_iff₀ (by linarith)]; linarith

theorem ratio_mul {p : ℝ} (h1 : p ≤ 1/32) : (1 - 2*p) * ratio p = p := by
  have : 1 - 2*p ≠ 0 := by linarith
  rw [ratio]; field_simp

omit [Fintype I] in
theorem cost_odds {p : I → ℝ} (h1 : ∀ i, p i ≤ 1/32) (B : Finset I) :
    cost p B = (∏ i ∈ B, (1 - 2 * p i)) * (1 + 2 * ∏ i ∈ B, ratio (p i)) := by
  rw [cost, mul_add, mul_one, mul_left_comm, ← prod_mul_distrib]
  simp only [ratio_mul (h1 _)]

theorem prod_parts (P : Finpartition (univ : Finset I)) (g : I → ℝ) :
    ∏ B ∈ P.parts, ∏ i ∈ B, g i = ∏ i, g i := by
  have h := prod_biUnion (s := P.parts) (t := id) (f := g) P.disjoint
  rw [P.biUnion_parts] at h
  exact h.symm

theorem total_odds {p : I → ℝ} (h1 : ∀ i, p i ≤ 1/32) (P : Finpartition (univ : Finset I)) :
    total p P = (∏ i, (1 - 2 * p i)) * lab (fun i => ratio (p i)) (toLabel P) := by
  rw [total, prod_congr rfl fun B _ => cost_odds h1 B, prod_mul_distrib, prod_parts,
    ← prod_coe_sort P.parts]
  simp only [lab, fib_toLabel]

theorem total_ofLabel {p : I → ℝ} (h1 : ∀ i, p i ≤ 1/32) {B : Type} [Fintype B] {f : I → B}
    (hf : Function.Surjective f) :
    total p (ofLabel f hf) = (∏ i, (1 - 2 * p i)) * lab (fun i => ratio (p i)) f := by
  rw [total, prod_congr rfl fun B _ => cost_odds h1 B, prod_mul_distrib, prod_parts,
    ofLabel_parts, prod_image (label_sets_injective hf).injOn]
  simp only [lab, fib, prod_filter]

theorem stay_pos {p : I → ℝ} (h1 : ∀ i, p i ≤ 1/32) : 0 < ∏ i, (1 - 2 * p i) :=
  prod_pos fun i _ => by have := h1 i; linarith

theorem costs_set_finite (p : I → ℝ) (a : ℕ) :
    {K : ℝ | ∃ P : Finpartition (univ : Finset I), P.parts.card = a ∧ total p P = K}.Finite := by
  refine (Set.finite_range fun S : Finset (Finset I) => ∏ B ∈ S, cost p B).subset ?_
  rintro _ ⟨P, _, rfl⟩
  exact ⟨P.parts, rfl⟩

theorem partition_exists {a : ℕ} (ha : 0 < a) (hn : a ≤ Fintype.card I) :
    ∃ P : Finpartition (univ : Finset I), P.parts.card = a := by
  obtain ⟨f, hf, _⟩ := low_exists (fun _ : I => (0:ℝ)) ha hn
  exact ⟨ofLabel f hf, by rw [ofLabel_card, Fintype.card_fin]⟩

theorem least_isLeast (p : I → ℝ) {a : ℕ} (ha : 0 < a) (hn : a ≤ Fintype.card I) :
    IsLeast {K : ℝ | ∃ P : Finpartition (univ : Finset I), P.parts.card = a ∧ total p P = K}
      (least p a) := by
  rw [least, ite_eq_right ha.ne']
  obtain ⟨P, hP⟩ := partition_exists ha hn
  exact ⟨Set.Nonempty.csInf_mem ⟨_, P, hP, rfl⟩ (costs_set_finite p a),
    fun K hK => csInf_le (costs_set_finite p a).bddBelow hK⟩

theorem least_odds {p : I → ℝ} (h1 : ∀ i, p i ≤ 1/32) {a : ℕ} (hn : a ≤ Fintype.card I) :
    least p a = (∏ i, (1 - 2 * p i)) * low (fun i => ratio (p i)) a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [least, ite_eq_left rfl, low_zero, mul_one]
  refine (least_isLeast p ha hn).unique ⟨?_, ?_⟩
  · obtain ⟨f, hf, h⟩ := low_exists (fun i => ratio (p i)) ha hn
    exact ⟨ofLabel f hf, by rw [ofLabel_card, Fintype.card_fin], by rw [total_ofLabel h1, h]⟩
  · rintro _ ⟨P, hP, rfl⟩
    rw [total_odds h1]
    exact mul_le_mul_of_nonneg_left
      (low_le (toLabel_surjective P) (by rw [Fintype.card_coe, hP]) ha) (stay_pos h1).le

/-! ### The lazy mass with its own probabilities -/

def lazyMassv (p : I → ℝ) (A : Matrix N I ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight (p i) (y i)) *
    (if Solves A 0 (fun i => (jump (y i) : ℝ)) then 1 else 0)

theorem lazyMassv_odds {p : I → ℝ} (h1 : ∀ i, p i ≤ 1/32) (A : Matrix N I ℚ) :
    lazyMassv p A = (∏ i, (1 - 2 * p i)) * oddsW (fun i => ratio (p i)) A.col := by
  rw [lazyMassv, oddsW, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, ← prod_mul_distrib]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    cases y i with
    | none => simp [weight, odd]
    | some x => simp only [weight, odd, ratio_mul (h1 i)]
  · have h := solves_cast A 0 fun i => jump (y i)
    simp only [Pi.zero_apply, Rat.cast_zero] at h
    rw [stepSum_col, ← h]
    rfl

theorem fairMass_nonneg (A : Matrix N I ℚ) (b : N → ℝ) : 0 ≤ fairMass A b :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

/-- A target with positive fair mass is hit, so it is rational. -/
theorem hit_of_pos {A : Matrix N I ℚ} {b : N → ℝ} (h : 0 < fairMass A b) :
    ∃ x, Solves A b (signs x) := by
  by_contra! hn
  simp [fairMass, hn] at h

theorem pos_of_hit {A : Matrix N I ℚ} {b : N → ℝ} {x : I → Bit} (h : Solves A b (signs x)) :
    0 < fairMass A b := by
  refine div_pos (sum_pos' (fun y _ => by split <;> norm_num) ⟨x, mem_univ x, ?_⟩) (by positivity)
  rw [ite_eq_left h]; exact one_pos

theorem rational_of_hit {A : Matrix N I ℚ} {b : N → ℝ} {x : I → Bit} (h : Solves A b (signs x)) :
    ∃ c : N → ℚ, b = fun j => (c j : ℝ) :=
  ⟨A.mulVec fun i => (sign (x i) : ℚ), funext fun j => by
    rw [← h j]
    simp [Matrix.mulVec, dotProduct, signs]⟩

theorem fairMass_real {A : Matrix N I ℚ} {b : N → ℝ} (h : 0 < fairMass A b) :
    ∃ c : N → ℚ, (b = fun j => (c j : ℝ)) ∧ fairMass A b = signMass A c := by
  obtain ⟨x, hx⟩ := hit_of_pos h
  obtain ⟨c, rfl⟩ := rational_of_hit hx
  exact ⟨c, rfl, fairMass_cast A c⟩

variable [Fintype N]

theorem odds_real (A : Matrix N I ℚ) (b : N → ℝ) {u : I → ℝ} (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1/30) :
    2^A.rank * fairMass A b * low u (Fintype.card I - A.rank) ≤ oddsW u A.col := by
  rcases (fairMass_nonneg A b).eq_or_lt with h | h
  · rw [← h, mul_zero, zero_mul]; exact oddsW_nonneg h0 _
  · obtain ⟨c, _, hc⟩ := fairMass_real h
    rw [hc]; exact bound A c h0 h1

theorem variable_bound {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) :
    2^A.rank * fairMass A b * least p (Fintype.card I - A.rank) ≤ lazyMassv p A := by
  rw [least_odds hle (Nat.sub_le _ _), lazyMassv_odds hle, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (odds_real A b (fun i => ratio_nonneg (hp i) (hle i)) fun i => ratio_le (hle i))
    (stay_pos hle).le

omit [Fintype N] in
theorem equality_iff_odds {p : I → ℝ} (hle : ∀ i, p i ≤ 1/32) (A : Matrix N I ℚ) (b : N → ℝ) :
    2^A.rank * fairMass A b * least p (Fintype.card I - A.rank) = lazyMassv p A ↔
      2^A.rank * fairMass A b * low (fun i => ratio (p i)) (Fintype.card I - A.rank) =
        oddsW (fun i => ratio (p i)) A.col := by
  rw [least_odds hle (Nat.sub_le _ _), lazyMassv_odds hle, mul_left_comm]
  exact mul_right_inj' (stay_pos hle).ne'

def KernelCopies (A : Matrix N I ℚ) (P : Finpartition (univ : Finset I)) (e : I → Bool) :
    Prop :=
  ∀ x : I → ℝ, Solves A 0 x ↔ ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, unit (e i) * x i = unit (e j) * x j

omit [Fintype N] in
/-- A partition as a system of blocks without pins. -/
theorem copies_obeys {A : Matrix N I ℚ} {P : Finpartition (univ : Finset I)} {e : I → Bool}
    (h : KernelCopies A P e) (x : I → ℝ) :
    Solves A 0 x ↔ Obeys (fun i => some (toLabel P i)) e x := by
  rw [h]
  constructor
  · intro hx
    refine ⟨fun i hi => absurd hi (Option.some_ne_none _), fun i j hij _ => ?_⟩
    have hij := Option.some.inj hij
    exact hx _ (toLabel P i).2 i ((toLabel_iff P).mp rfl) j ((toLabel_iff P).mp hij.symm)
  · rintro ⟨_, hx⟩ B hB i hi j hj
    refine hx i j ?_ (Option.some_ne_none _)
    dsimp only
    rw [(toLabel_iff P (C := ⟨B, hB⟩)).mpr hi, (toLabel_iff P (C := ⟨B, hB⟩)).mpr hj]

omit [Fintype I] in
theorem fills_some {B : Type} {f : I → B} (hf : Function.Surjective f) :
    Fills fun i => some (f i) := fun c => by
  obtain ⟨i, rfl⟩ := hf c
  exact ⟨i, rfl⟩

theorem fib_some {B : Type} (u : I → ℝ) (f : I → B) (c : B) :
    fib u (fun i => some (f i)) (some c) = fib u f c := by
  simp only [fib, Option.some.injEq]

/-- A kernel of signed copies on P gives the product of the costs. -/
theorem copies_values {p : I → ℝ} (hle : ∀ i, p i ≤ 1/32)
    {A : Matrix N I ℚ} {P : Finpartition (univ : Finset I)} {e : I → Bool}
    (h : KernelCopies A P e) :
    P.parts.card + A.rank = Fintype.card I ∧ 2^A.rank * fairMass A 0 = 1 ∧
      lazyMassv p A = total p P := by
  have hf := fills_some (toLabel_surjective P)
  have hb := copies_obeys h
  refine ⟨?_, fair_blocks hf hb, ?_⟩
  · rw [← rank_blocks hf hb, Fintype.card_coe]
  · rw [lazyMassv_odds hle, total_odds hle, odds_blocks hf hb]
    simp only [fib_some, lab]

theorem variable_equality {p : I → ℝ} (hp : ∀ i, 0 < p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (ha : A.rank < Fintype.card I) :
    2^A.rank * fairMass A b * least p (Fintype.card I - A.rank) = lazyMassv p A ↔
      b = 0 ∧ ∃ P e, (P.parts.card = Fintype.card I - A.rank ∧
        total p P = least p (Fintype.card I - A.rank)) ∧ KernelCopies A P e := by
  constructor
  · intro h
    rw [equality_iff_odds hle] at h
    have hu : ∀ i, 0 < ratio (p i) := fun i => ratio_pos (hp i) (hle i)
    have hm : 0 < fairMass A b := by
      refine (fairMass_nonneg A b).lt_of_ne fun h0 => ?_
      rw [← h0, mul_zero, zero_mul] at h
      have := one_le_odds (fun i => (hu i).le) A
      linarith
    obtain ⟨c, rfl, hc⟩ := fairMass_real hm
    rw [hc] at h
    obtain ⟨rfl, h1⟩ := equality_all c _ A _ hu (fun i => ratio_le (hle i)) rfl ha h
    refine ⟨by funext j; simp, ?_⟩
    obtain ⟨B, _, f, e, hf, hb⟩ := blocks_of_full A 0 h1
    have hz : (fun j : N => (((0 : N → ℚ) j : ℚ) : ℝ)) = 0 := by funext j; simp
    rw [hz] at hb
    have hnp := no_pins hb
    choose g hg using fun i => Option.ne_none_iff_exists'.mp (hnp i)
    have hfg : f = fun i => some (g i) := funext hg
    subst hfg
    have hgs : Function.Surjective g := fun c => by
      obtain ⟨i, hi⟩ := hf c
      exact ⟨i, Option.some.inj hi⟩
    have hk := rank_blocks hf hb
    have ho := odds_blocks hf hb fun i => ratio (p i)
    simp only [fib_some] at ho
    rw [h1, one_mul, ho] at h
    refine ⟨ofLabel g hgs, e, ⟨by rw [ofLabel_card]; omega, ?_⟩, fun x => ?_⟩
    · rw [total_ofLabel hle, least_odds hle (Nat.sub_le _ _), h, lab]
    · rw [hb]
      constructor
      · rintro ⟨_, hx⟩ C hC i hi j hj
        obtain ⟨c, _, rfl⟩ := mem_image.mp (ofLabel_parts hgs ▸ hC)
        refine hx i j ?_ (Option.some_ne_none _)
        change some (g i) = some (g j)
        rw [(mem_filter.mp hi).2, (mem_filter.mp hj).2]
      · intro hx
        refine ⟨fun i hi => absurd hi (Option.some_ne_none _), fun i j hij _ => ?_⟩
        refine hx (univ.filter fun l => g l = g i) ?_ i (by simp) j ?_
        · rw [ofLabel_parts]; exact mem_image_of_mem _ (mem_univ _)
        · exact mem_filter.mpr ⟨mem_univ _, (Option.some.inj hij).symm⟩
  · rintro ⟨rfl, P, e, ⟨_, h2⟩, hK⟩
    obtain ⟨_, h3, h4⟩ := copies_values hle hK
    rw [h3, one_mul, h4, h2]

/-- With one free coordinate per column the kernel is zero. -/
theorem full_rank_equality {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (A : Matrix N I ℚ) (b : N → ℝ) (ha : A.rank = Fintype.card I) :
    2^A.rank * fairMass A b * least p (Fintype.card I - A.rank) = lazyMassv p A ↔
      ∃ x : I → Bit, Solves A b (signs x) := by
  have h0 : ∀ i, 0 ≤ ratio (p i) := fun i => ratio_nonneg (hp i) (hle i)
  rw [equality_iff_odds hle, ha, Nat.sub_self, low_zero, mul_one]
  constructor
  · intro h
    apply hit_of_pos
    refine (fairMass_nonneg A b).lt_of_ne fun h1 => ?_
    rw [← h1, mul_zero] at h
    have := one_le_odds h0 A
    linarith
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hm⟩ := fairMass_real (pos_of_hit hx)
    have h1 : 2^A.rank * signMass A c = 1 := by
      refine le_antisymm (fair_le_one A c) ?_
      rw [← hm, fairMass, ha, mul_div_cancel₀ _ (by positivity)]
      have := single_le_sum (f := fun x : I → Bit => if Solves A b (signs x) then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_univ x)
      rwa [ite_eq_left hx] at this
    obtain ⟨B, _, f, e, hf, hb⟩ := blocks_of_full A c h1
    have hk := rank_blocks hf hb
    have : IsEmpty B := Fintype.card_eq_zero_iff.mp (by omega)
    rw [odds_blocks hf hb, Fintype.prod_empty, hm, ← ha, h1]

/-! ### Every length, rank and list of probabilities -/

/-- A matrix whose solutions are signed copies on a given partition. -/
theorem copies_matrix (P : Finpartition (univ : Finset I)) {k : ℕ}
    (hP : P.parts.card + k = Fintype.card I) :
    ∃ A : Matrix (Fin k) I ℚ, KernelCopies A P fun _ => true := by
  let E : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let F : P.parts ≃ Fin (Fintype.card I - k) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; omega)
  have hs : Function.Surjective (F ∘ toLabel P ∘ E.symm) :=
    F.surjective.comp ((toLabel_surjective P).comp E.symm.surjective)
  obtain ⟨A, hA⟩ := WalkExtra.maximal_rational
    (WalkExtra.glue_maximal (k := k) (by omega) (fun _ => true) hs)
  refine ⟨A.submatrix id E, fun x => ?_⟩
  have h1 : Solves (A.submatrix id E) 0 x ↔ (x ∘ E.symm) ∈
      LinearMap.ker (A.map ((↑) : ℚ → ℝ)).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    refine forall_congr' fun j => ?_
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Function.comp_apply]
    rw [← E.sum_comp]
    simp
  rw [h1, ← hA, WalkExtra.mem_glue]
  constructor
  · intro h B hB i hi j hj
    have h2 := h (E i) (E j) (by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [(toLabel_iff P (C := ⟨B, hB⟩)).mpr hi, (toLabel_iff P (C := ⟨B, hB⟩)).mpr hj])
    simpa using h2
  · intro h a a' haa
    have h2 := F.injective haa
    simp only [Function.comp_apply] at h2 ⊢
    exact h _ (toLabel P (E.symm a)).2 _ ((toLabel_iff P).mp rfl) _
      ((toLabel_iff P).mp h2.symm)

theorem variable_sharp {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hle : ∀ i, p i ≤ 1/32)
    (k : ℕ) (hk : k ≤ Fintype.card I) :
    ∃ (A : Matrix (Fin k) I ℚ) (b : Fin k → ℝ), A.rank = k ∧ 0 < fairMass A b ∧
      2^k * fairMass A b * least p (Fintype.card I - k) = lazyMassv p A := by
  rcases hk.eq_or_lt with rfl | hk
  · let E : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let A : Matrix (Fin (Fintype.card I)) I ℚ := Matrix.of fun j i => if E i = j then 1 else 0
    have hA (x : I → ℝ) (j) : ∑ i, (A j i : ℝ) * x i = x (E.symm j) := by
      rw [sum_eq_single (E.symm j)]
      · simp [A]
      · intro i _ hi
        have : E i ≠ j := fun h => hi (by rw [← h, E.symm_apply_apply])
        simp [A, this]
      · simp
    have hb : ∀ x : I → ℝ, Solves A (fun _ => 1) x ↔
        Obeys (B := Empty) (fun _ => none) (fun _ => true) x := by
      intro x
      constructor
      · intro h
        refine ⟨fun i _ => ?_, fun _ _ _ h => absurd rfl h⟩
        have := h (E i)
        rw [hA, E.symm_apply_apply] at this
        exact this
      · rintro ⟨h, _⟩ j
        rw [hA]
        exact h _ rfl
    have hf : Fills (I := I) (B := Empty) fun _ => none := fun c => c.elim
    have hr := rank_blocks hf hb
    rw [Fintype.card_empty, zero_add] at hr
    have hx : Solves A (fun _ => 1) (signs fun _ : I => 1) := by
      rw [hb]
      refine ⟨fun i _ => ?_, fun _ _ _ h => absurd rfl h⟩
      have h1 : sign 1 = 1 := by decide
      simp [signs, h1, unit]
    refine ⟨A, fun _ => 1, hr, pos_of_hit hx, ?_⟩
    have h := (full_rank_equality hp hle A _ hr).mpr ⟨_, hx⟩
    rwa [hr] at h
  · obtain ⟨⟨P, hP, hP2⟩, _⟩ := least_isLeast p (a := Fintype.card I - k) (by omega)
      (Nat.sub_le _ _)
    obtain ⟨A, hA⟩ := copies_matrix P (k := k) (by omega)
    obtain ⟨h1, h2, h3⟩ := copies_values hle hA
    have hr : A.rank = k := by omega
    rw [hr] at h2
    refine ⟨A, 0, hr, ?_, by rw [h2, one_mul, h3, hP2]⟩
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2^k) h
    linarith

end FiniteMath.WalkNext
