module

public import Review.ProductParityGraphsProof.Standard

@[expose] public section

/-! # Common edges for arbitrary labels

The estimate of `FrontCommon` for coordinates that need not be actual columns. Each coordinate
function of the rows is modulo two a sum of columns. The integral sum of these columns differs
from the zero-one representative by an even vector, and the functionals that are used vanish on
the correction. -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical

variable {m : ℕ} {X Y : Type} {p : Fin m → X → K} {q : Fin m → Y → K} {w : Fin m → ℤ}

private theorem witness {i j : Fin m} (h : (graph w p).Adj i j) :
    ∃ f, Witness p w i j f := by
  obtain ⟨f, hn, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h.2 inferInstance
  have zero (t : X → K) (ht : t ∈ ({1} ∪ range p ∪
      {g | ∃ k l, k ≠ l ∧ w k + w l < w i + w j ∧ g = p k * p l})) : f t = 0 := by
    have : f t ∈ Submodule.map f (Submodule.span K ({1} ∪ range p ∪
      {g | ∃ k l, k ≠ l ∧ w k + w l < w i + w j ∧ g = p k * p l})) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ht)
    rw [hz] at this
    exact (Submodule.mem_bot K).1 this
  refine ⟨f, hn, fun k => zero _ (.inl (.inr ⟨k, rfl⟩)), fun k l ne h => ?_⟩
  by_contra! lt
  exact h (zero _ (.inr ⟨k, l, ne, lt, rfl⟩))

private theorem evaluate (p : Fin m → X → K) (q : Fin m → Y → K)
    (f : (X → K) →ₗ[K] K) (g : (Y → K) →ₗ[K] K) :
    f (project p q g) = ∑ ij : Fin m × Fin m, if ij.1 < ij.2 then
      f (p ij.1 * p ij.2) * g (q ij.1 * q ij.2) else 0 := by
  have first : project p q g = ∑ ij : Fin m × Fin m, if ij.1 < ij.2 then
      g (q ij.1 * q ij.2) • (p ij.1 * p ij.2) else 0 := by
    funext x
    have e : quad p q x = ∑ ij : Fin m × Fin m, if ij.1 < ij.2 then
        (p ij.1 * p ij.2) x • (q ij.1 * q ij.2) else 0 := by
      funext y
      rw [quad, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ij _ => ?_
      split_ifs <;> rfl
    rw [project, e, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ij _ => ?_
    split_ifs
    · rw [map_smul, smul_eq_mul, mul_comm]; rfl
    · rw [map_zero]; rfl
  rw [first, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  split_ifs
  · rw [map_smul, smul_eq_mul, mul_comm]
  · rw [map_zero]

private theorem triangular (hw : Weight w) {i j : Shared p q w}
    {f : (X → K) →ₗ[K] K} {g : (Y → K) →ₗ[K] K}
    (hf : Witness p w i.val.1 i.val.2 f) (hg : Witness q (-w) j.val.1 j.val.2 g)
    (le : w j.val.1 + w j.val.2 ≤ w i.val.1 + w i.val.2) :
    f (project p q g) ≠ 0 ↔ i = j := by
  have only (kl : Fin m × Fin m) (lt : kl.1 < kl.2)
      (h : f (p kl.1 * p kl.2) * g (q kl.1 * q kl.2) ≠ 0) : kl = i.val ∧ kl = j.val := by
    have a := hf.earlier _ _ lt.ne (left_ne_zero_of_mul h)
    have b := hg.earlier _ _ lt.ne (right_ne_zero_of_mul h)
    simp only [Pi.neg_apply] at b
    have e1 := hw.sums kl.1 kl.2 i.val.1 i.val.2 lt i.property.1 (by linarith)
    have e2 := hw.sums kl.1 kl.2 j.val.1 j.val.2 lt j.property.1 (by linarith)
    exact ⟨Prod.ext e1.1 e1.2, Prod.ext e2.1 e2.2⟩
  rw [evaluate]
  constructor
  · intro h
    obtain ⟨kl, -, hkl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hkl with lt
    · obtain ⟨a, b⟩ := only kl lt hkl
      exact Subtype.ext (a.symm.trans b)
    · exact absurd rfl hkl
  · rintro rfl
    rw [Finset.sum_eq_single i.val]
    · rw [ite_eq_left i.property.1]
      exact mul_ne_zero hf.nz hg.nz
    · intro kl _ ne
      split_ifs with lt
      · by_contra h
        exact ne (only kl lt h).1
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The functionals of the independent list vanish on the coordinates of the columns. -/
theorem independent_shared' (hw : Weight w) (hp : LinearIndependent K p)
    (q : Fin m → Y → K) :
    ∃ g : Shared p q w → (Y → K) →ₗ[K] K, (∀ e k, g e (q k) = 0) ∧
      LinearIndependent K (Sum.elim p (fun e => project p q (g e))) := by
  choose f hf using fun e : Shared p q w => witness e.property.2.1
  choose g hg using fun e : Shared p q w => witness e.property.2.2
  refine ⟨g, fun e => (hg e).lower, Fintype.linearIndependent_iff.2 ?_⟩
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have last : ∀ e, c (.inr e) = 0 := by
    by_contra! h
    obtain ⟨e, he⟩ := h
    let weight (a : Shared p q w) := w a.val.1 + w a.val.2
    let T := Finset.univ.filter fun a => c (.inr a) ≠ 0
    obtain ⟨i, hi, largest⟩ := Finset.exists_max_image T weight
      ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
    have eq := congrArg (f i) hc
    rw [map_add, map_sum, map_sum, map_zero] at eq
    simp only [map_smul, smul_eq_mul, (hf i).lower, mul_zero, Finset.sum_const_zero,
      zero_add] at eq
    rw [Fintype.sum_eq_single i] at eq
    · exact mul_ne_zero (Finset.mem_filter.1 hi).2
        ((triangular hw (hf i) (hg i) le_rfl).2 rfl) eq
    · intro j ne
      by_cases zero : c (.inr j) = 0
      · rw [zero, zero_mul]
      have le := largest j (Finset.mem_filter.2 ⟨Finset.mem_univ _, zero⟩)
      exact mul_eq_zero_of_right _ (not_not.1 fun h' => ne
        ((triangular hw (hf i) (hg j) le).1 h').symm)
  simp only [last, zero_smul, Finset.sum_const_zero, add_zero] at hc
  rintro (i | e)
  · exact Fintype.linearIndependent_iff.1 hp (fun i => c (.inl i)) hc i
  · exact last e

private theorem carry_sum (u : Fin m → K) (s : Finset (Fin m)) :
    ∃ z : ℤ, rep (∑ i ∈ s, u i) + 2 * z = ∑ i ∈ s, rep (u i) ∧
      (z : K) = ∑ i ∈ s, ∑ j ∈ s, if i < j then u i * u j else 0 := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a s lt ih =>
    obtain ⟨z, hz, eq⟩ := ih
    have ha : a ∉ s := fun h => lt_irrefl a (lt _ h)
    refine ⟨z + rep ((∑ i ∈ s, u i) * u a), ?_, ?_⟩
    · rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (u a)]
      linarith [rep_add (∑ i ∈ s, u i) (u a)]
    · rw [Int.cast_add, rep_cast, eq, Finset.sum_insert ha]
      have first : (∑ j ∈ insert a s, if a < j then u a * u j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | h
        · simp
        · rw [ite_eq_right (lt i h).not_gt]
      rw [first, zero_add, Finset.sum_mul, Finset.sum_add_distrib.symm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_insert ha, ite_eq_left (lt _ hi), add_comm]

/-- Lemma 23 for arbitrary independent coordinates in the column space. -/
theorem common_bound' [Fintype X] [Fintype Y] (hw : Weight w) (N : Matrix X Y K)
    (hp : LinearIndependent K p) (span : ∀ i, p i ∈ Submodule.span K (range N.col))
    (fac : ∀ x y, N x y = ∑ i, p i x * q i y)
    (S : Submodule ℝ (X → ℝ)) (hn : ∀ y, (fun x => (rep (N x y) : ℝ)) ∈ S) :
    m + Fintype.card (Shared p q w) ≤ finrank ℝ S := by
  -- integral sums of columns
  have lift (i : Fin m) : ∃ P : X → ℤ, (fun x => (P x : ℝ)) ∈ S ∧ ∀ x, (P x : K) = p i x := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (span i)
    refine ⟨fun x => ∑ y, rep (c y) * rep (N x y), ?_, fun x => ?_⟩
    · convert S.sum_mem (t := Finset.univ) (fun y _ => S.smul_mem (rep (c y) : ℝ) (hn y)) using 1
      funext x
      simp [Finset.sum_apply]
    · rw [← hc, Finset.sum_apply]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [rep_cast, rep_cast]; rfl
  choose P hP modP using lift
  -- half of the difference between the two representatives
  have half (i : Fin m) (x : X) : ∃ h : ℤ, P i x = rep (p i x) + 2 * h := by
    have : ((P i x - rep (p i x) : ℤ) : K) = 0 := by
      push_cast; rw [modP, rep_cast, sub_self]
    obtain ⟨h, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
    exact ⟨h, by push_cast at e; linarith⟩
  choose h hh using half
  choose z hz modz using fun x y => carry_sum (fun i => p i x * q i y) Finset.univ
  let D : Y → X → ℤ := fun y x => z x y + ∑ i, rep (q i y) * h i x
  have two (y : Y) (x : X) : 2 * D y x = ∑ i, rep (q i y) * P i x - rep (N x y) := by
    have e := hz x y
    rw [← fac] at e
    simp only [rep_mul] at e
    have : ∑ i, rep (q i y) * P i x =
        ∑ i, rep (p i x) * rep (q i y) + 2 * ∑ i, rep (q i y) * h i x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hh]; ring
    rw [this, ← e]
    ring
  have hD (y : Y) : (fun x => (D y x : ℝ)) ∈ S := by
    have eq : (2 : ℝ) • (fun x => (D y x : ℝ)) =
        (∑ i, (rep (q i y) : ℝ) • (fun x => (P i x : ℝ))) - (fun x => (rep (N x y) : ℝ)) := by
      funext x
      have e := congrArg (fun z : ℤ => (z : ℝ)) (two y x)
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_sum] at e
      simpa [Finset.sum_apply] using e
    rw [← S.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0), eq]
    exact S.sub_mem (S.sum_mem fun i _ => S.smul_mem _ (hP i)) (hn y)
  have modD (x : X) (y : Y) : (D y x : K) = quad p q x y + ∑ i, (h i x : K) * q i y := by
    change ((z x y + ∑ i, rep (q i y) * h i x : ℤ) : K) = _
    push_cast
    rw [modz x y, quad, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.mul_apply]
      split <;> ring
    · exact Finset.sum_congr rfl fun i _ => by rw [rep_cast, mul_comm]
  obtain ⟨g, kill, lin⟩ := independent_shared' hw hp q
  have make (e : Shared p q w) : ∃ v : X → ℤ, (fun x => (v x : ℝ)) ∈ S ∧
      ∀ x, (v x : K) = project p q (g e) x := by
    let c (y : Y) := rep (g e (Pi.single y 1))
    refine ⟨fun x => ∑ y, c y * D y x, ?_, fun x => ?_⟩
    · convert S.sum_mem (t := Finset.univ) (fun y _ => S.smul_mem (c y : ℝ) (hD y)) using 1
      funext x
      simp [Finset.sum_apply]
    · have ev (v : Y → K) : g e v = ∑ y, v y * g e (Pi.single y 1) := by
        conv_lhs => rw [← to_singles v]
        simp
      have zero : g e (fun y => ∑ i, (h i x : K) * q i y) = 0 := by
        have : (fun y => ∑ i, (h i x : K) * q i y) = ∑ i, (h i x : K) • q i := by
          funext y; simp [Finset.sum_apply]
        rw [this, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [map_smul, kill, smul_zero]
      have : (fun y => (D y x : K)) = quad p q x + fun y => ∑ i, (h i x : K) * q i y :=
        funext fun y => modD x y
      change _ = g e (quad p q x)
      rw [← add_zero (g e (quad p q x)), ← zero, ← map_add, ← this, ev]
      push_cast
      exact Finset.sum_congr rfl fun y _ => by simp [c, mul_comm]
  choose v member red using make
  let a := Sum.elim P v
  have eq : (fun i x => (a i x : K)) = Sum.elim p (fun e => project p q (g e)) := by
    funext i
    cases i with
    | inl i => funext x; exact modP i x
    | inr e => funext x; exact red e x
  have lift := lift_independent a (by rwa [eq])
  have le : Submodule.span ℝ (range (fun i x => (a i x : ℝ))) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨(i|e), rfl⟩
    · exact hP i
    · exact member e
  have dim := Submodule.finrank_mono le
  rwa [finrank_span_eq_card lift, Fintype.card_sum, Fintype.card_fin] at dim

end SignProjection.Front.Parity
