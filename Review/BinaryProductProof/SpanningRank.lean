module

public import Review.BinaryProductProof.SpanningDigits
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Ranks of observation maps from certificates -/

noncomputable section
namespace SignProjection.Spanning.Tables

open Finset
open scoped Nat

/-! ## Triangular families -/

theorem triangular {N : ℕ} {v : Fin N → ℕ → ℚ} {t : Fin N → ℕ} (ht : ∀ k l, k < l → t k < t l)
    (hv : ∀ k, v k (t k) ≠ 0) (above : ∀ k q, t k < q → v k q = 0) {c : Fin N → ℚ}
    (h : ∀ k, ∑ l, c l * v l (t k) = 0) : ∀ k, c k = 0 := by
  intro k
  induction k using WellFoundedGT.induction with
  | ind k ih =>
    have e := h k
    rw [sum_eq_single k (fun l _ hl => ?_) (fun no => absurd (mem_univ k) no)] at e
    · exact (mul_eq_zero.mp e).resolve_right (hv k)
    · rcases lt_or_gt_of_ne hl with lt | gt
      · rw [above l _ (ht l k lt), mul_zero]
      · rw [ih l gt, zero_mul]

/-! ## The coefficient lists of the observations -/

/-- The terms of all observations: product `p` under observation `i` gets the index `K p + i`. -/
def tagged (d K : ℕ) (T : List (ℤ × ℕ × ℕ)) : ℕ → List Obs → List (ℤ × ℕ)
  | _, [] => []
  | i, o::O => (T.map fun t => (t.1 * o.at d t.2.2, K*t.2.1+i)) ++ tagged d K T (i+1) O

def gather (d : ℕ) (o : Obs) (p : ℕ) : List (ℤ × ℕ × ℕ) → ℤ
  | [] => 0
  | t::T => (if t.2.1 = p then t.1 * o.at d t.2.2 else 0) + gather d o p T

theorem index_eq {K p p' i j : ℕ} (hi : i < K) (hj : j < K) : K*p+i = K*p'+j ↔ p = p' ∧ i = j := by
  constructor
  · intro h
    have h1 := congrArg (· / K) h
    have h2 := congrArg (· % K) h
    simp only [Nat.mul_add_div (by omega : K > 0), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem coef_one (d K p : ℕ) {i j : ℕ} (hi : i < K) (hj : j < K) (o : Obs) (T : List (ℤ × ℕ × ℕ)) :
    coef (K*p+i) (T.map fun t => (t.1 * o.at d t.2.2, K*t.2.1+j)) = if j = i then gather d o p T else 0 := by
  induction T with
  | nil => simp [coef, gather]
  | cons t T ih =>
    rw [List.map_cons, coef, ih, gather]
    simp only [index_eq hj hi]
    by_cases h1 : j = i <;> by_cases h2 : t.2.1 = p <;> simp [h1, h2]

theorem coef_tagged (d K p : ℕ) (T : List (ℤ × ℕ × ℕ)) (O : List Obs) {i j : ℕ} (hj : j + O.length ≤ K)
    (hi : i < K) : coef (K*p+i) (tagged d K T j O) =
      if h : j ≤ i ∧ i - j < O.length then gather d (O[i-j]'h.2) p T else 0 := by
  induction O generalizing j with
  | nil => rw [dite_eq_right (by simp), tagged, coef]
  | cons o O ih =>
    rw [List.length_cons] at hj
    rw [tagged, coef_append, coef_one d K p hi (by omega), ih (by omega)]
    rcases lt_trichotomy j i with lt | rfl | gt
    · rw [ite_eq_right (by omega), zero_add]
      by_cases h : i - (j+1) < O.length
      · rw [dite_eq_left ⟨by omega, h⟩, dite_eq_left ⟨lt.le, by rw [List.length_cons]; omega⟩]
        congr 1
        have : i - j = (i-(j+1))+1 := by omega
        simp only [this, List.getElem_cons_succ]
      · rw [dite_eq_right (by omega), dite_eq_right (by rw [List.length_cons]; omega)]
    · rw [ite_eq_left rfl, dite_eq_right (by omega), add_zero,
        dite_eq_left ⟨le_rfl, by rw [List.length_cons]; omega⟩]
      simp
    · rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), add_zero]

theorem seen_gather (d : ℕ) (o : Obs) (n : ℕ) {M : ℕ} (T : List (ℤ × ℕ × ℕ)) (h : ∀ t ∈ T, t.2.1 < M) :
    seen d o n T = ∑ p ∈ range M, gather d o p T * (p : ℤ)^n := by
  induction T with
  | nil => simp [seen, gather]
  | cons t T ih =>
    rw [seen, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]
    simp only [gather, add_mul, sum_add_distrib]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (h t List.mem_cons_self))]
    push_cast; ring

/-! ## Observations of combinations -/

/-- All observations at once. -/
def observe (d : ℕ) (O : List Obs) : (ℕ → ℕ → ℚ) →ₗ[ℚ] (Fin O.length → ℕ → ℚ) :=
  LinearMap.pi fun i => (O[i]).map d

/-- The coefficient lists of the cells. -/
def lists (d : ℕ) (O : List Obs) (B : List (ℕ × ℕ)) : List (List (ℤ × ℕ)) :=
  B.map fun c => tagged d O.length (shapeTerms d c) 0 O

/-- The combination of the shapes of the cells. -/
def mix (d : ℕ) (B : List (ℕ × ℕ)) (L : List (ℕ × ℤ)) : ℕ → ℕ → ℚ := comb 0 (B.map (shape d)) L

/-- The checks on the cells: small exponents and products below `M`. -/
def fits (d M : ℕ) (B : List (ℕ × ℕ)) : Bool :=
  B.all fun c => Nat.ble (d+c.1+1) (2^d) && Nat.ble (d+c.2+1) (2^d) &&
    (shapeTerms d c).all fun t => Nat.blt t.2.1 M

theorem fits_mem {d M : ℕ} {B : List (ℕ × ℕ)} (h : fits d M B = true) {c : ℕ × ℕ} (hc : c ∈ B) :
    d+c.1+1 ≤ 2^d ∧ d+c.2+1 ≤ 2^d ∧ ∀ t ∈ shapeTerms d c, t.2.1 < M := by
  rw [fits, List.all_eq_true] at h
  have := h c hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, fun t ht => Nat.blt_eq.mp (this.2 t ht)⟩

theorem observe_mix {d M : ℕ} {l : List ℤ} (hd : beta d = (-1)^d :: l) {O : List Obs} {B : List (ℕ × ℕ)}
    (h : fits d M B = true) (L : List (ℕ × ℤ)) (i : Fin O.length) (n : ℕ) :
    observe d O (mix d B L) i n =
      ∑ p ∈ range M, (total (lists d O B) L (O.length*p+i) : ℚ) * (p : ℚ)^n := by
  let ψ : (ℕ → ℕ → ℚ) →+ ℚ :=
    (Pi.evalAddMonoidHom (fun _ : ℕ => ℚ) n).comp ((O[i]).map d).toAddMonoidHom
  have e1 : observe d O (mix d B L) i n = ψ (comb 0 (B.map (shape d)) L) := rfl
  have e2 : (B.map (shape d)).map ψ =
      ((lists d O B).map fun S => ∑ p ∈ range M, coef (O.length*p+i) S * (p : ℤ)^n).map (Int.castAddHom ℚ) := by
    rw [lists, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨h1, h2, h3⟩ := fits_mem h hc
    change (O[i]).map d (shape d c) n = ((∑ p ∈ range M,
      coef (O.length*p+i) (tagged d O.length (shapeTerms d c) 0 O) * (p : ℤ)^n : ℤ) : ℚ)
    rw [seen_shape hd _ h1 h2, seen_gather d _ n _ h3]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [coef_tagged d _ p _ O (by omega) i.2, dite_eq_left ⟨Nat.zero_le _, by simp⟩]
    simp
  rw [e1, comb_map, e2, ← comb_map, comb_sum (fun p S => coef (O.length*p+i) S * (p : ℤ)^n)]
  change ((∑ p ∈ range M, _ : ℤ) : ℚ) = _
  rw [Int.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [total_at, show ((lists d O B).map fun S => coef (O.length*p+i) S * (p : ℤ)^n) =
    ((lists d O B).map (coef (O.length*p+i))).map fun x => x * (p : ℤ)^n by rw [List.map_map]; rfl, comb_scale]
  push_cast; rfl

theorem observe_sum {d M : ℕ} {l : List ℤ} (hd : beta d = (-1)^d :: l) {O : List Obs} {B : List (ℕ × ℕ)}
    (h : fits d M B = true) {N : ℕ} (L : Fin N → List (ℕ × ℤ)) (c : Fin N → ℚ)
    (zero : ∑ k, c k • observe d O (mix d B (L k)) = 0) {q : ℕ} (hq : q < O.length*M) :
    ∑ k, c k * (total (lists d O B) (L k) q : ℚ) = 0 := by
  have pos : 0 < O.length := Nat.pos_of_ne_zero fun z => by rw [z, zero_mul] at hq; exact absurd hq (Nat.not_lt_zero _)
  let i : Fin O.length := ⟨q % O.length, Nat.mod_lt _ pos⟩
  have key : ∀ n : ℕ, ∑ p ∈ range M,
      (∑ k, c k * (total (lists d O B) (L k) (O.length*p+i) : ℚ)) * (p : ℚ)^n = 0 := by
    intro n
    have z := congrFun (congrFun zero i) n
    simp only [Finset.sum_apply, Pi.smul_apply, observe_mix hd h, smul_eq_mul, Pi.zero_apply, mul_sum] at z
    rw [sum_comm] at z
    rw [← z]
    exact sum_congr rfl fun p _ => by rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
  have := powers_independent key (q / O.length) (Nat.div_lt_of_lt_mul hq)
  simpa only [i, Nat.div_add_mod] using this

/-! ## The certificate -/

/-- Indices below `K M` and norms below the bound. -/
def ready (d M A : ℕ) (O : List Obs) (B : List (ℕ × ℕ)) : Bool :=
  fits d M B && bounded (O.length*M) A (lists d O B)

theorem ready_bounded {d M A : ℕ} {O : List Obs} {B : List (ℕ × ℕ)} (h : ready d M A O B = true) :
    bounded (O.length*M) A (lists d O B) = true := by
  rw [ready, Bool.and_eq_true] at h
  exact h.2

/-- The images of the first combinations are independent. -/
theorem lead_independent {d M A : ℕ} {l : List ℤ} (hd : beta d = (-1)^d :: l) {O : List Obs}
    {B : List (ℕ × ℕ)} (h : ready d M A O B = true) {E : List (ℕ × List (ℕ × ℤ))}
    (hE : Led (lists d O B) E) :
    LinearIndependent ℚ fun k : Fin E.length => observe d O (mix d B (E[k]).2) := by
  rw [ready, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := hE
  have mem : ∀ k : Fin E.length, E[k] ∈ E := fun k => List.getElem_mem _
  rw [Fintype.linearIndependent_iff]
  intro c zero
  refine triangular (v := fun k q => (total (lists d O B) (E[k]).2 q : ℚ)) (t := fun k => (E[k]).1)
    (fun k m lt => List.pairwise_iff_getElem.mp h2 k m k.2 m.2 lt)
    (fun k => Int.cast_ne_zero.mpr (h1 _ (mem k)).1)
    (fun k q lt => by simp only [(h1 _ (mem k)).2 q lt, Int.cast_zero]) fun k => ?_
  refine observe_sum hd h.1 (fun k => (E[k]).2) c zero ?_
  by_contra no
  exact (h1 _ (mem k)).1 (total_far h.2 _ (not_lt.mp no))

theorem null_zero {d M A : ℕ} {l : List ℤ} (hd : beta d = (-1)^d :: l) {O : List Obs}
    {B : List (ℕ × ℕ)} (h : ready d M A O B = true) {E : List (ℕ × List (ℕ × ℤ))}
    (hE : Void (lists d O B) E) {e : ℕ × List (ℕ × ℤ)} (he : e ∈ E) :
    observe d O (mix d B e.2) = 0 := by
  rw [ready, Bool.and_eq_true] at h
  funext i n
  rw [observe_mix hd h.1, Pi.zero_apply, Pi.zero_apply]
  exact sum_eq_zero fun p _ => by rw [hE e he, Int.cast_zero, zero_mul]

/-- The unit lists. A combination of them shows its own coefficients. -/
def units (N : ℕ) : List (List (ℤ × ℕ)) := (List.range N).map fun j => [(1, j)]

theorem mix_units (d : ℕ) (B : List (ℕ × ℕ)) (L : List (ℕ × ℤ)) :
    mix d B L = ∑ j : Fin B.length, (total (units B.length) L j : ℚ) • shape d B[j] := by
  let ψ : (ℕ → ℤ) →+ (ℕ → ℕ → ℚ) :=
    { toFun := fun x => ∑ j : Fin B.length, (x j : ℚ) • shape d B[j]
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul, sum_add_distrib] }
  have e : ((units B.length).map fun S q => coef q S).map ψ = B.map (shape d) := by
    refine List.ext_getElem (by simp [units]) fun k h1 h2 => ?_
    have hk : k < B.length := by simpa using h2
    simp only [units, List.getElem_map, List.getElem_range]
    change ∑ j : Fin B.length, ((coef j [((1 : ℤ), k)] : ℤ) : ℚ) • shape d B[j] = _
    rw [sum_eq_single ⟨k, hk⟩ (fun j _ hj => ?_) (fun no => absurd (mem_univ _) no)]
    · simp [coef]
    · have : k ≠ j := fun e => hj (Fin.ext e.symm)
      simp [coef, this]
  change _ = ψ (total (units B.length) L)
  rw [total, comb_map, e, mix]

theorem null_independent {d Z : ℕ} {B : List (ℕ × ℕ)}
    (free : LinearIndependent ℚ fun j : Fin B.length => shape d B[j]) (hb : bounded B.length 1 (units B.length) = true)
    {E : List (ℕ × List (ℕ × ℤ))} (hE : leads Z 1 ((units B.length).map (pack Z)) 0 E = true) :
    LinearIndependent ℚ fun k : Fin E.length => mix d B (E[k]).2 := by
  obtain ⟨h1, h2⟩ := leads_sound hb hE
  have mem : ∀ k : Fin E.length, E[k] ∈ E := fun k => List.getElem_mem _
  rw [Fintype.linearIndependent_iff] at free ⊢
  intro c zero
  refine triangular (v := fun k q => (total (units B.length) (E[k]).2 q : ℚ)) (t := fun k => (E[k]).1)
    (fun k m lt => List.pairwise_iff_getElem.mp h2 k m k.2 m.2 lt)
    (fun k => Int.cast_ne_zero.mpr (h1 _ (mem k)).2.1)
    (fun k q lt => by simp only [(h1 _ (mem k)).2.2 q lt, Int.cast_zero]) fun k => ?_
  have small : (E[k]).1 < B.length := by
    by_contra no
    exact (h1 _ (mem k)).2.1 (total_far hb _ (not_lt.mp no))
  refine free (fun j => ∑ m, c m * (total (units B.length) (E[m]).2 j : ℚ)) ?_ ⟨_, small⟩
  rw [← zero]
  simp only [mix_units d B, smul_sum, sum_smul, smul_smul]
  exact sum_comm

/-- As many independent images as cells: the shapes are independent. -/
theorem shapes_free {d : ℕ} {O : List Obs} {B : List (ℕ × ℕ)} {E : List (ℕ × List (ℕ × ℤ))}
    (h : LinearIndependent ℚ fun k : Fin E.length => observe d O (mix d B (E[k]).2)) (hN : E.length = B.length) :
    LinearIndependent ℚ fun j : Fin B.length => shape d B[j] := by
  have h := LinearIndependent.of_comp (observe d O) (v := fun k : Fin E.length => mix d B (E[k]).2) h
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin]
  have sub : Submodule.span ℚ (Set.range fun k : Fin E.length => mix d B (E[k]).2) ≤
      Submodule.span ℚ (Set.range fun j : Fin B.length => shape d B[j]) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change mix d B (E[k]).2 ∈ _
    rw [mix_units d B]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range fun j : Fin B.length => shape d B[j])) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have := Submodule.finrank_mono sub
  rw [finrank_span_eq_card h, Fintype.card_fin, hN] at this
  exact this

theorem mix_mem {d : ℕ} {B : List (ℕ × ℕ)} {V : Submodule ℚ (ℕ → ℕ → ℚ)} (h : ∀ c ∈ B, shape d c ∈ V)
    (L : List (ℕ × ℤ)) : mix d B L ∈ V :=
  comb_mem V.toAddSubgroup 0 _ L fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact h c hc

/-- The exact rank. Independent images and an independent family in the kernel fill the dimension. -/
theorem rank_eq {d : ℕ} {O : List Obs} {B : List (ℕ × ℕ)} {V : Submodule ℚ (ℕ → ℕ → ℚ)} [FiniteDimensional ℚ V]
    (hV : ∀ c ∈ B, shape d c ∈ V) (dim : Module.finrank ℚ V ≤ B.length) {E F : List (ℕ × List (ℕ × ℤ))}
    (hE : LinearIndependent ℚ fun k : Fin E.length => observe d O (mix d B (E[k]).2))
    (hF : LinearIndependent ℚ fun k : Fin F.length => mix d B (F[k]).2)
    (zero : ∀ e ∈ F, observe d O (mix d B e.2) = 0) (hN : E.length + F.length = B.length) :
    Module.finrank ℚ V = B.length ∧ Module.finrank ℚ (V.map (observe d O)) = E.length := by
  let f := (observe d O).domRestrict V
  have h1 : E.length ≤ Module.finrank ℚ (V.map (observe d O)) := by
    have s : Submodule.span ℚ (Set.range fun k : Fin E.length => observe d O (mix d B (E[k]).2)) ≤
        V.map (observe d O) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_map_of_mem (mix_mem hV _)
    have := Submodule.finrank_mono s
    rwa [finrank_span_eq_card hE, Fintype.card_fin] at this
  have h2 : F.length ≤ Module.finrank ℚ (LinearMap.ker f) := by
    let w : Fin F.length → LinearMap.ker f := fun k =>
      ⟨⟨mix d B (F[k]).2, mix_mem hV _⟩, zero _ (List.getElem_mem _)⟩
    have hw : LinearIndependent ℚ w :=
      LinearIndependent.of_comp (V.subtype.comp (LinearMap.ker f).subtype) (v := w) hF
    have := hw.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 : LinearMap.range f = V.map (observe d O) := LinearMap.range_domRestrict _ _
  rw [h4] at h3
  omega

theorem rank_full {d : ℕ} {O : List Obs} {B : List (ℕ × ℕ)} {V : Submodule ℚ (ℕ → ℕ → ℚ)} [FiniteDimensional ℚ V]
    (hV : ∀ c ∈ B, shape d c ∈ V) (dim : Module.finrank ℚ V ≤ B.length) {E : List (ℕ × List (ℕ × ℤ))}
    (hE : LinearIndependent ℚ fun k : Fin E.length => observe d O (mix d B (E[k]).2)) (hN : E.length = B.length) :
    Module.finrank ℚ V = B.length ∧ Module.finrank ℚ (V.map (observe d O)) = E.length := by
  have : IsEmpty (Fin (List.length ([] : List (ℕ × List (ℕ × ℤ))))) := Fin.isEmpty
  exact rank_eq hV dim (F := []) hE linearIndependent_empty_type (fun e he => absurd he List.not_mem_nil) hN

end SignProjection.Spanning.Tables
