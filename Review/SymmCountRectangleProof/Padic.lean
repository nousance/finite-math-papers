module

public import Review.SymmCountRectangleProof.Digit
public import Review.SymmCountRectangleProof.Elim

@[expose] public section

/-! # The three stages of the rectangle over the `p`-adic numbers -/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {p : ℕ} [Fact p.Prime]

/-- The residue modulo `p^N` of an integral `p`-adic number. -/
def res (N : ℕ) (x : ℚ_[p]) : ZMod (p^N) :=
  if h : ‖x‖ ≤ 1 then PadicInt.toZModPow N ⟨x, h⟩ else 0

theorem res_coe (N : ℕ) (x : ℤ_[p]) : res N (x : ℚ_[p]) = PadicInt.toZModPow N x := dif_pos x.2

theorem res_sum (N : ℕ) {n : ℕ} (u v : Fin n → ℚ_[p]) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    res N (∑ i, u i * v i) = ∑ i, res N (u i) * res N (v i) := by
  let u' : Fin n → ℤ_[p] := fun i => ⟨u i, hu i⟩
  let v' : Fin n → ℤ_[p] := fun i => ⟨v i, hv i⟩
  have e : ∑ i, u i * v i = ((∑ i, u' i * v' i : ℤ_[p]) : ℚ_[p]) := by
    change _ = PadicInt.Coe.ringHom (∑ i, u' i * v' i)
    rw [map_sum]; rfl
  rw [e, res_coe, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, ← res_coe, ← res_coe]

theorem sum_integral {n : ℕ} (u v : Fin n → ℚ_[p]) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖∑ i, u i * v i‖ ≤ 1 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hu i) (norm_nonneg _) (hv i)

theorem res_eq_zero (N : ℕ) (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : res N x = 0 ↔ ‖x‖ ≤ (p:ℝ)^(-(N:ℤ)) := by
  obtain ⟨x, rfl⟩ : ∃ y : ℤ_[p], (y : ℚ_[p]) = x := ⟨⟨x, h⟩, rfl⟩
  rw [res_coe, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  rfl

theorem res_digit (k : ℕ) (hk : k ≠ 0) (x : ℚ_[p]) (h : ‖x‖ ≤ 1)
    (h0 : ZMod.castHom (dvd_pow_self p hk) (ZMod p) (res k x) = 0) : ‖x‖ ≤ (p:ℝ)^(-1:ℤ) := by
  haveI : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨x, rfl⟩ : ∃ y : ℤ_[p], (y : ℚ_[p]) = x := ⟨⟨x, h⟩, rfl⟩
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set y : ℕ := (res k (x : ℚ_[p])).val with hy
  have e : res k (((x - (y : ℤ_[p]) : ℤ_[p])) : ℚ_[p]) = 0 := by
    rw [res_coe, map_sub, map_natCast, hy, ZMod.natCast_zmod_val, res_coe, sub_self]
  have h1 := (res_eq_zero k _ (x - (y : ℤ_[p])).2).1 e
  have h2 : ‖((y : ℤ_[p]) : ℚ_[p])‖ ≤ (p:ℝ)^(-1:ℤ) := by
    rw [← ZMod.natCast_zmod_val (res k (x : ℚ_[p])), map_natCast, ZMod.natCast_eq_zero_iff] at h0
    have := (Padic.norm_int_le_pow_iff_dvd (p := p) (y : ℤ) 1).2 (by rw [pow_one]; exact_mod_cast h0)
    simpa using this
  have e2 : (x : ℚ_[p]) = ((x - (y : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) + ((y : ℤ_[p]) : ℚ_[p]) := by
    push_cast; ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans ?_) h2)
  refine zpow_le_zpow_right₀ p1 ?_
  have : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  omega

/-- Exact elimination on a product. -/
theorem elim_on (C : X → Y → ℚ_[p]) (r : ℕ)
    (hr : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → n ≤ r) (S : Finset X) (T : Finset Y) :
    ∃ n ≤ r, ∃ (I : Fin n → X) (J : Fin n → Y) (u : X → Fin n → ℚ_[p]),
      (∀ i, I i ∈ S) ∧ (∀ i, J i ∈ T) ∧ minor C I J ≠ 0 ∧ (∀ x i, ‖u x i‖ ≤ 1) ∧
      ∀ x ∈ S, ∀ y ∈ T, C x y = ∑ i, u x i * C (I i) y := by
  obtain ⟨n, hn, I, J, u, h1, h2, h3⟩ := exact_elim (fun (x : S) (y : T) => C x.1 y.1) r
    (fun n I J h => hr n (fun i => (I i).1) (fun i => (J i).1) h)
  refine ⟨n, hn, fun i => (I i).1, fun i => (J i).1, fun x => if h : x ∈ S then u ⟨x, h⟩ else 0,
    fun i => (I i).2, fun i => (J i).2, h1, fun x i => ?_, fun x hx y hy => ?_⟩
  · by_cases h : x ∈ S
    · simp only [h, dite_true]; exact h2 _ _
    · simp only [h, dite_false, Pi.zero_apply, norm_zero]; exact zero_le_one
  · simp only [hx, dite_true]; exact h3 ⟨x, hx⟩ ⟨y, hy⟩

theorem norm_p_zpow' (e : ℤ) : ‖(p : ℚ_[p])^e‖ = (p:ℝ)^(-e) := by
  rw [Padic.norm_p_zpow]

/-- One digit for a table with entries of size at most `p^e`. -/
theorem lower_step {c : ℕ} (hc : CharBound p c) (C : X → Y → ℚ_[p]) (r : ℕ)
    (hr : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → n ≤ r) {k : ℕ} (hk : k ≠ 0)
    (K : ℝ) (hK : 1 ≤ K) (E : Finset (X × Y)) (hE : ∀ q ∈ E, C q.1 q.2 = 0)
    (S : Finset X) (T : Finset Y) (hS : S.Nonempty) (hT : T.Nonempty) (e : ℤ)
    (he : ∀ x ∈ S, ∀ y ∈ T, ‖C x y‖ ≤ (p:ℝ)^e) (δ a b : ℝ)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (ha : δ/2 ≤ a) (b0 : 0 < b) (hb : b ≤ δ/64)
    (hq : 6/δ ≤ (p:ℝ)^k) (h : Dense E a S T) (d : ℕ)
    (hD : 4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (6/δ) + k * (2*K)^c) + 2 ≤ d) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      b * (δ/4)^⌈2*d/b⌉₊ / 2 * (b * (2:ℝ)^(-((k:ℝ)*r) / K)) * S.card ≤ S'.card ∧
      b * (δ/4)^⌈2*d/b⌉₊ / 2 * (b * (2:ℝ)^(-((k:ℝ)*r) / K)) * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', ‖C x y‖ ≤ (p:ℝ)^(e-1)) ∧ Dense E (a-4*b) S' T' := by
  have p0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨n, hn, I, J, u, hI, hJ, -, hu, hC⟩ := elim_on C r hr S T
  let g : ℚ_[p] := (p : ℚ_[p])^e
  have hg : ‖g‖ = (p:ℝ)^(-e) := norm_p_zpow' e
  -- integral columns on `T`
  let w : Y → Fin n → ℚ_[p] := fun y i => if y ∈ T then g * C (I i) y else 0
  have hw : ∀ y i, ‖w y i‖ ≤ 1 := by
    intro y i
    by_cases hy : y ∈ T
    · simp only [w, hy, ite_true, norm_mul, hg]
      calc _ ≤ (p:ℝ)^(-e) * (p:ℝ)^e := by gcongr; exact he _ (hI i) y hy
        _ = 1 := by rw [← zpow_add₀ p0.ne']; simp
    · simp [w, hy]
  have hB : ∀ x ∈ S, ∀ y ∈ T, g * C x y = ∑ i, u x i * w y i := by
    intro x hx y hy
    rw [hC x hx y hy, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w, hy, ite_true]; ring
  obtain ⟨S', hS', T', hT', h1, h2, h3, h4⟩ := digit_step (r := n) hc hk K hK
    (fun x i => res k (u x i)) (fun y i => res k (w y i)) E S T hS hT (by
      intro q hq h1 h2
      rw [← res_sum k _ _ (hu _) (hw _), ← hB _ h1 _ h2, hE q hq, mul_zero, res_eq_zero _ _ (by simp),
        norm_zero]
      positivity) δ a b δ0 δ1 ha b0 hb hq h d hD
  have hle : (2:ℝ)^(-((k:ℝ)*r) / K) ≤ (2:ℝ)^(-((k:ℝ)*n) / K) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have K0 : 0 < K := by linarith
    have : (n:ℝ) ≤ r := by exact_mod_cast hn
    gcongr
  refine ⟨S', hS', T', hT', le_trans ?_ h1, le_trans ?_ h2, fun x hx y hy => ?_, h4⟩
  · gcongr
  · gcongr
  · have := h3 x hx y hy
    rw [← res_sum k _ _ (hu _) (hw _), ← hB _ (hS' hx) _ (hT' hy)] at this
    have hh := res_digit k hk _ (by rw [hB _ (hS' hx) _ (hT' hy)]; exact sum_integral _ _ (hu _) (hw _)) this
    rw [norm_mul, hg] at hh
    calc ‖C x y‖ = (p:ℝ)^e * ((p:ℝ)^(-e) * ‖C x y‖) := by
          rw [← mul_assoc, ← zpow_add₀ p0.ne']; simp
      _ ≤ (p:ℝ)^e * (p:ℝ)^(-1:ℤ) := by gcongr
      _ = _ := by rw [← zpow_add₀ p0.ne']; rfl

/-- The first stage: a large product on which the entries have size at most `p^L`. -/
theorem denominator_step (C : X → Y → ℚ_[p]) (r : ℕ)
    (hr : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → n ≤ r) (M : ℝ)
    (hM : ∀ n (I : Fin n → X) (J : Fin n → Y), ‖minor C I J‖ ≤ (p:ℝ)^M) (L m : ℕ)
    (hm : ∀ n : ℕ, (n:ℝ) * L ≤ M → n ≤ m)
    (E : Finset (X × Y)) (hE : ∀ q ∈ E, C q.1 q.2 = 0) (S : Finset X) (T : Finset Y)
    (hS : S.Nonempty) (hT : T.Nonempty) (a ε : ℝ) (hε : 0 < ε) (ha : ε < a/3) (ha1 : a ≤ 1)
    (h : Dense E a S T) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, ε * (a-ε)^⌈2*m/ε⌉₊ / 2 * S.card ≤ S'.card ∧ (a-2*ε) * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', ‖C x y‖ ≤ (p:ℝ)^(L:ℤ)) ∧ Dense E (a-2*ε) S' T' := by
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (0:ℝ) < p := by linarith
  obtain ⟨n, I, J, u, h1, hu, h2⟩ := level_elim C r hr ((p:ℝ)^L) (by positivity)
  have hn : n ≤ m := by
    refine hm n ?_
    have := h1.trans (hM n I J)
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff p1] at this
    push_cast at this; linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i y, ‖C (I i) y‖ ≤ (p:ℝ)^((L:ℤ)+N) := by
    obtain ⟨B, hB⟩ := Finite.exists_le (fun q : Fin n × Y => ‖C (I q.1) q.2‖)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B p1
    refine ⟨N, fun i y => (hB (i, y)).trans (hN.le.trans ?_)⟩
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ p1.le (by omega)
  let g : ℚ_[p] := (p : ℚ_[p])^((L:ℤ)+N)
  have hg : ‖g‖ = (p:ℝ)^(-((L:ℤ)+N)) := norm_p_zpow' _
  let w : Y → Fin n → ℚ_[p] := fun y i => g * C (I i) y
  have hw : ∀ y i, ‖w y i‖ ≤ 1 := by
    intro y i
    simp only [w, norm_mul, hg]
    calc _ ≤ (p:ℝ)^(-((L:ℤ)+N)) * (p:ℝ)^((L:ℤ)+N) := by gcongr; exact hN i y
      _ = 1 := by rw [← zpow_add₀ p0.ne']; simp
  have hB : ∀ x y, g * (∑ i, u x i * C (I i) y) = ∑ i, u x i * w y i := by
    intro x y
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp only [w]; ring
  have key : ∀ x y, ∑ i, res N (u x i) * res N (w y i) = 0 ↔ ‖C x y‖ ≤ (p:ℝ)^(L:ℤ) := by
    intro x y
    rw [← res_sum N _ _ (hu _) (hw _), res_eq_zero _ _ (sum_integral _ _ (hu _) (hw _)), ← hB,
      norm_mul, hg]
    have e1 : (p:ℝ)^(-((L:ℤ)+N)) * ‖∑ i, u x i * C (I i) y‖ ≤ (p:ℝ)^(-(N:ℤ)) ↔
        ‖∑ i, u x i * C (I i) y‖ ≤ (p:ℝ)^(L:ℤ) := by
      have : (p:ℝ)^(-(N:ℤ)) = (p:ℝ)^(-((L:ℤ)+N)) * (p:ℝ)^(L:ℤ) := by
        rw [← zpow_add₀ p0.ne']; congr 1; ring
      rw [this]
      exact mul_le_mul_iff_right₀ (by positivity)
    rw [e1]
    have h3 := h2 x y
    rw [← zpow_natCast] at h3
    constructor
    · intro h4
      have : C x y = (C x y - ∑ i, u x i * C (I i) y) + ∑ i, u x i * C (I i) y := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h3 h4)
    · intro h4
      have : ∑ i, u x i * C (I i) y = C x y - (C x y - ∑ i, u x i * C (I i) y) := by ring
      rw [this, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h4 (by rwa [norm_neg]))
  obtain ⟨S', hS', T', hT', h3, h4, h5, h6⟩ := residue_sample N n (fun x i => res N (u x i))
    (fun y i => res N (w y i)) E S T
    (fun q hq _ _ => (key _ _).2 (by rw [hE q hq, norm_zero]; positivity)) a ε hε ha hS hT h
  refine ⟨S', hS', T', hT', le_trans ?_ h3, h4, fun x hx y hy => (key x y).1 (h5 x hx y hy), h6⟩
  have hh : (a-ε)^⌈2*(m:ℝ)/ε⌉₊ ≤ (a-ε)^⌈2*(n:ℝ)/ε⌉₊ := by
    refine pow_le_pow_of_le_one (by linarith) (by linarith) ?_
    have : (n:ℝ) ≤ m := by exact_mod_cast hn
    gcongr
  gcongr

/-- The last stage: small entries force small rank, and sampling gives exact zeros. -/
theorem final_step (C : X → Y → ℚ_[p]) (r : ℕ)
    (hr : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → n ≤ r) (M : ℝ)
    (hM : ∀ n (I : Fin n → X) (J : Fin n → Y), minor C I J ≠ 0 → (p:ℝ)^(-M) ≤ ‖minor C I J‖) (L m : ℕ)
    (hm : ∀ n : ℕ, (n:ℝ) * L ≤ M → n ≤ m)
    (E : Finset (X × Y)) (hE : ∀ q ∈ E, C q.1 q.2 = 0) (S : Finset X) (T : Finset Y)
    (hS : S.Nonempty) (hT : T.Nonempty) (a ε : ℝ) (hε : 0 < ε) (ha : ε < a/3)
    (h : Dense E a S T) (hs : ∀ x ∈ S, ∀ y ∈ T, ‖C x y‖ ≤ (p:ℝ)^(-(L:ℤ))) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, ε * (a-ε)^⌈2*m/ε⌉₊ / 2 * S.card ≤ S'.card ∧ (a-2*ε) * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', C x y = 0) ∧ Dense E (a-2*ε) S' T' := by
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (0:ℝ) < p := by linarith
  obtain ⟨n, hn, I, J, u, hI, hJ, h0, hu, hC⟩ := elim_on C r hr S T
  have hnm : n ≤ m := by
    refine hm n ?_
    have := (hM n I J h0).trans (minor_integral C _ (by positivity) I J
      (fun i j => hs _ (hI i) _ (hJ j)))
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul p0.le,
      Real.rpow_le_rpow_left_iff p1] at this
    push_cast at this; linarith
  let W : Submodule ℚ_[p] (Y → ℚ_[p]) := Submodule.span ℚ_[p] (Set.range fun i => C (I i))
  have hW : Module.finrank ℚ_[p] W ≤ m := by
    have := finrank_range_le_card (R := ℚ_[p]) (fun i => C (I i))
    rw [Fintype.card_fin] at this
    exact this.trans hnm
  exact row_sample C W m hW E S T (fun x hx => ⟨∑ i, u x i • C (I i),
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
    fun y hy => by rw [hC x hx y hy, Finset.sum_apply]; rfl⟩) (fun q hq _ _ => hE q hq) a ε hε ha hS hT h

end FiniteMath.SymmCount
