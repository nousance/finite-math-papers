module

public import Review.SymmCountRectangleProof.Dual
public import Review.SymmCountRectangleProof.Finsets

@[expose] public section

/-! # Forcing one more `p`-adic digit to vanish -/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section
namespace FiniteMath.SymmCount
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem marks_left (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) :
    marks E S T = ∑ x ∈ S, marks E {x} T := by
  unfold marks
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
    (fun q hq => (mem_filter.1 hq).2.1)]
  refine sum_congr rfl fun x hx => congrArg card ?_
  ext q; simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨⟨h1, _, h3⟩, h⟩; exact ⟨h1, h, h3⟩
  · rintro ⟨h1, h, h3⟩; exact ⟨⟨h1, h ▸ hx, h3⟩, h⟩

theorem marks_right (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) :
    marks E S T = ∑ y ∈ T, marks E S {y} := by
  unfold marks
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := T)
    (fun q hq => (mem_filter.1 hq).2.2)]
  refine sum_congr rfl fun x hx => congrArg card ?_
  ext q; simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h⟩; exact ⟨h1, h2, h⟩
  · rintro ⟨h1, h2, h⟩; exact ⟨⟨h1, h2, h ▸ hx⟩, h⟩

theorem marks_le (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) :
    marks E S T ≤ S.card * T.card := by
  rw [← card_product]
  exact card_le_card fun q hq => mem_product.2 (mem_filter.1 hq).2

/-- Large good pieces on both sides which keep the marked density up to `2b`. -/
theorem pick_pair (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) (hS : S.Nonempty)
    (hT : T.Nonempty) (a b : ℝ) (hb : 0 < b) (hab : 2*b ≤ a) (h : Dense E a S T)
    (g₁ : Finset X → Prop) (g₂ : Finset Y → Prop)
    (h1 : ∀ S' ⊆ S, b * S.card ≤ S'.card → ∃ P ⊆ S', P.Nonempty ∧ g₁ P)
    (h2 : ∀ T' ⊆ T, b * T.card ≤ T'.card → ∃ Q ⊆ T', Q.Nonempty ∧ g₂ Q) :
    ∃ P ⊆ S, ∃ Q ⊆ T, P.Nonempty ∧ Q.Nonempty ∧ g₁ P ∧ g₂ Q ∧ Dense E (a-2*b) P Q := by
  have t0 : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
  obtain ⟨P, hPS, hP, gP, dP⟩ := pick_piece g₁ S hS (fun x => (marks E {x} T : ℝ) / T.card)
    (fun x => by
      rw [div_le_one t0]; have := marks_le E {x} T; rw [card_singleton, one_mul] at this
      exact_mod_cast this) a b (by
      rw [← sum_div, le_div_iff₀ t0, mul_assoc]
      refine h.trans (le_of_eq ?_)
      rw [marks_left]; push_cast; rfl) (by linarith) h1
  have p0 : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
  rw [← sum_div, le_div_iff₀ t0, mul_assoc, ← Nat.cast_sum, ← marks_left] at dP
  obtain ⟨Q, hQT, hQ, gQ, dQ⟩ := pick_piece g₂ T hT (fun y => (marks E P {y} : ℝ) / P.card)
    (fun x => by
      rw [div_le_one p0]; have := marks_le E P {x}; rw [card_singleton, mul_one] at this
      exact_mod_cast this) (a-b) b (by
      rw [← sum_div, le_div_iff₀ p0, mul_assoc, mul_comm (T.card : ℝ)]
      refine dP.trans (le_of_eq ?_)
      rw [marks_right]; push_cast; rfl) (by linarith) h2
  rw [← sum_div, le_div_iff₀ p0, mul_assoc, ← Nat.cast_sum, ← marks_right] at dQ
  refine ⟨P, hPS, Q, hQT, hP, hQ, gP, gQ, ?_⟩
  unfold Dense
  rw [mul_comm (P.card : ℝ)]
  refine le_trans (le_of_eq ?_) dQ
  ring

/-- A piece spread in its coset of a subgroup. -/
def Piece {V : Type} [AddCommGroup V] [Fintype V] (p : ℕ) (K : ℝ) (f : X → V) (m : ℝ)
    (P : Finset X) : Prop :=
  m ≤ P.card ∧ ∃ (H : AddSubgroup V) (c : V) (hc : ∀ x ∈ P, f x - c ∈ H),
    SpreadMod p K (labelLaw (fun x : P => (⟨f x.1 - c, hc x.1 x.2⟩ : H)) (fun _ => (1:ℝ) / P.card))

/-- The dot product as a pairing. -/
def dot (r q : ℕ) : (Fin r → ZMod q) →+ (Fin r → ZMod q) →+ ZMod q :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun w => ∑ i, u i * w i)
    (fun a b => by simp [mul_add, sum_add_distrib]))
    (fun a b => by ext w; simp [add_mul, sum_add_distrib])

theorem dot_apply (r q : ℕ) (u w : Fin r → ZMod q) : dot r q u w = ∑ i, u i * w i := rfl

variable {p k r : ℕ} [Fact p.Prime]

/-- On two spread pieces with many zeros modulo `p^k`, the rows modulo `p` lie in a small space. -/
theorem pieces_rank {c : ℕ} (hc : CharBound p c) (hk : k ≠ 0) (K : ℝ) (hK : 1 ≤ K)
    (u : X → Fin r → ZMod (p^k)) (w : Y → Fin r → ZMod (p^k)) (P : Finset X) (Q : Finset Y)
    (hP : P.Nonempty) (hQ : Q.Nonempty) {m₁ m₂ : ℝ} [NeZero (p^k)] (sP : Piece p K u m₁ P)
    (sQ : Piece p K w m₂ Q) (E : Finset (X × Y))
    (hE : ∀ q ∈ E, q.1 ∈ P → q.2 ∈ Q → ∑ i, u q.1 i * w q.2 i = 0) (ρ : ℝ) (hρ : 2 ≤ (p:ℝ)^k * ρ)
    (hd : Dense E ρ P Q) (D : ℝ)
    (hD : 4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (1/(ρ/2)) + k * (2*K)^c) ≤ D) :
    ∃ W : Submodule (ZMod p) (Y → ZMod p), (Module.finrank (ZMod p) W : ℝ) ≤ D + 2 ∧
      ∀ x ∈ P, ∃ g ∈ W, ∀ y ∈ Q,
        ZMod.castHom (dvd_pow_self p hk) (ZMod p) (∑ i, u x i * w y i) = g y := by
  obtain ⟨-, H, a, ha, sH⟩ := sP
  obtain ⟨-, J, b, hb, sJ⟩ := sQ
  have p0 : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
  have q0 : (0:ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  let T : H →+ J →+ ZMod (p^k) :=
    AddMonoidHom.mk' (fun h => (dot r (p^k) h.1).comp J.subtype) (fun x y => by
      ext l; simp [map_add])
  let A : P → H := fun x => ⟨u x.1 - a, ha x.1 x.2⟩
  let B : Q → J := fun y => ⟨w y.1 - b, hb y.1 y.2⟩
  let z : X → Y → ZMod (p^k) := fun x y => dot r (p^k) (u x) (w y)
  have ez : ∀ (x : P) (y : Q), z x.1 y.1 = T (A x) (B y) +
      (dot r (p^k) a (w y.1) + dot r (p^k) (u x.1) b + - dot r (p^k) a b) := by
    intro x y
    have : T (A x) (B y) = dot r (p^k) (u x.1 - a) (w y.1 - b) := rfl
    rw [this, map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply]
    simp only [z]; abel
  have ρ0 : 0 < ρ := by
    by_contra h; push Not at h
    have : (0:ℝ) ≤ (p:ℝ)^k := by positivity
    nlinarith [mul_nonneg this (neg_nonneg.2 h)]
  obtain ⟨ψ, hψ, hbias⟩ := fourier_bias (q := p^k) P Q hP hQ z ρ (by push_cast; exact hρ)
    (marks E P Q) hd (by
      refine card_le_card_of_injOn id (fun q hq => ?_) Function.injective_id.injOn
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨mem_product.2 ⟨h2, h3⟩, hE q h1 h2 h3⟩)
  have key := image_bound hc T ψ K hK P Q (fun _ => (1:ℝ)/P.card) (fun _ => (1:ℝ)/Q.card)
    (fun _ => by positivity) (by simp [p0.ne']) (fun _ => by positivity) (by simp [q0.ne'])
    A B sH sJ (fun x => ψ (dot r (p^k) (u x.1) b)) (fun y => ψ (dot r (p^k) a (w y.1) + - dot r (p^k) a b))
    (fun _ => (AddChar.norm_apply _ _).le) (fun _ => (AddChar.norm_apply _ _).le) (ρ/2) (by linarith) (by
      have e : ∑ i : P, ∑ j : Q, (((1:ℝ)/P.card : ℝ) : ℂ) * (((1:ℝ)/Q.card : ℝ) : ℂ) *
          (ψ (dot r (p^k) (u i.1) b) * ψ (dot r (p^k) a (w j.1) + - dot r (p^k) a b) *
            ψ (T (A i) (B j))) =
          (((1:ℝ)/P.card * ((1:ℝ)/Q.card) : ℝ) : ℂ) * ∑ x ∈ P, ∑ y ∈ Q, ψ (z x y) := by
        rw [← sum_coe_sort P, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_coe_sort Q, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [ez, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        push_cast
        congr 2
        abel
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ρ/2 = 1/P.card * (1/Q.card) * (ρ/2 * (P.card * Q.card)) := by field_simp
        _ ≤ _ := by gcongr)
  obtain ⟨W, hW, dW⟩ := digits_span k hk T ψ hψ
  let π := ZMod.castHom (dvd_pow_self p hk) (ZMod p)
  -- extend by zero from the labels of `Q`
  let R : (J → ZMod p) →ₗ[ZMod p] (Y → ZMod p) :=
    { toFun := fun g y => if h : y ∈ Q then g (B ⟨y, h⟩) else 0
      map_add' := fun f g => by ext y; by_cases h : y ∈ Q <;> simp [h]
      map_smul' := fun t g => by ext y; by_cases h : y ∈ Q <;> simp [h] }
  let v₁ : Y → ZMod p := fun y => π (dot r (p^k) a (w y))
  let v₂ : Y → ZMod p := fun _ => 1
  refine ⟨W.map R ⊔ Submodule.span (ZMod p) {v₁, v₂}, ?_, fun x hx => ?_⟩
  · have h1 : Module.finrank (ZMod p) (W.map R) ≤ Module.finrank (ZMod p) W :=
      Submodule.finrank_map_le _ _
    have h2 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {v₁, v₂}) ≤ 2 := by
      have := finrank_span_finset_le_card (R := ZMod p) ({v₁, v₂} : Finset (Y → ZMod p))
      rw [coe_insert, coe_singleton] at this
      exact this.trans card_le_two
    have h3 := Submodule.finrank_add_le_finrank_add_finrank (W.map R) (Submodule.span (ZMod p) {v₁, v₂})
    have h4 : (Module.finrank (ZMod p) ↥(W.map R ⊔ Submodule.span (ZMod p) {v₁, v₂}) : ℝ) ≤
        Module.finrank (ZMod p) W + 2 := by exact_mod_cast h3.trans (add_le_add h1 h2)
    linarith [dW.trans (key.trans hD)]
  · refine ⟨R (digits p k hk T (A ⟨x, hx⟩)) +
      (v₁ + (π (dot r (p^k) (u x) b + - dot r (p^k) a b)) • v₂),
      Submodule.add_mem_sup (Submodule.mem_map_of_mem (hW _)) (Submodule.add_mem _
        (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))),
      fun y hy => ?_⟩
    have e1 : R (digits p k hk T (A ⟨x, hx⟩)) y = π (T (A ⟨x, hx⟩) (B ⟨y, hy⟩)) := dif_pos hy
    change π (z x y) = R (digits p k hk T (A ⟨x, hx⟩)) y + (π (dot r (p^k) a (w y)) +
      π (dot r (p^k) (u x) b + - dot r (p^k) a b) • (1 : ZMod p))
    rw [e1, ez ⟨x, hx⟩ ⟨y, hy⟩, smul_eq_mul, mul_one, ← map_add, ← map_add, add_assoc]

/-- One digit: a table which is a dot product modulo `p^k` vanishes modulo `p` on a large
product, and the marked density drops by at most `4b`. -/
theorem digit_step {c : ℕ} (hc : CharBound p c) (hk : k ≠ 0) (K : ℝ) (hK : 1 ≤ K)
    (u : X → Fin r → ZMod (p^k)) (w : Y → Fin r → ZMod (p^k)) (E : Finset (X × Y))
    (S : Finset X) (T : Finset Y) (hS : S.Nonempty) (hT : T.Nonempty)
    (hE : ∀ q ∈ E, q.1 ∈ S → q.2 ∈ T → ∑ i, u q.1 i * w q.2 i = 0) (δ a b : ℝ)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (ha : δ/2 ≤ a) (b0 : 0 < b) (hb : b ≤ δ/64)
    (hq : 6/δ ≤ (p:ℝ)^k) (h : Dense E a S T) (d : ℕ)
    (hD : 4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (6/δ) + k * (2*K)^c) + 2 ≤ d) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      b * (δ/4)^⌈2*d/b⌉₊ / 2 * (b * (2:ℝ)^(-((k:ℝ)*r) / K)) * S.card ≤ S'.card ∧
      b * (δ/4)^⌈2*d/b⌉₊ / 2 * (b * (2:ℝ)^(-((k:ℝ)*r) / K)) * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T',
        ZMod.castHom (dvd_pow_self p hk) (ZMod p) (∑ i, u x i * w y i) = 0) ∧
      Dense E (a-4*b) S' T' := by
  haveI : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have K0 : 0 < K := by linarith
  set m : ℝ := b * (2:ℝ)^(-((k:ℝ)*r) / K) with hm
  have m0 : 0 < m := by positivity
  have cV : Real.logb p (Fintype.card (Fin r → ZMod (p^k))) = (k:ℝ)*r := by
    have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one p1]; push_cast; ring
  have g : ∀ {Z : Type} [Fintype Z] (f : Z → Fin r → ZMod (p^k)) (S : Finset Z), S.Nonempty →
      ∀ S' ⊆ S, b * S.card ≤ S'.card → ∃ P ⊆ S', P.Nonempty ∧ Piece p K f (m * S.card) P := by
    intro Z _ f S hS S' _ hS'
    have s0 : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hne : S'.Nonempty := card_pos.1 (by
      have : (0:ℝ) < S'.card := lt_of_lt_of_le (by positivity) hS'
      exact_mod_cast this)
    obtain ⟨P, hP, h1, h2, h3⟩ := spread_piece p K K0 f S' hne
    refine ⟨P, hP, h1, ?_, h3⟩
    rw [cV] at h2
    refine le_trans ?_ h2
    rw [hm, mul_right_comm]; gcongr
  obtain ⟨P, hPS, Q, hQT, hP, hQ, gP, gQ, dPQ⟩ := pick_pair E S T hS hT a b b0 (by linarith) h _ _
    (g u S hS) (g w T hT)
  have hE' : ∀ q ∈ E, q.1 ∈ P → q.2 ∈ Q → ∑ i, u q.1 i * w q.2 i = 0 :=
    fun q hq h1 h2 => hE q hq (hPS h1) (hQT h2)
  obtain ⟨W, hW, hrow⟩ := pieces_rank hc hk K hK u w P Q hP hQ gP gQ E hE' (δ/3) (by
    rw [div_le_iff₀ δ0] at hq; linarith) (dPQ.mono (by linarith)) _ (by
    have : (1:ℝ)/(δ/3/2) = 6/δ := by field_simp; norm_num
    rw [this])
  have hW' : Module.finrank (ZMod p) W ≤ d := by exact_mod_cast hW.trans hD
  obtain ⟨S', hS', T', hT', h1, h2, h3, h4⟩ := row_sample
    (fun x y => ZMod.castHom (dvd_pow_self p hk) (ZMod p) (∑ i, u x i * w y i)) W d hW' E P Q hrow
    (fun q hq h1 h2 => by rw [hE' q hq h1 h2, map_zero]) (a-2*b) b b0 (by linarith) hP hQ dPQ
  have s0 : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have t0 : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
  refine ⟨S', hS'.trans hPS, T', hT'.trans hQT, ?_, ?_, h3, h4.mono (by linarith)⟩
  · refine le_trans ?_ h1
    rw [mul_assoc]
    have := gP.1
    have h5 : (δ/4)^⌈2*d/b⌉₊ ≤ (a-2*b-b)^⌈2*d/b⌉₊ := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h6 : 0 ≤ (a-2*b-b)^⌈2*d/b⌉₊ := pow_nonneg (by linarith) _
    gcongr
  · refine le_trans ?_ h2
    rw [mul_assoc]
    have := gQ.1
    have hh : b * (δ/4)^⌈2*d/b⌉₊ / 2 ≤ a - 2*b - 2*b := by
      have : (δ/4)^⌈2*d/b⌉₊ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith
    have : 0 ≤ a - 2*b - 2*b := by linarith
    gcongr

end FiniteMath.SymmCount
