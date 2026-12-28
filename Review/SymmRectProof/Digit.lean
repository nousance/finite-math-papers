module

public import Review.SymmPrimeProof.Pieces
public import Review.SymmRectProof.Local

@[expose] public section

/-! # One digit -/

set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteMath.SymmRect
open FiniteMath.SymmCount FiniteMath.SymmPrime Finset Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [Fintype X] [Fintype Y]

theorem factor {F : Type} [Field F] (M : Matrix X Y F) :
    ∃ (u : X → Fin M.rank → F) (w : Y → Fin M.rank → F), ∀ x y, M x y = ∑ i, u x i * w y i := by
  let W := Submodule.span F (Set.range M.row)
  let b : Basis (Fin M.rank) F W := finBasisOfFinrankEq F W (Matrix.finrank_span_range_row M)
  let r : X → W := fun x => ⟨M x, Submodule.subset_span ⟨x, rfl⟩⟩
  refine ⟨fun x i => b.repr (r x) i, fun y i => (b i).1 y, fun x y => ?_⟩
  have := congrArg (fun v : W => v.1 y) (b.sum_repr (r x))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at this
  exact this.symm

theorem finrank_bits (R : Type) [AddCommGroup R] [Module (ZMod p) R] [Finite R] :
    (finrank (ZMod p) R : ℝ) ≤ Real.logb 2 (Nat.card R) := by
  have := Fintype.ofFinite R
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Nat.cast_pow, Real.logb_pow]
  have : (1:ℝ) ≤ Real.logb 2 p := by
    rw [Real.le_logb_iff_rpow_le (by norm_num)
      (by exact_mod_cast (Fact.out : p.Prime).pos), Real.rpow_one]
    exact_mod_cast (Fact.out : p.Prime).two_le
  nlinarith [Nat.cast_nonneg (α := ℝ) (finrank (ZMod p) R)]

/-- On two spread pieces with many zeros the rows lie in a small space. -/
theorem pieces_rows {r m : ℕ} {K : ℝ} (hm : GrowthAt p K m) (u : X → Fin r → ZMod p)
    (w : Y → Fin r → ZMod p) (P : Finset X) (Q : Finset Y) (hP : P.Nonempty) (hQ : Q.Nonempty)
    {m₁ m₂ : ℝ} (sP : Piece p K u m₁ P) (sQ : Piece p K w m₂ Q) (E : Finset (X × Y))
    (hE : ∀ q ∈ E, q.1 ∈ P → q.2 ∈ Q → ∑ i, u q.1 i * w q.2 i = 0) (ρ : ℝ) (hρ : 1 < p * ρ)
    (hd : Dense E ρ P Q) :
    ∃ W : Submodule (ZMod p) (Y → ZMod p), (finrank (ZMod p) W : ℝ) ≤ cost m ((p*ρ-1)/p) + 2 ∧
      ∀ x ∈ P, ∃ g ∈ W, ∀ y ∈ Q, ∑ i, u x i * w y i = g y := by
  obtain ⟨-, H, a, ha, sH⟩ := sP
  obtain ⟨-, J, b, hb, sJ⟩ := sQ
  have key := pieces_image hm (dot r p) u w P Q hP hQ H a ha sH J b hb sJ 0 ρ hρ (by
    refine hd.trans ?_
    exact_mod_cast card_le_card_of_injOn id (fun q hq => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨mem_product.2 ⟨h2, h3⟩, hE q h1 h2 h3⟩) Function.injective_id.injOn)
  let T := restrict (dot r p) H J
  let B : Q → J := fun y => ⟨w y.1 - b, hb y.1 y.2⟩
  have hz : ∀ f : J →+ ZMod p, p • f = 0 := fun f => by ext x; simp
  let R : Submodule (ZMod p) (Y → ZMod p) :=
    { carrier := {g | ∃ f ∈ T.range, ∀ y, g y = if h : y ∈ Q then f (B ⟨y, h⟩) else 0}
      add_mem' := by
        rintro g g' ⟨f, hf, e⟩ ⟨f', hf', e'⟩
        refine ⟨f + f', T.range.add_mem hf hf', fun y => ?_⟩
        rw [Pi.add_apply, e, e']; by_cases h : y ∈ Q <;> simp [h]
      zero_mem' := ⟨0, T.range.zero_mem, fun y => by simp⟩
      smul_mem' := by
        rintro c g ⟨f, hf, e⟩
        refine ⟨c.val • f, T.range.nsmul_mem hf _, fun y => ?_⟩
        rw [Pi.smul_apply, e]
        by_cases h : y ∈ Q
        · simp only [h, dite_true, AddMonoidHom.nsmul_apply, smul_eq_mul, nsmul_eq_mul,
            ZMod.natCast_zmod_val]
        · simp [h] }
  have cR : (finrank (ZMod p) R : ℝ) ≤ cost m ((p*ρ-1)/p) := by
    refine (finrank_bits (p := p) R).trans (le_trans ?_ key)
    have hc : Nat.card R ≤ Nat.card T.range := by
      choose f hf e using fun g : R => g.2
      refine Nat.card_le_card_of_injective (fun g => (⟨f g, hf g⟩ : T.range)) ?_
      intro g g' h
      have h' : f g = f g' := congrArg Subtype.val h
      exact Subtype.ext (funext fun y => by rw [e g y, e g' y, h'])
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.card_pos)
      (by exact_mod_cast hc)
  let v₁ : Y → ZMod p := fun y => dot r p a (w y)
  let v₂ : Y → ZMod p := fun _ => 1
  refine ⟨R ⊔ Submodule.span (ZMod p) {v₁, v₂}, ?_, fun x hx => ?_⟩
  · have h2 : finrank (ZMod p) (Submodule.span (ZMod p) {v₁, v₂}) ≤ 2 := by
      have := finrank_span_finset_le_card (R := ZMod p) ({v₁, v₂} : Finset (Y → ZMod p))
      rw [coe_insert, coe_singleton] at this
      exact this.trans card_le_two
    have h3 := Submodule.finrank_add_le_finrank_add_finrank R (Submodule.span (ZMod p) {v₁, v₂})
    have h4 : (finrank (ZMod p) ↥(R ⊔ Submodule.span (ZMod p) {v₁, v₂}) : ℝ) ≤
        finrank (ZMod p) R + 2 := by exact_mod_cast h3.trans (add_le_add_right h2 _)
    linarith
  · refine ⟨(fun y => if h : y ∈ Q then T ⟨u x - a, ha x hx⟩ (B ⟨y, h⟩) else 0) +
      (v₁ + (dot r p (u x) b + - dot r p a b) • v₂),
      Submodule.add_mem_sup ⟨_, ⟨_, rfl⟩, fun y => rfl⟩ (Submodule.add_mem _
        (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))),
      fun y hy => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, hy, dite_true, smul_eq_mul, v₂, mul_one, v₁]
    have : T ⟨u x - a, ha x hx⟩ (B ⟨y, hy⟩) = dot r p (u x - a) (w y - b) := rfl
    rw [this, map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, ← dot_apply]
    abel

/-- One digit for a matrix modulo `p`. -/
theorem digit_core {m d r : ℕ} {K : ℝ} (hK : 1 ≤ K) (hm : GrowthAt p K m) (M : Matrix X Y (ZMod p))
    (hr : M.rank ≤ r) (E : Finset (X × Y)) (S : Finset X) (T : Finset Y) (hS : S.Nonempty)
    (hT : T.Nonempty) (hE : ∀ q ∈ E, q.1 ∈ S → q.2 ∈ T → M q.1 q.2 = 0) (δ a b : ℝ)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (ha : δ/2 ≤ a) (b0 : 0 < b) (hb : b ≤ δ/64)
    (hp : 4/δ < p) (h : Dense E a S T) (hD : cost m (1/(3*p)) + 2 ≤ d) :
    ∃ S' ⊆ S, ∃ T' ⊆ T,
      b * (δ/4)^⌈2*d/b⌉₊ / 2 * (b * (2:ℝ)^(-(r:ℝ) / K)) * S.card ≤ S'.card ∧
      b * (δ/4)^⌈2*d/b⌉₊ / 2 * (b * (2:ℝ)^(-(r:ℝ) / K)) * T.card ≤ T'.card ∧
      (∀ x ∈ S', ∀ y ∈ T', M x y = 0) ∧ Dense E (a-4*b) S' T' := by
  obtain ⟨u, w, hM⟩ := factor M
  have K0 : 0 < K := by linarith
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set m' : ℝ := b * (2:ℝ)^(-(r:ℝ) / K) with hm'
  have m0 : 0 < m' := by positivity
  have cV : Real.logb p (Fintype.card (Fin M.rank → ZMod p)) = M.rank := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.logb_pow,
      Real.logb_self_eq_one p1, mul_one]
  have g : ∀ {Z : Type} [Fintype Z] (f : Z → Fin M.rank → ZMod p) (S : Finset Z), S.Nonempty →
      ∀ S' ⊆ S, b * S.card ≤ S'.card → ∃ P ⊆ S', P.Nonempty ∧ Piece p K f (m' * S.card) P := by
    intro Z _ f S hS S' _ hS'
    have s0 : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hne : S'.Nonempty := card_pos.1 (by
      have : (0:ℝ) < S'.card := lt_of_lt_of_le (by positivity) hS'
      exact_mod_cast this)
    obtain ⟨P, hP, h1, h2, h3⟩ := spread_piece p K K0 f S' hne
    refine ⟨P, hP, h1, ?_, h3⟩
    rw [cV] at h2
    refine le_trans ?_ h2
    have : (2:ℝ)^(-(r:ℝ) / K) ≤ (2:ℝ)^(-(M.rank:ℝ) / K) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (M.rank : ℝ) ≤ r := by exact_mod_cast hr
      gcongr
    rw [hm', mul_right_comm]; gcongr
  obtain ⟨P, hPS, Q, hQT, hP, hQ, gP, gQ, dPQ⟩ := pick_pair E S T hS hT a b b0 (by linarith) h _ _
    (g u S hS) (g w T hT)
  have hE' : ∀ q ∈ E, q.1 ∈ P → q.2 ∈ Q → ∑ i, u q.1 i * w q.2 i = 0 :=
    fun q hq h1 h2 => by rw [← hM]; exact hE q hq (hPS h1) (hQT h2)
  have hpρ : 4/3 < p * (δ/3) := by rw [div_lt_iff₀ δ0] at hp; linarith
  obtain ⟨W, hW, hrow⟩ := pieces_rows hm u w P Q hP hQ gP gQ E hE' (δ/3) (by linarith)
    (dPQ.mono (by linarith))
  have hc : cost m ((p*(δ/3)-1)/p) ≤ cost m (1/(3*p)) := by
    unfold cost
    have h1 : 1/(3*(p:ℝ)) ≤ (p*(δ/3)-1)/p := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h0 : 0 < 1/(3*(p:ℝ)) := by positivity
    have : Real.logb 2 (1/((p*(δ/3)-1)/p)) ≤ Real.logb 2 (1/(1/(3*(p:ℝ)))) :=
      Real.logb_le_logb_of_le (by norm_num) (by have := h0.trans_le h1; positivity)
        (one_div_le_one_div_of_le h0 h1)
    gcongr
  have hW' : finrank (ZMod p) W ≤ d := by
    exact_mod_cast hW.trans ((add_le_add_left hc 2).trans hD)
  obtain ⟨S', hS', T', hT', h1, h2, h3, h4⟩ := row_sample (fun x y => M x y) W d hW' E P Q
    (fun x hx => by
      obtain ⟨g, hg, e⟩ := hrow x hx
      exact ⟨g, hg, fun y hy => by rw [hM]; exact e y hy⟩)
    (fun q hq h1 h2 => by simpa only [hM] using hE' q hq h1 h2)
    (a-2*b) b b0 (by linarith) hP hQ dPQ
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

end FiniteMath.SymmRect
