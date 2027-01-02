module

public import Review.ExpansionSuppProof.StrictChart
public import Review.ExpansionSuppProof.CircuitShape

@[expose] public section

/-! # Reduced listed spaces: one circuit or equal pair sums -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp

open Module Finset Core Correction
open Function hiding support
open scoped Classical

variable {m k : ℕ} {V : Space m}

/-- A linear identity on accepted words holds on their span. -/
theorem extend_accepted (hs : signSpan V = V) (φ : (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ y ∈ accepted V, φ (signs y) = 0) {x : Fin m → ℝ} (hx : x ∈ V) : φ x = 0 := by
  have hle : V ≤ LinearMap.ker φ := by
    rw [← hs, signSpan, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  exact hle hx

/-- In a reduced space a coordinate has one partner for a given pair sum. -/
theorem partner_unique (hr : Reduced V) (hs : signSpan V = V) (hne : (accepted V).Nonempty)
    {j l l' : Fin m} {β γ β' γ' : Bool} (h1 : j ≠ l) (h2 : j ≠ l')
    (h : ∀ x ∈ V, sign β * x j + sign γ * x l = sign β' * x j + sign γ' * x l') :
    β = β' ∧ l = l' ∧ γ = γ' := by
  have hsum : ∀ a c e u v w : Bool,
      sign a * sign u + sign c * sign v = sign (!a) * sign u + sign e * sign w →
        sign v = sign (!(a == c)) * sign u := by
    intro a c e u v w
    cases a <;> cases c <;> cases e <;> cases u <;> cases v <;> cases w <;>
      norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
  by_cases hb : β = β'
  · subst hb
    have h3 (x) (hx : x ∈ V) : sign γ * x l = sign γ' * x l' := add_left_cancel (h x hx)
    have h4 (x) (hx : x ∈ V) : x l = sign (γ == γ') * x l' := by
      rw [← sign_match, mul_assoc, ← h3 x hx, ← mul_assoc, Core.sign_mul_self, one_mul]
    have hl : l = l' := hr.2 l l' ⟨_, h4⟩
    subst hl
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨y, hy⟩ := hne
    have := mul_right_cancel₀ (sign_ne_zero (y l)) (h3 _ (mem_accepted.mp hy))
    exact FiniteMath.Review.ExpansionGeometry.sign_injective this
  · exfalso
    have hb' : β' = !β := by
      revert hb
      cases β <;> cases β' <;> decide
    subst hb'
    apply h1
    symm
    apply hr.2 l j
    refine ⟨!(β == γ), fun x hx => ?_⟩
    have := extend_accepted hs (LinearMap.proj l - sign (!(β == γ)) • LinearMap.proj j)
      (fun y hy => by
        have := hsum β γ γ' _ _ _ (h _ (mem_accepted.mp hy))
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        exact sub_eq_zero.mpr this) hx
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      sub_eq_zero] using this

theorem ternary_sign {a : ℝ} (h : ternary a) (hn : a ≠ 0) : ∃ b, a = sign b := by
  rcases h.resolve_left hn with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- The value of an output on the whole space. -/
theorem form_value (P : Chart V k) (i : Fin m) {x : Fin m → ℝ} (hx : x ∈ V) :
    x i = ∑ j ∈ support (P.form i), x (P.idx j) * coeff (P.form i) j := by
  have h : P.form i (P.read ⟨x, hx⟩) = x i := by
    rw [P.form_apply, LinearEquiv.symm_apply_apply]
  rw [← h, form_sum, ← sum_subset (subset_univ (support (P.form i)))]
  · exact sum_congr rfl fun j _ => by rw [P.read_apply]; rfl
  · intro j _ hj
    have : coeff (P.form i) j = 0 := by simpa using hj
    exact mul_eq_zero_of_right _ this

theorem pairs_of_common (P : Chart V k) (hr : Reduced V) (hc : 2 ^ k < 2 * (accepted V).card)
    (hne : P.pivots.Nonempty) (ht : ∀ i ∈ P.pivots, (support (P.form i)).card = 3)
    {a b : Fin k} (hab : a ≠ b)
    (hh : ∀ i ∈ P.pivots, a ∈ support (P.form i) ∧ b ∈ support (P.form i)) :
    ∃ f c, Matching f ∧ V = pairSpace f c := by
  have hs := P.strict_spans hc
  have hacc : (accepted V).Nonempty := by
    obtain ⟨x, hx⟩ := P.strict_inputs hc
    obtain ⟨y, hy, -⟩ := mem_image.mp hx
    exact ⟨y, hy⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨u, hu⟩ := ternary_sign (Chart.strict_ternary hc P p a) (mem_support.mp (hh p hp).1)
  obtain ⟨v, hv⟩ := ternary_sign (Chart.strict_ternary hc P p b) (mem_support.mp (hh p hp).2)
  let t : (Fin m → ℝ) → ℝ := fun x => sign u * x (P.idx a) + sign v * x (P.idx b)
  -- every output has the common pair sum and one further input
  have hthird (q) (hq : q ∈ P.pivots) : ∃ j, support (P.form q) = {a, b, j} ∧ j ≠ a ∧ j ≠ b := by
    have h1 : (((support (P.form q)).erase a).erase b).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, (hh q hq).2⟩),
        card_erase_of_mem (hh q hq).1, ht q hq]
    obtain ⟨j, hj⟩ := card_eq_one.mp h1
    have hj' : j ∈ ((support (P.form q)).erase a).erase b := by rw [hj]; simp
    simp only [mem_erase] at hj'
    refine ⟨j, ?_, hj'.2.1, hj'.1⟩
    rw [← hj, insert_erase (mem_erase.mpr ⟨hab.symm, (hh q hq).2⟩), insert_erase (hh q hq).1]
  have hrow (q) (hq : q ∈ P.pivots) (j) (hj : support (P.form q) = {a, b, j}) (hja : j ≠ a)
      (hjb : j ≠ b) : ∃ β γ, ∀ x ∈ V, sign β * x q + sign γ * x (P.idx j) = t x := by
    obtain ⟨e, he⟩ := P.strict_aligned hc hp q
    have ha := he a (mem_support.mp (hh p hp).1) (mem_support.mp (hh q hq).1)
    have hb := he b (mem_support.mp (hh p hp).2) (mem_support.mp (hh q hq).2)
    obtain ⟨w, hw⟩ := ternary_sign (Chart.strict_ternary hc P q j)
      (mem_support.mp (by rw [hj]; simp : j ∈ support (P.form q)))
    refine ⟨e, !(e == w), fun x hx => ?_⟩
    have h := form_value P q hx
    rw [hj, sum_insert (by simp [hab, hja.symm]), sum_insert (by simp [hjb.symm]), sum_singleton,
      ha, hb, hu, hv, hw] at h
    have hneg : sign (!(e == w)) = -(sign e * sign w) := by
      cases e <;> cases w <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
    have hee : sign e * sign e = 1 := Core.sign_mul_self e
    rw [hneg, h]
    linear_combination (sign u * x (P.idx a) + sign v * x (P.idx b)) * hee
  have hex (i : Fin m) : ∃ j β γ, i ≠ j ∧ ∀ x ∈ V, sign β * x i + sign γ * x j = t x := by
    by_cases hi : i ∈ P.pivots
    · obtain ⟨j, hj, hja, hjb⟩ := hthird i hi
      obtain ⟨β, γ, h⟩ := hrow i hi j hj hja hjb
      exact ⟨P.idx j, β, γ, (P.mem_pivots.mp hi j).symm, h⟩
    rw [P.mem_pivots] at hi
    push Not at hi
    obtain ⟨j, rfl⟩ := hi
    by_cases hja : j = a
    · subst hja
      exact ⟨P.idx b, u, v, P.idx.injective.ne hab, fun x _ => rfl⟩
    by_cases hjb : j = b
    · subst hjb
      exact ⟨P.idx a, v, u, P.idx.injective.ne hab.symm, fun x _ => add_comm _ _⟩
    obtain ⟨q, hq, hn⟩ := P.exists_pivot (j := j) (hr.1 _)
    obtain ⟨l, hl, hla, hlb⟩ := hthird q hq
    have hjl : j = l := by
      have : j ∈ support (P.form q) := mem_support.mpr hn
      rw [hl] at this
      simpa [hja, hjb] using this
    subst hjl
    obtain ⟨β, γ, h⟩ := hrow q hq j hl hla hlb
    exact ⟨q, γ, β, P.mem_pivots.mp hq j, fun x hx => by rw [add_comm]; exact h x hx⟩
  choose f β γ hf using hex
  have hsym (i) : f (f i) = i ∧ β (f i) = γ i := by
    have h := partner_unique hr hs hacc (hf (f i)).1 (hf i).1.symm (β := β (f i)) (γ := γ (f i))
      (β' := γ i) (γ' := β i) fun x hx => by
        rw [(hf (f i)).2 x hx, add_comm, (hf i).2 x hx]
    exact ⟨h.2.1, h.1⟩
  have hm : Matching f := fun i => ⟨(hsym i).1, (hf i).1.symm⟩
  refine ⟨f, β, hm, ?_⟩
  have hle : V ≤ pairSpace f β := fun x hx => mem_pairSpace.mpr fun i j => by
    rw [(hsym i).2, (hsym j).2, (hf i).2 x hx, (hf j).2 x hx]
  obtain ⟨l, hl, e, he⟩ := matching_list hm
  have hpos : 0 < l := by
    have := p.isLt
    omega
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [finrank_pairSpace e he hpos, P.dim]
  -- distinct outputs use distinct further inputs
  have hcount : P.pivots.card ≤ ((univ.erase a).erase b).card := by
    have : Nonempty (Fin k) := ⟨a⟩
    choose! w hw using hthird
    apply card_le_card_of_injOn w
    · intro q hq
      exact mem_erase.mpr ⟨(hw q hq).2.2, mem_erase.mpr ⟨(hw q hq).2.1, mem_univ _⟩⟩
    · intro q hq q' hq' h
      apply P.strict_support hr hc hq
      rw [(hw q hq).1, (hw q' hq').1, h]
  rw [P.card_pivots, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hcount
  have h1 : (univ.erase a).Nonempty := ⟨b, mem_erase.mpr ⟨hab.symm, mem_univ _⟩⟩
  have h2 : 2 ≤ k := by
    have h3 := card_le_univ ({a, b} : Finset (Fin k))
    rwa [card_pair hab, Fintype.card_fin] at h3
  omega

/-- With one row, the space is a single circuit on four, six or eight labels. -/
theorem circuit_of_single (P : Chart V k) (hr : Reduced V) (hc : 2 ^ k < 2 * (accepted V).card)
    (h1 : P.pivots.card = 1) : (m = 4 ∨ m = 6 ∨ m = 8) ∧ ∃ c, V = circuitSpace c := by
  obtain ⟨p, hp⟩ := card_eq_one.mp h1
  have hp' : p ∈ P.pivots := by rw [hp]; simp
  have hall : support (P.form p) = univ := eq_univ_of_forall fun j => by
    obtain ⟨q, hq, hn⟩ := P.exists_pivot (j := j) (hr.1 _)
    rw [hp, mem_singleton] at hq
    exact mem_support.mpr (hq ▸ hn)
  have hl := P.strict_lengths hr hc hp'
  rw [hall, card_univ, Fintype.card_fin] at hl
  rw [P.card_pivots] at h1
  refine ⟨by omega, ?_⟩
  have hw (j : Fin k) : ∃ b, coeff (P.form p) j = sign b :=
    ternary_sign (Chart.strict_ternary hc P p j) (mem_support.mp (hall ▸ mem_univ j))
  choose w hw using hw
  have hc' (i : Fin m) : ∃ b : Bool, (i = p → b = false) ∧ ∀ j, P.idx j = i → b = w j := by
    by_cases hi : i = p
    · exact ⟨false, fun _ => rfl, fun j hj => absurd (hj.trans hi) (P.mem_pivots.mp hp' j)⟩
    · by_cases hj : ∃ j, P.idx j = i
      · obtain ⟨j, hj⟩ := hj
        exact ⟨w j, fun h => absurd h hi, fun l hl => by rw [P.idx.injective (hl.trans hj.symm)]⟩
      · exact ⟨true, fun h => absurd h hi, fun j hj' => absurd ⟨j, hj'⟩ hj⟩
  choose c hc1 hc2 using hc'
  refine ⟨c, ?_⟩
  have hle : V ≤ circuitSpace c := by
    intro x hx
    rw [mem_circuitSpace]
    have h := form_value P p hx
    rw [hall] at h
    have hsplit : (univ : Finset (Fin m)) = insert p (univ.image P.idx) := by
      symm
      refine eq_univ_of_forall fun i => ?_
      by_cases hi : i ∈ P.pivots
      · rw [hp, mem_singleton] at hi
        rw [hi]
        exact mem_insert_self _ _
      · rw [P.mem_pivots] at hi
        push Not at hi
        obtain ⟨j, rfl⟩ := hi
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
    rw [hsplit, sum_insert (fun h => by
      obtain ⟨j, -, hj⟩ := mem_image.mp h
      exact P.mem_pivots.mp hp' j hj), sum_image (P.idx.injective.injOn), hc1 p rfl, h]
    simp only [hc2 _ _ rfl, hw]
    rw [show sign false = -1 from rfl, neg_one_mul, neg_add_eq_zero]
    exact sum_congr rfl fun j _ => mul_comm _ _
  apply Submodule.eq_of_le_of_finrank_le hle
  have := finrank_circuitSpace (b := c) (by omega : 0 < m)
  have := P.dim
  omega

end FiniteMath.Boundary.Expansion.Supp
end
