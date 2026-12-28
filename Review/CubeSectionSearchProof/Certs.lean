module

public import Review.CubeSectionSearchProof.Bits

@[expose] public section
/-! # Certificates that a set is, or is not, a set of solutions -/

namespace CubeSearch
open Finset

/-- A test: constants on both sides, the second value, coefficients on both sides. -/
abbrev Tc := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
/-- A relation: the multiple of the point, coefficients on both sides. -/
abbrev Dc := ℕ × (List ℕ × List ℕ)

/-- The point `x` passes the test `t`. -/
def TPass (t : Tc) (n x : ℕ) : Prop :=
  t.1.1 + ∑ i ∈ range n, t.2.1.getD i 0 * bit x i = t.1.2.1 + ∑ i ∈ range n, t.2.2.getD i 0 * bit x i ∨
  t.1.1 + ∑ i ∈ range n, t.2.1.getD i 0 * bit x i = t.1.2.1 + ∑ i ∈ range n, t.2.2.getD i 0 * bit x i + t.1.2.2

/-- The test holds on the set `c` and fails at `x`. -/
def TCert (t : Tc) (n c x : ℕ) : Prop :=
  1 ≤ t.1.2.2 ∧ (∀ y < 2^n, bit c y = 1 → TPass t n y) ∧ ¬ TPass t n x

/-- The relation shows that no test with the values `χ` on `c` fails at `x`. -/
def DCert (t : Dc) (n c x χ : ℕ) : Prop :=
  (∀ i < n, ∑ y ∈ range (2^n), bit c y * t.2.1.getD y 0 * bit y i =
    t.1 * bit x i + ∑ y ∈ range (2^n), bit c y * t.2.2.getD y 0 * bit y i) ∧
  ∑ y ∈ range (2^n), bit c y * t.2.1.getD y 0 = t.1 + ∑ y ∈ range (2^n), bit c y * t.2.2.getD y 0 ∧
  ((t.1 = 0 ∧ ¬ ∑ y ∈ range (2^n), bit c y * t.2.1.getD y 0 * bit χ y =
      ∑ y ∈ range (2^n), bit c y * t.2.2.getD y 0 * bit χ y) ∨
    (∑ y ∈ range (2^n), bit c y * t.2.1.getD y 0 * bit χ y =
      ∑ y ∈ range (2^n), bit c y * t.2.2.getD y 0 * bit χ y ∨
     ∑ y ∈ range (2^n), bit c y * t.2.1.getD y 0 * bit χ y =
      t.1 + ∑ y ∈ range (2^n), bit c y * t.2.2.getD y 0 * bit χ y) ∧ ¬ t.1 = 0)

section prim
variable {α : Type} [Primcodable α]

lemma prim_tcert : PrimrecPred fun a : Tc × ℕ × ℕ × ℕ => TCert a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  unfold TCert TPass; prim

lemma prim_dcert : PrimrecPred fun a : Dc × ℕ × ℕ × ℕ × ℕ => DCert a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  unfold DCert; prim

lemma prim_cnt : Primrec fun a : ℕ × ℕ => cnt a.1 a.2 := by unfold cnt; prim

lemma ptcert {t : α → Tc} {n c x : α → ℕ} (ht : Primrec t) (hn : Primrec n) (hc : Primrec c) (hx : Primrec x) :
    PrimrecPred fun a => TCert (t a) (n a) (c a) (x a) :=
  have h2 := prim_tcert.comp (ht.pair (hn.pair (hc.pair hx)))
  h2

lemma pdcert {t : α → Dc} {n c x χ : α → ℕ} (ht : Primrec t) (hn : Primrec n) (hc : Primrec c) (hx : Primrec x)
    (hχ : Primrec χ) : PrimrecPred fun a => DCert (t a) (n a) (c a) (x a) (χ a) :=
  have h2 := prim_dcert.comp (ht.pair (hn.pair (hc.pair (hx.pair hχ))))
  h2

lemma pcnt {n c : α → ℕ} (hn : Primrec n) (hc : Primrec c) : Primrec fun a => cnt (n a) (c a) :=
  prim_cnt.comp (hn.pair hc)

end prim

macro_rules | `(tactic| prim_step) => `(tactic| with_reducible first
  | refine ptcert ?_ ?_ ?_ ?_ | refine pdcert ?_ ?_ ?_ ?_ ?_ | refine pcnt ?_ ?_)

/-- The two sides in `ℤ`. -/
lemma bit_ite (x i : ℕ) : bit x i = if bit x i = 1 then 1 else 0 := by
  rcases bit_le x i with h | h <;> simp [h]

lemma getD_map (g : ℕ → ℕ) {n i : ℕ} (h : i < n) : ((List.range n).map g).getD i 0 = g i := by
  simp [List.getD, h]

/-- A test with values on `c` and a relation cannot both exist. -/
lemma not_both {n c x : ℕ} {t : Tc} (ht : TCert t n c x) :
    ∃ χ < 2^(2^n), ∀ d : Dc, ¬ DCert d n c x χ := by
  obtain ⟨he, hc, hx⟩ := ht
  -- the value of the form
  let v : ℕ → ℤ := fun y => (t.1.1 : ℤ) - t.1.2.1 + ∑ i ∈ range n, ((t.2.1.getD i 0 : ℤ) - t.2.2.getD i 0) * bit y i
  set e : ℤ := (t.1.2.2 : ℤ) with hedef
  have hv : ∀ y, TPass t n y ↔ v y = 0 ∨ v y = e := by
    intro y
    unfold TPass
    simp only [v, sub_mul, sum_sub_distrib]
    constructor
    · rintro (h | h)
      · left; have : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h; push_cast at this; linarith
      · right; have : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h; push_cast at this; linarith
    · rintro (h | h)
      · left; zify; linarith
      · right; zify; linarith
  obtain ⟨χ, hχ, hχ'⟩ := exists_bits (2^n) fun y => v y = e
  refine ⟨χ, hχ, fun d hd => hx ?_⟩
  obtain ⟨h1, h2, h3⟩ := hd
  -- the relation applied to the form
  have key : ∑ y ∈ range (2^n), (bit c y : ℤ) * ((d.2.1.getD y 0 : ℤ) - d.2.2.getD y 0) * v y = d.1 * v x := by
    have e1 : ∀ i < n, ∑ y ∈ range (2^n), (bit c y : ℤ) * ((d.2.1.getD y 0 : ℤ) - d.2.2.getD y 0) * bit y i =
        d.1 * bit x i := by
      intro i hi
      have : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast (h1 i hi)
      push_cast at this
      simp only [mul_sub, sub_mul, sum_sub_distrib]; linarith
    have e2 : ∑ y ∈ range (2^n), (bit c y : ℤ) * ((d.2.1.getD y 0 : ℤ) - d.2.2.getD y 0) = d.1 := by
      have : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h2
      push_cast at this
      simp only [mul_sub, sum_sub_distrib]; linarith
    simp only [v, mul_add, sum_add_distrib, mul_sum]
    rw [← sum_mul, e2, sum_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := e1 i (mem_range.mp hi)
    calc _ = (∑ y ∈ range (2^n), (bit c y : ℤ) * ((d.2.1.getD y 0 : ℤ) - d.2.2.getD y 0) * bit y i) *
          ((t.2.1.getD i 0 : ℤ) - t.2.2.getD i 0) := by
          rw [sum_mul]; exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [this]; ring
  have key2 : ∑ y ∈ range (2^n), (bit c y : ℤ) * ((d.2.1.getD y 0 : ℤ) - d.2.2.getD y 0) * v y =
      e * ∑ y ∈ range (2^n), (bit c y : ℤ) * ((d.2.1.getD y 0 : ℤ) - d.2.2.getD y 0) * bit χ y := by
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have hy := mem_range.mp hy
    rcases bit_le c y with h | h
    · simp [h]
    · rcases (hv y).mp (hc y hy h) with h4 | h4
      · have h5 : bit χ y = 0 := by
          rcases bit_le χ y with h5 | h5
          · exact h5
          · have := (hχ' y hy).mp h5
            omega
        rw [h4, h5]; simp
      · rw [(hχ' y hy).mpr h4, h4]; push_cast; ring
  rw [key] at key2
  simp only [mul_sub, sub_mul, sum_sub_distrib] at key2
  have he0 : e ≠ 0 := by omega
  rw [hv]
  rcases h3 with ⟨h0, h3⟩ | ⟨h3 | h3, h0⟩
  · exfalso
    rw [h0] at key2
    push_cast at key2
    rw [zero_mul, ← mul_sub, eq_comm, mul_eq_zero] at key2
    refine h3 ?_
    zify
    have := key2.resolve_left he0
    linarith
  · left
    have h4 : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h3
    push_cast at h4
    rw [h4, sub_self] at key2
    have h5 : (d.1 : ℤ) ≠ 0 := by exact_mod_cast h0
    exact (mul_eq_zero.mp key2).resolve_left h5
  · right
    have h4 : ((_ : ℕ) : ℤ) = _ := congrArg Nat.cast h3
    push_cast at h4
    rw [h4, ← mul_sub, add_sub_cancel_right, mul_comm e] at key2
    have h5 : (d.1 : ℤ) ≠ 0 := by exact_mod_cast h0
    exact mul_left_cancel₀ h5 key2

/-- The vector of the point `y` with a last entry one. -/
def vec (n y : ℕ) : Option (Fin n) → ℚ := fun o => o.elim 1 fun i => (bit y i : ℚ)

lemma vec_dot (n y : ℕ) (f : Option (Fin n) → ℚ) :
    ∑ o, f o * vec n y o = f none + ∑ i : Fin n, f (some i) * bit y i := by
  rw [Fintype.sum_option]; simp [vec]

/-- A form with values in `{0,1}` on `c` but not at `x` gives a test. -/
lemma tcert_of_form {n c x : ℕ} (f : Option (Fin n) → ℚ)
    (hf : ∀ y < 2^n, bit c y = 1 → ∑ i, f i * vec n y i = 0 ∨ ∑ i, f i * vec n y i = 1)
    (hcon : ¬ (∑ i, f i * vec n x i = 0 ∨ ∑ i, f i * vec n x i = 1)) : ∃ t : Tc, TCert t n c x := by
  obtain ⟨M, hM, p, m, hpm⟩ := clear f
  let l : (Option (Fin n) → ℕ) → List ℕ := fun q => (List.range n).map fun i => if h : i < n then q (some ⟨i, h⟩) else 0
  let t : Tc := ((p none, m none, M), (l p, l m))
  have hl : ∀ q y, ∑ i ∈ range n, (l q).getD i 0 * bit y i = ∑ i : Fin n, q (some i) * bit y i := by
    intro q y
    rw [← Fin.sum_univ_eq_sum_range (fun i => (l q).getD i 0 * bit y i)]
    exact sum_congr rfl fun i _ => by
      rw [getD_map _ i.2]; simp
  have hM0 : (M:ℚ) ≠ 0 := by have : 0 < M := hM; positivity
  have hpass : ∀ y, TPass t n y ↔ ∑ i, f i * vec n y i = 0 ∨ ∑ i, f i * vec n y i = 1 := by
    intro y
    have e1 : (M:ℚ) * ∑ i, f i * vec n y i = ((p none + ∑ i : Fin n, p (some i) * bit y i : ℕ) : ℚ) -
        ((m none + ∑ i : Fin n, m (some i) * bit y i : ℕ) : ℚ) := by
      rw [vec_dot, mul_add, hpm, mul_sum]
      have : ∀ i : Fin n, (M:ℚ) * (f (some i) * bit y i) = p (some i) * bit y i - m (some i) * bit y i := by
        intro i; rw [← mul_assoc, hpm]; ring
      simp only [this, sum_sub_distrib]
      push_cast; ring
    unfold TPass
    simp only [t, hl]
    set P := p none + ∑ i : Fin n, p (some i) * bit y i
    set Q := m none + ∑ i : Fin n, m (some i) * bit y i
    set s := ∑ i, f i * vec n y i
    constructor
    · rintro (h | h)
      · left; rw [h, sub_self] at e1; exact (mul_eq_zero.mp e1).resolve_left hM0
      · right; rw [h] at e1; push_cast at e1
        refine mul_left_cancel₀ hM0 ?_; linarith
    · rintro (h | h)
      · left; rw [h] at e1; have : (P:ℚ) = Q := by linarith
        exact_mod_cast this
      · right; rw [h] at e1; have : (P:ℚ) = Q + M := by linarith
        exact_mod_cast this
  exact ⟨t, hM, fun y hy hcy => (hpass y).mpr (hf y hy hcy), fun hx => hcon ((hpass x).mp hx)⟩

/-- One of the two kinds of certificate exists. -/
lemma one_of {n c x : ℕ} (h : ∀ t : Tc, ¬ TCert t n c x) : ∀ χ < 2^(2^n), ∃ d : Dc, DCert d n c x χ := by
  intro χ _
  let κ := {y : Fin (2^n) // bit c y = 1}
  have hdual : ∀ f : Option (Fin n) → ℚ, (∀ k : κ, ∑ i, f i * vec n k.1 i = 0 ∨ ∑ i, f i * vec n k.1 i = 1) →
      ∑ i, f i * vec n x i = 0 ∨ ∑ i, f i * vec n x i = 1 := by
    intro f hf
    by_contra hcon
    obtain ⟨t, ht⟩ := tcert_of_form f (fun y hy hcy => hf ⟨⟨y, hy⟩, hcy⟩) hcon
    exact h t ht
  obtain ⟨ν, hν⟩ := duality (fun k : κ => vec n k.1) (vec n x) hdual (fun k => (bit χ k.1 : ℚ))
    (fun k => by rcases bit_le χ k.1 with h | h <;> simp [h])
  obtain ⟨M, hM, p, m, hpm⟩ := clear ν
  have hM0 : (M:ℚ) ≠ 0 := by have : 0 < M := hM; positivity
  let l : (κ → ℕ) → List ℕ := fun q => (List.range (2^n)).map fun y =>
    if h : ∃ h : y < 2^n, bit c y = 1 then q ⟨⟨y, h.1⟩, h.2⟩ else 0
  have hl : ∀ (q : κ → ℕ) (g : ℕ → ℕ), ∑ y ∈ range (2^n), bit c y * (l q).getD y 0 * g y = ∑ k : κ, q k * g k.1 := by
    intro q g
    rw [← Fin.sum_univ_eq_sum_range (fun y => bit c y * (l q).getD y 0 * g y)]
    have h1 : ∑ y : Fin (2^n), bit c y * (l q).getD y 0 * g y =
        ∑ y ∈ univ.filter (fun y : Fin (2^n) => bit c y = 1), bit c y * (l q).getD y 0 * g y := by
      symm
      refine sum_subset (subset_univ _) fun y _ hy => ?_
      have : bit c y = 0 := by
        rcases bit_le c y with h | h
        · exact h
        · exact (hy (by simpa using h)).elim
      rw [this]; simp
    rw [h1, sum_subtype (p := fun y : Fin (2^n) => bit c y = 1) _ (by simp)]
    refine sum_congr rfl fun k _ => ?_
    have hk : ∃ h : (k.1 : ℕ) < 2^n, bit c k.1 = 1 := ⟨k.1.2, k.2⟩
    rw [getD_map _ k.1.2, dite_eq_left hk, k.2, one_mul]
  have hl' : ∀ q : κ → ℕ, ∑ y ∈ range (2^n), bit c y * (l q).getD y 0 = ∑ k : κ, q k := by
    intro q
    have := hl q fun _ => 1
    simpa using this
  have hsum : ∀ g : κ → ℚ, (M:ℚ) * ∑ k, ν k * g k = ∑ k, (p k : ℚ) * g k - ∑ k, (m k : ℚ) * g k := by
    intro g
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [← mul_assoc, hpm]; ring
  have hn : ∀ g : ℕ → ℕ, (M:ℚ) * ∑ k : κ, ν k * (g k.1 : ℚ) =
      ((∑ k : κ, p k * g k.1 : ℕ) : ℚ) - ((∑ k : κ, m k * g k.1 : ℕ) : ℚ) := by
    intro g; rw [hsum]; push_cast; rfl
  have h1 : (M:ℚ) * ∑ k : κ, ν k * vec n k.1 none = ((∑ k : κ, p k : ℕ) : ℚ) - ((∑ k : κ, m k : ℕ) : ℚ) := by
    rw [hsum]; simp [vec]
  rcases hν with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · refine ⟨(0, (l p, l m)), fun i hi => ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · have h4 := hn fun y => bit y i
      have h5 := h2 (some ⟨i, hi⟩)
      simp only [vec, Option.elim] at h5
      rw [h5, mul_zero] at h4
      dsimp only
      rw [hl p fun y => bit y i, hl m fun y => bit y i, zero_mul, zero_add]
      have : ((_ : ℕ) : ℚ) = _ := (sub_eq_zero.mp h4.symm)
      exact_mod_cast this
    · rw [h2, mul_zero] at h1
      dsimp only
      rw [hl', hl', zero_add]
      exact_mod_cast sub_eq_zero.mp h1.symm
    · dsimp only
      rw [hl p fun y => bit χ y, hl m fun y => bit χ y]
      intro h4
      have h5 := hn fun y => bit χ y
      rw [h4, sub_self] at h5
      exact h3 ((mul_eq_zero.mp h5).resolve_left hM0)
  · refine ⟨(M, (l p, l m)), fun i hi => ?_, ?_, Or.inr ⟨?_, by dsimp only; omega⟩⟩
    · have h4 := hn fun y => bit y i
      have h5 := h2 (some ⟨i, hi⟩)
      simp only [vec, Option.elim] at h5
      rw [h5] at h4
      dsimp only
      rw [hl p fun y => bit y i, hl m fun y => bit y i]
      rw [eq_sub_iff_add_eq] at h4
      exact_mod_cast h4.symm
    · rw [h2] at h1
      simp only [vec, Option.elim, mul_one] at h1
      dsimp only
      rw [hl', hl']
      rw [eq_sub_iff_add_eq] at h1
      exact_mod_cast h1.symm
    · dsimp only
      rw [hl p fun y => bit χ y, hl m fun y => bit χ y]
      have h5 := hn fun y => bit χ y
      rcases h3 with h3 | h3
      · left
        rw [h3, mul_zero] at h5
        exact_mod_cast sub_eq_zero.mp h5.symm
      · right
        rw [h3, mul_one, eq_sub_iff_add_eq] at h5
        exact_mod_cast h5.symm

end CubeSearch
