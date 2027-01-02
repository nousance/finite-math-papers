module

public import Review.LawEveryProof.Choice

@[expose] public section

/-!
# Small coranks: the bound without sparse kernel vectors

The proof of Proposition "no sparse kernel vectors" (the paragraphs "One layout", "The sum over subgroups" and
"Conclusion"). For one layout an eligible matrix either lies in the event `C` of the first crossing, or it annihilates
a light graph: a graph over a maximal subgroup `P` avoiding the forbidden parameters, with `b` witnesses and
`|P| ψ ≤ 1 + θ`. Light graphs over one subgroup cost `|P|^b q^(-10 n b) (1+θ)^n / |P|^k`, and the sum over the
subgroups with `b` short factors and over `b` gives `(k+1) (J+1)^k (1+θ)^n q^(-J k^2)`.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset JSS
open scoped Classical DyadicDual

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ} {c : ι → ℕ} {x₁ x₂ : ι} {p δ τ : ℝ}
  {n k : ℕ}

/-- The light event for one subgroup and `b` witnesses. -/
def LightAt (w : ι → ℝ) (c : ι → ℕ) (x₁ x₂ : ι) (S : Scale q p (gap w x₁ x₂) δ τ n k) (E : Layout S) (b : ℕ)
    (P : AddSubgroup (Host (q ^ S.J) k)) (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  ∃ v : Graph P (n - k - 2 * S.m) S.m,
    (∃ z : Fin b → P, Witness.Prescribes (ZMod (q ^ S.L)) z ∧
      Compatible (cap w c x₁ x₂ q) (1 / (q : ℝ) ^ (S.A * k)) z v.2.1) ∧
    Nat.card P * rowProb w c (output E P v) ≤ 1 + 2 * S.e ∧ Annihilates c (output E P v) X

/-- The light event: some number `b ≤ k` of witnesses and some subgroup with `b` short factors. -/
def Light (w : ι → ℝ) (c : ι → ℕ) (x₁ x₂ : ι) (S : Scale q p (gap w x₁ x₂) δ τ n k) (E : Layout S)
    (X : Matrix (Fin n) (Fin n) ι) : Prop :=
  ∃ b : Fin (k + 1), ∃ P : AddSubgroup (Host (q ^ S.J) k), HasDeficiency q b P ∧ LightAt w c x₁ x₂ S E b P X

/-- Numbers for one subgroup of order `g`: the witnesses, the change of the order and the count of subgroups each
cost at most `q^(n b)`, and the grid estimate pays `q^(-10 n b)`. -/
private lemma charge {J b : ℕ} {g B : ℝ} (hg : 0 < g) (hB : 0 ≤ B)
    (hl : (q : ℝ) ^ (J * k) ≤ (q : ℝ) ^ (b * J) * g) (hu : g ≤ (q : ℝ) ^ (J * k)) (hj : J * k ≤ n) :
    g ^ b / (q : ℝ) ^ (10 * n * b) * B ^ n / g ^ k ≤
      B ^ n / ((q : ℝ) ^ (k * b * J) * (q : ℝ) ^ (J * k * k + 7 * n * b)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  have hq0 : (0 : ℝ) < q := by linarith
  have hlow := pow_le_pow_left₀ (by positivity) hl k
  have hupp := pow_le_pow_left₀ hg.le hu b
  rw [mul_pow, ← pow_mul, ← pow_mul] at hlow
  rw [← pow_mul] at hupp
  rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (g ^ b), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB _)
  calc
    _ = g ^ b * (q : ℝ) ^ (k * b * J + 7 * n * b) * (q : ℝ) ^ (J * k * k) := by
      rw [pow_add, pow_add]
      ring
    _ ≤ (q : ℝ) ^ (J * k * b) * (q : ℝ) ^ (k * b * J + 7 * n * b) * ((q : ℝ) ^ (b * J * k) * g ^ k) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hupp (by positivity)) hlow (by positivity) (by positivity)
    _ = (q : ℝ) ^ (3 * (J * k * b) + 7 * (n * b)) * g ^ k := by
      rw [← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hg.le _)
      apply pow_le_pow_right₀ hq1
      have hb := Nat.mul_le_mul_right b hj
      rw [mul_assoc 10]
      omega

theorem lightAt_le (S : Scale q p (gap w x₁ x₂) δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) (E : Layout S) {b : ℕ} {P : AddSubgroup (Host (q ^ S.J) k)}
    (hb : HasDeficiency q b P) :
    JSS.Sparse.mass w (LightAt w c x₁ x₂ S E b P) ≤
      (1 + 2 * S.e) ^ n / ((q : ℝ) ^ (k * b * S.J) * (q : ℝ) ^ (S.J * k * k + 7 * n * b)) := by
  have he := S.he
  have hB : (0 : ℝ) ≤ 1 + 2 * S.e := by linarith
  refine (family_bound E P hw _ (few S hw hs hx P (n - k - 2 * S.m) b) hB).trans
    (charge (Nat.cast_pos.mpr Nat.card_pos) hB ?_ ?_ S.hJ)
  · exact_mod_cast hb.card_bound
  · exact_mod_cast card_subgroup_le P

/-- One number `b` of short factors. -/
theorem light_class_le (S : Scale q p (gap w x₁ x₂) δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) (E : Layout S) (b : ℕ) :
    JSS.Sparse.mass w (fun X => ∃ P : AddSubgroup (Host (q ^ S.J) k), HasDeficiency q b P ∧
      LightAt w c x₁ x₂ S E b P X) ≤ (S.J + 1 : ℝ) ^ k * (1 + 2 * S.e) ^ n / (q : ℝ) ^ (S.J * k * k) := by
  let : Finite (AddSubgroup (Host (q ^ S.J) k)) := finite_subgroups _ k
  let D := {P : AddSubgroup (Host (q ^ S.J) k) // HasDeficiency q b P}
  let : Fintype D := Fintype.ofFinite D
  have hcard : (Fintype.card D : ℝ) ≤ (S.J + 1 : ℝ) ^ k * (q : ℝ) ^ (k * b * S.J) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast count_deficient S.J k b
  have he := S.he
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  have hq0 : (0 : ℝ) < q := by linarith
  calc
    _ ≤ ∑ P : D, JSS.Sparse.mass w (LightAt w c x₁ x₂ S E b P.val) := by
      refine le_trans (JSS.Sparse.mass_mono hw ?_) (mass_exists_le hw (fun (P : D) X => LightAt w c x₁ x₂ S E b P.val X))
      rintro X ⟨P, hb, hX⟩
      exact ⟨⟨P, hb⟩, hX⟩
    _ ≤ ∑ _P : D, (1 + 2 * S.e) ^ n / ((q : ℝ) ^ (k * b * S.J) * (q : ℝ) ^ (S.J * k * k + 7 * n * b)) :=
      sum_le_sum fun P _ => lightAt_le S hw hs hx E P.property
    _ = Fintype.card D * ((1 + 2 * S.e) ^ n / ((q : ℝ) ^ (k * b * S.J) * (q : ℝ) ^ (S.J * k * k + 7 * n * b))) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (S.J + 1 : ℝ) ^ k * (q : ℝ) ^ (k * b * S.J) *
        ((1 + 2 * S.e) ^ n / ((q : ℝ) ^ (k * b * S.J) * (q : ℝ) ^ (S.J * k * k + 7 * n * b))) := by
      gcongr
    _ = (S.J + 1 : ℝ) ^ k * (1 + 2 * S.e) ^ n / (q : ℝ) ^ (S.J * k * k + 7 * n * b) := by
      have : (q : ℝ) ^ (k * b * S.J) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hq1 (Nat.le_add_right _ _))

/-- All numbers `b ≤ k` together. -/
theorem light_le (S : Scale q p (gap w x₁ x₂) δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hx : (c x₁ : ZMod q) ≠ (c x₂ : ZMod q)) (E : Layout S) :
    JSS.Sparse.mass w (Light w c x₁ x₂ S E) ≤
      (k + 1 : ℝ) * (S.J + 1 : ℝ) ^ k * (1 + 2 * S.e) ^ n / (q : ℝ) ^ (S.J * k * k) := by
  refine (mass_exists_le hw (fun (b : Fin (k + 1)) X => ∃ P : AddSubgroup (Host (q ^ S.J) k),
    HasDeficiency q b P ∧ LightAt w c x₁ x₂ S E b P X)).trans ?_
  calc
    _ ≤ ∑ _b : Fin (k + 1), (S.J + 1 : ℝ) ^ k * (1 + 2 * S.e) ^ n / (q : ℝ) ^ (S.J * k * k) :=
      sum_le_sum fun b _ => light_class_le S hw hs hx E b
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- The paragraph "One layout": an eligible matrix lies in `C` or in the light event. -/
theorem dichotomy (S : Scale q p (gap w x₁ x₂) δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (x : ι → ℤ_[q]) (h12 : x₁ ≠ x₂) (E : Layout S) (X : Matrix (Fin n) (Fin n) ι) (h : Eligible w x S E X) :
    Crossed w (coeff S.J x) S E X ∨ Light w (coeff S.J x) x₁ x₂ S E X := by
  obtain ⟨V, hV, hK, hsmall⟩ := h
  let F : Set (Host (q ^ S.J) k) := {z | z ≠ 0 ∧
    1 / (q : ℝ) ^ (S.A * k) < ∏ i, phase w (coeff S.J x) (V z (E.symm (.inr (.inr (.inl i)))))}
  have safe : ∀ z ∈ low q (Host (q ^ S.J) k) S.L, z ∉ F :=
    fun z hz hF => not_lt.mpr (hsmall z hF.1 (mem_low.mp hz)) hF.2
  obtain ⟨P, b, hav, hdef, hb, y, z, hyF, hyz, hpres⟩ := witnesses S.hL S.hLJ safe
  have hq : Quiet w (coeff S.J x) (1 / (q : ℝ) ^ (S.A * k)) (restricted E P V) := by
    intro u hu
    refine le_of_not_gt fun hgt => hav u.val u.property ⟨fun h0 => hu (Subtype.ext h0), ?_⟩
    exact hgt
  by_cases hC : Crossed w (coeff S.J x) S E X
  · exact Or.inl hC
  · right
    refine ⟨⟨b, Nat.lt_succ_of_le hb⟩, P, hdef, restricted E P V, ⟨z, hpres, ?_⟩,
      no_crossing S hw hs E hC hV hK hq, annihilates_restricted E P hV hK⟩
    exact compatible_of_root hw hs h12 (restricted E P V).2.1
      (fun j => (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod (q ^ S.J)) (E.symm (.inr (.inr (.inl j))))).comp V)
      (fun j u => rfl) y z hyz (fun i => (hyF i).2)

/-- The bound for one layout. -/
theorem eligible_le (S : Scale q p (gap w x₁ x₂) δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hp0 : 0 < p) (hp : ∀ s, w s ≤ p) (x : ι → ℤ_[q]) (hx : Function.Injective fun s => PadicInt.toZMod (x s))
    (h12 : x₁ ≠ x₂) (E : Layout S) :
    JSS.Sparse.mass w (Eligible w x S E) ≤ 1 / (q : ℝ) ^ (17 * (n * k)) +
      (k + 1 : ℝ) * (S.J + 1 : ℝ) ^ k * (1 + 2 * S.e) ^ n / (q : ℝ) ^ (S.J * k * k) := by
  have hJ : 0 < S.J := S.hL.trans S.hLJ
  have hinj := coeff_injective hJ hx
  refine (JSS.Sparse.mass_mono hw (dichotomy S hw hs x h12 E)).trans ((JSS.Sparse.mass_or_le hw _ _).trans ?_)
  exact add_le_add (crossed_mass S hw hs hp0 hp hinj E) (light_le S hw hs (hinj.ne h12) E)

/-- The proposition for one size and one corank, given the numbers of "Choice of the constants". -/
theorem dense_scale (S : Scale q p (gap w x₁ x₂) δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1)
    (hp0 : 0 < p) (hp : ∀ s, w s ≤ p) (x : ι → ℤ_[q]) (hx : Function.Injective fun s => PadicInt.toZMod (x s))
    (h12 : x₁ ≠ x₂) (hτ : 0 < τ) (hτ2 : τ ≤ 2) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => LowRank x k X ∧ NoSparse x τ X) ≤
      p ^ ((1 - 4 * δ) * n * k) := by
  have he := S.he
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  refine (choice hw hs x hx h12 hτ hτ2 S (by positivity) (eligible_le S hw hs hp0 hp x hx h12)).trans ?_
  have h := S.total
  convert h using 2

/-- Proposition "no sparse kernel vectors": for all `0 < δ ≤ 1/8` and `0 < τ ≤ 1/2` there are `ρ > 0` and `n₀`
such that for `n ≥ n₀` and `1 ≤ k ≤ ρ n` the two conditions hold together with probability at most
`p^((1 - 4 δ) n k)`. Here `p` is any number with `w s ≤ p < 1` and `1/q ≤ p`. -/
theorem no_sparse (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (x : ι → ℤ_[q])
    (hx : Function.Injective fun s => PadicInt.toZMod (x s)) (h12 : x₁ ≠ x₂) (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : 1 / (q : ℝ) ≤ p) (hp : ∀ s, w s ≤ p) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ρ * n →
      JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => LowRank x k X ∧ NoSparse x τ X) ≤
        p ^ ((1 - 4 * δ) * n * k) := by
  obtain ⟨ρ, hρ, n₀, h⟩ := exists_scale (Fact.out : q.Prime).two_le hp0 hp1 hpq (gap_pos (x₁ := x₁) (x₂ := x₂) hw)
    ((gap_le hw hs).trans (by norm_num)) hδ hδ' hτ hτ'
  refine ⟨ρ, hρ, n₀, fun n hn k hk hkn => ?_⟩
  obtain ⟨S⟩ := h n hn k hk hkn
  exact dense_scale S hw hs hp0 hp x hx h12 hτ (by linarith)

end FiniteMath.LawEvery.Small
