module

public import Review.LawEveryProof.Three
public import Review.LawEveryProof.Subgroups

@[expose] public section

/-!
# Small coranks: the first crossing

The opening of "The first crossing" and its lemma, for one layout. The event `Crossed` is the paper's `C`: the
matrix annihilates a quiet graph over some subgroup `P` with `1 + θ < |P| ψ ≤ q (1 + θ)`. By smoothing in three
blocks it has probability at most `q^(-17 n k)`, the display (45). If `C` does not hold, then for a parameterization
`V` killed by the matrix every quiet graph of `V` has `|P| ψ ≤ 1 + θ`: going up from the trivial group by steps of
index at most `q`, the first value above `1 + θ` would lie in `C`.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Finset JSS
open scoped BigOperators Classical DyadicDual

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] {w : ι → ℝ} {c : ι → ℕ}

/-- A shortcut for the instance search: without it, uniform averages over graphs over a subgroup of
`(ZMod (q^J))^k` are not found. -/
instance finite_host_subgroup {N k : ℕ} [NeZero N] (P : AddSubgroup (Host N k)) : Finite P := inferInstance

/-- The finite union bound for the mass of matrices. -/
lemma mass_exists_le {m n : ℕ} (hw : ∀ s, 0 < w s) {Y : Type*} [Fintype Y]
    (E : Y → Matrix (Fin m) (Fin n) ι → Prop) :
    JSS.Sparse.mass w (fun X => ∃ y, E y X) ≤ ∑ y, JSS.Sparse.mass w (E y) := by
  simp only [mass_eq_hitMass]
  exact hitMass_union_le (rowProduct_nonneg (rowProduct_pos hw)) E

section Steps

variable {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {y : G}

/-- Adjoining an element `y` with `q y ∈ H` multiplies the order by at most `q`. -/
lemma card_adjoin_le [Finite G] (hy : q • y ∈ H) :
    Nat.card (H ⊔ AddSubgroup.zmultiples y : AddSubgroup G) ≤ q * Nat.card H := by
  have hq := (Fact.out : q.Prime).pos
  let f : Fin q × H → (H ⊔ AddSubgroup.zmultiples y : AddSubgroup G) := fun p =>
    ⟨(p.1 : ℕ) • y + p.2.val, AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_right (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples y) _))
      (AddSubgroup.mem_sup_left p.2.property)⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    have h0 : 0 ≤ t % q := Int.emod_nonneg t hq'.ne'
    have h1 : t % q < q := Int.emod_lt_of_pos t hq'
    have hj : (t % q).toNat < q := by omega
    have hrest : (t / q) • (q • y) ∈ H := AddSubgroup.zsmul_mem _ hy _
    refine ⟨(⟨(t % q).toNat, hj⟩, ⟨a + (t / q) • (q • y), H.add_mem ha hrest⟩), ?_⟩
    apply Subtype.ext
    change ((t % q).toNat : ℕ) • y + (a + (t / q) • (q • y)) = a + t • y
    have ht : t = (t % q).toNat + q * (t / q) := by
      rw [Int.toNat_of_nonneg h0]
      exact (Int.emod_add_mul_ediv t q).symm
    conv_rhs => rw [ht]
    rw [add_zsmul, mul_zsmul', natCast_zsmul, natCast_zsmul]
    abel
  calc
    _ ≤ Nat.card (Fin q × H) := Nat.card_le_card_of_surjective f hf
    _ = _ := by rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

omit [Fact q.Prime] in
/-- A proper subgroup of a subgroup `P` killed by `q^J` has an element `y` of `P` outside with `q y` inside. -/
lemma exists_root {P : AddSubgroup G} (hHP : H ≤ P) (hne : H ≠ P) (J : ℕ) (hJ : ∀ x : G, (q ^ J : ℕ) • x = 0) :
    ∃ y ∈ P, y ∉ H ∧ q • y ∈ H := by
  obtain ⟨x, hxP, hxH⟩ : ∃ x ∈ P, x ∉ H := by
    by_contra! h
    exact hne (le_antisymm hHP h)
  have hx := hJ x
  clear hJ
  induction J generalizing x with
  | zero =>
    have he : x = 0 := by simpa using hx
    exact (hxH (he ▸ H.zero_mem)).elim
  | succ J ih =>
    by_cases h : q • x ∈ H
    · exact ⟨x, hxP, hxH, h⟩
    · rw [pow_succ, mul_comm, mul_nsmul] at hx
      exact ih (q • x) (P.nsmul_mem hxP q) h hx

end Steps

section Crossing

variable {p η δ τ : ℝ} {n k : ℕ}

/-- The layouts: `k` pivots and three blocks of sizes `n - k - 2 m`, `m`, `m`. -/
abbrev Layout (S : Scale q p η δ τ n k) := GraphLaw.Order n k (n - k - 2 * S.m) S.m

/-- The event `C` for one layout. -/
def Crossed (w : ι → ℝ) (c : ι → ℕ) (S : Scale q p η δ τ n k) (E : Layout S) (X : Matrix (Fin n) (Fin n) ι) :
    Prop :=
  ∃ (P : AddSubgroup (Host (q ^ S.J) k)) (v : Graph P (n - k - 2 * S.m) S.m),
    (Quiet w c (1 / (q : ℝ) ^ (S.A * k)) v ∧ 1 + 2 * S.e < Nat.card P * rowProb w c (output E P v)) ∧
    Nat.card P * rowProb w c (output E P v) ≤ q * (1 + 2 * S.e) ∧ Annihilates c (output E P v) X

lemma card_subgroup_le {J : ℕ} (P : AddSubgroup (Host (q ^ J) k)) : Nat.card P ≤ q ^ (J * k) := by
  rw [← card_ambient (q := q) J k]
  exact Nat.card_le_card_of_injective P.subtype P.subtype_injective

/-- The event `C` for one subgroup. -/
theorem crossed_one (S : Scale q p η δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (hp0 : 0 < p)
    (hp : ∀ s, w s ≤ p) (hc : Function.Injective fun s => ((c s : ℕ) : ZMod q)) (E : Layout S)
    (P : AddSubgroup (Host (q ^ S.J) k)) :
    JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι => ∃ v : Graph P (n - k - 2 * S.m) S.m,
      (Quiet w c (1 / (q : ℝ) ^ (S.A * k)) v ∧ 1 + 2 * S.e < Nat.card P * rowProb w c (output E P v)) ∧
      Nat.card P * rowProb w c (output E P v) ≤ q * (1 + 2 * S.e) ∧ Annihilates c (output E P v) X) ≤
      1 / (q : ℝ) ^ (20 * (n * k)) * (q * (1 + 2 * S.e)) ^ n / (Nat.card P : ℝ) ^ k := by
  have he := S.he
  refine family_bound E P hw _ ?_ (by positivity)
  refine le_trans (Smooth.pr_mono ?_)
    (smoothing S hw hs hp0 hp hc (G := DyadicDual.Dual P (q ^ S.J)) (fun y => DyadicDual.killed y) ?_)
  · rintro v ⟨hq, hgt⟩
    refine ⟨fun χ hχ => hq.spectrum χ hχ, ?_⟩
    by_contra! h
    have h' := rowProb_blocks_le hw hs E (pivot P) v h
    rw [dual_card] at h'
    exact absurd hgt (not_lt.mpr h')
  · rw [dual_card]
    exact card_subgroup_le P

/-- The display (45). -/
theorem crossed_mass (S : Scale q p η δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (hp0 : 0 < p)
    (hp : ∀ s, w s ≤ p) (hc : Function.Injective fun s => ((c s : ℕ) : ZMod q)) (E : Layout S) :
    JSS.Sparse.mass w (Crossed w c S E) ≤ 1 / (q : ℝ) ^ (17 * (n * k)) := by
  let : Finite (AddSubgroup (Host (q ^ S.J) k)) := finite_subgroups _ k
  let : Fintype (AddSubgroup (Host (q ^ S.J) k)) := Fintype.ofFinite _
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have he := S.he
  have he' := S.he'
  have hk := S.hk
  have hJ := S.hJ
  have hone (P : AddSubgroup (Host (q ^ S.J) k)) :
      1 / (q : ℝ) ^ (20 * (n * k)) * (q * (1 + 2 * S.e)) ^ n / (Nat.card P : ℝ) ^ k ≤
        1 / (q : ℝ) ^ (20 * (n * k)) * (q * (1 + 2 * S.e)) ^ n := by
    apply div_le_self (by positivity)
    exact one_le_pow₀ (by exact_mod_cast Nat.card_pos)
  have hcount : (Fintype.card (AddSubgroup (Host (q ^ S.J) k)) : ℝ) ≤ (q : ℝ) ^ (S.J * k * k) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast count_all (q := q) S.J k
  calc
    _ ≤ ∑ P : AddSubgroup (Host (q ^ S.J) k), JSS.Sparse.mass w (fun X : Matrix (Fin n) (Fin n) ι =>
          ∃ v : Graph P (n - k - 2 * S.m) S.m,
          (Quiet w c (1 / (q : ℝ) ^ (S.A * k)) v ∧ 1 + 2 * S.e < Nat.card P * rowProb w c (output E P v)) ∧
          Nat.card P * rowProb w c (output E P v) ≤ q * (1 + 2 * S.e) ∧ Annihilates c (output E P v) X) := by
      refine (le_of_eq ?_).trans (mass_exists_le hw _)
      rfl
    _ ≤ ∑ _P : AddSubgroup (Host (q ^ S.J) k), 1 / (q : ℝ) ^ (20 * (n * k)) * (q * (1 + 2 * S.e)) ^ n :=
      sum_le_sum fun P _ => (crossed_one S hw hs hp0 hp hc E P).trans (hone P)
    _ = Fintype.card (AddSubgroup (Host (q ^ S.J) k)) * (1 / (q : ℝ) ^ (20 * (n * k)) * (q * (1 + 2 * S.e)) ^ n) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ (S.J * k * k) * (1 / (q : ℝ) ^ (20 * (n * k)) * ((q : ℝ) ^ 2) ^ n) := by
      gcongr
      rw [sq]
      gcongr
      linarith
    _ ≤ _ := by
      rw [← pow_mul, one_div_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, ← pow_add, ← pow_add]
      apply pow_le_pow_right₀ hq1
      have h1 := Nat.mul_le_mul_right k hJ
      have h2 := Nat.le_mul_of_pos_right n hk
      nlinarith

/-- Lemma "first crossing": without the event `C`, a quiet graph of `V` has `|P| ψ ≤ 1 + θ`. -/
theorem no_crossing (S : Scale q p η δ τ n k) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (E : Layout S)
    {X : Matrix (Fin n) (Fin n) ι} (hX : ¬ Crossed w c S E X)
    {V : Host (q ^ S.J) k →+ (Fin n → ZMod (q ^ S.J))} (hV : ∀ z i, V z (E.symm (.inl i)) = z i)
    (hK : ∀ z i, ∑ j, (c (X i j) : ZMod (q ^ S.J)) * V z j = 0)
    {P : AddSubgroup (Host (q ^ S.J) k)} (hq : Quiet w c (1 / (q : ℝ) ^ (S.A * k)) (restricted E P V)) :
    Nat.card P * rowProb w c (output E P (restricted E P V)) ≤ 1 + 2 * S.e := by
  have he := S.he
  let π (H : AddSubgroup (Host (q ^ S.J) k)) := rowProb w c (output E H (restricted E H V))
  have anti {H H' : AddSubgroup (Host (q ^ S.J) k)} (h : H ≤ H') : π H' ≤ π H := by
    change rowProb w c (output E H' (restricted E H' V)) ≤ rowProb w c (output E H (restricted E H V))
    rw [output_restricted E H hV, output_restricted E H' hV]
    exact rowProb_map hw (DyadicDual.restrict h) _
  have quiet {H : AddSubgroup (Host (q ^ S.J) k)} (h : H ≤ P) :
      Quiet w c (1 / (q : ℝ) ^ (S.A * k)) (restricted E H V) :=
    fun z hz => hq (AddSubgroup.inclusion h z) (DyadicDual.inclusion_ne_zero h hz)
  by_contra! hgt
  let good (H : AddSubgroup (Host (q ^ S.J) k)) : Prop := H ≤ P ∧ (Nat.card H : ℝ) * π H ≤ 1 + 2 * S.e
  have hbot : good ⊥ := by
    refine ⟨bot_le, ?_⟩
    rw [AddSubgroup.card_bot, Nat.cast_one, one_mul]
    exact (rowProb_le_one hw hs _).trans (by linarith)
  let : Finite (AddSubgroup (Host (q ^ S.J) k)) := finite_subgroups _ k
  obtain ⟨H, hH, hmax⟩ := {H | good H}.toFinite.exists_maximal ⟨⊥, hbot⟩
  have hne : H ≠ P := by
    rintro rfl
    exact absurd hH.2 (not_le.mpr hgt)
  obtain ⟨y, hyP, hyH, hqy⟩ := exists_root hH.1 hne S.J (fun x => funext fun i => killed_zmod S.J (x i))
  let H' : AddSubgroup (Host (q ^ S.J) k) := H ⊔ AddSubgroup.zmultiples y
  have hHH' : H ≤ H' := le_sup_left
  have hyH' : y ∈ H' := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y)
  have hH'P : H' ≤ P := sup_le hH.1 ((AddSubgroup.zmultiples_le_of_mem hyP))
  have hlo : 1 + 2 * S.e < (Nat.card H' : ℝ) * π H' := by
    by_contra! h
    exact hyH (hmax ⟨hH'P, h⟩ hHH' hyH')
  have hup : (Nat.card H' : ℝ) * π H' ≤ q * (1 + 2 * S.e) := by
    have hc : (Nat.card H' : ℝ) ≤ q * Nat.card H := by exact_mod_cast card_adjoin_le hqy
    have h0 : 0 ≤ π H' := rowProb_nonneg hw _
    calc
      _ ≤ (q * Nat.card H : ℝ) * π H := mul_le_mul hc (anti hHH') h0 (by positivity)
      _ = q * ((Nat.card H : ℝ) * π H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH.2 (by positivity)
  exact hX ⟨H', restricted E H' V, ⟨quiet hH'P, hlo⟩, hup, annihilates_restricted E H' hV hK⟩

end Crossing

end FiniteMath.LawEvery.Small
