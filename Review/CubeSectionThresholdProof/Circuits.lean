module

public import Review.CubeSectionThresholdProof.CircuitTests
public import Review.CubeSectionThresholdProof.Locality
public import Review.CubeSectionThresholdProof.TestLocality

@[expose] public section

/-! # Theorem 1.5, second item: circuits for the threshold of systems of tests

For given `k`, `m`, `L` the circuit is the AND of three parts, as in the paper: the string encodes
a system; every test has at most `w` nonzero coefficients; and for every tuple `(j_1, …, j_s)` of
tests and every tuple `(Y_1, …, Y_s)` of sets of at most `w` variables, either some test `j_l`
does not have the variables `Y_l`, or `Ψ` accepts the tables `χ_l` of the tests on their sets. Here
`Ψ` is the Boolean function of the table bits that says that at least `α 2^k` assignments of
`Fin k` restrict to an assignment in each table; it depends on `k`, which is fixed for the
circuit. Its correctness rests on Lemma 2.1 (`width_proof`), Theorem 12.2 (`locality_proof`) and
Theorem 12.3 (`test_locality_proof`), applied to the tests divided by `c_{j,k+1}`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionThresholds.Thr

open Finset
open scoped Classical

variable {k m L : ℕ}

/-- The text of `solutionCount` of the statement file (`Solution.lean` repeats that definition). The
number of `x ∈ {0,1}^k` that pass every test `c_{j,0} + c_{j,1} x₁ + ⋯ + c_{j,k} x_k ∈
{0, c_{j,k+1}}` of the string. -/
def solCount {k m L : ℕ} (z : Fin (m * (k+2) * L) → Bool) : ℕ :=
  #(univ.filter fun x : Fin k → Bool => ∀ j,
    coeff z j 0 + ∑ i : Fin k, coeff z j ⟨i + 1, by omega⟩ * (x i).toNat = 0 ∨
    coeff z j 0 + ∑ i : Fin k, coeff z j ⟨i + 1, by omega⟩ * (x i).toNat = coeff z j (Fin.last (k+1)))

/-- The coefficients of test `j` divided by `c_{j,k+1}`. -/
def ra (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) (i : Fin k) : ℝ :=
  (coeff z j ⟨i + 1, by omega⟩ : ℝ) / coeff z j (Fin.last (k+1))

/-- The constant of test `j` divided by `c_{j,k+1}`. -/
def rb (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) : ℝ :=
  (coeff z j 0 : ℝ) / coeff z j (Fin.last (k+1))

theorem real_pass_iff {z : Fin (m * (k+2) * L) → Bool} {j : Fin m}
    (hz : coeff z j (Fin.last (k+1)) ≠ 0) (x : Fin k → Bool) :
    (rb z j + ∑ i, ra z j i * ((x i).toNat : ℝ) = 0 ∨
      rb z j + ∑ i, ra z j i * ((x i).toNat : ℝ) = 1) ↔ IntPass z j x := by
  have hc : (coeff z j (Fin.last (k+1)) : ℝ) ≠ 0 := by exact_mod_cast hz
  have e : rb z j + ∑ i, ra z j i * ((x i).toNat : ℝ) =
      ((coeff z j 0 + ∑ i : Fin k, coeff z j ⟨i + 1, by omega⟩ * (x i).toNat : ℤ) : ℝ) /
        coeff z j (Fin.last (k+1)) := by
    simp only [ra, rb]
    push_cast
    rw [add_div, sum_div]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [e, div_eq_zero_iff, div_eq_one_iff_eq hc]
  unfold IntPass
  constructor
  · rintro ((h | h) | h)
    · left
      exact_mod_cast h
    · exact absurd h hc
    · right
      exact_mod_cast h
  · rintro (h | h)
    · left
      left
      exact_mod_cast h
    · right
      exact_mod_cast h

theorem systemCount_ra {z : Fin (m * (k+2) * L) → Bool} (hz : Encodes z) (T : Finset (Fin m)) :
    systemCount (ra z) (rb z) T = #(univ.filter fun x : Fin k → Bool => ∀ j ∈ T, IntPass z j x) := by
  unfold systemCount
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact forall₂_congr fun j _ => real_pass_iff (hz j) x

theorem solCount_eq {z : Fin (m * (k+2) * L) → Bool} (hz : Encodes z) :
    solCount z = systemCount (ra z) (rb z) univ := by
  rw [systemCount_ra hz]
  unfold solCount IntPass
  simp

/-- The variables with a nonzero coefficient in test `j`. -/
def supp (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) : Finset (Fin k) :=
  univ.filter fun v => coeff z j (var v) ≠ 0

theorem supp_supp (z : Fin (m * (k+2) * L) → Bool) (j : Fin m) : Supp z j (supp z j) :=
  fun v _ => by simp [supp]

theorem eq_supp {z : Fin (m * (k+2) * L) → Bool} {j : Fin m} {Y : Finset (Fin k)}
    (h : Supp z j Y) : Y = supp z j := by
  ext v
  simp only [supp, mem_filter, mem_univ, true_and]
  exact (h v (mem_univ v)).symm

/-- `Ψ` for the sets `Y_l`: at least `α 2^k` assignments of `Fin k` restrict to an assignment in
each table. -/
def psi (α : ℝ) {s : ℕ} (Yt : Fin s → Finset (Fin k)) (χ : (Σ l, (Yt l → Bool)) → Bool) : Bool :=
  decide (α * 2 ^ k ≤ (#(univ.filter fun x : Fin k → Bool => ∀ l, χ ⟨l, fun v => x v⟩ = true) : ℝ))

/-- The tables `χ_l` of the tests `j_l` on the sets `Y_l`. -/
def table (z : Fin (m * (k+2) * L) → Bool) {s : ℕ} (jt : Fin s → Fin m)
    (Yt : Fin s → Finset (Fin k)) (i : Σ l, (Yt l → Bool)) : Bool :=
  decide (TPred z (jt i.1) (ones (Yt i.1) i.2))

theorem psi_table {α : ℝ} {z : Fin (m * (k+2) * L) → Bool} (hz : Encodes z) {s : ℕ}
    {jt : Fin s → Fin m} {Yt : Fin s → Finset (Fin k)} (hS : ∀ l, Supp z (jt l) (Yt l)) :
    psi α Yt (table z jt Yt) = true ↔ α * 2 ^ k ≤ systemCount (ra z) (rb z) (univ.image jt) := by
  unfold psi
  rw [decide_eq_true_iff, systemCount_ra hz]
  have : (univ.filter fun x : Fin k → Bool => ∀ l, table z jt Yt ⟨l, fun v => x v⟩ = true) =
      univ.filter fun x => ∀ j ∈ univ.image jt, IntPass z j x := by
    ext x
    simp only [mem_filter, mem_univ, true_and, forall_mem_image, forall_const,
      table, decide_eq_true_eq]
    exact forall_congr' fun l => (intPass_iff (hS l) x).symm
  rw [this]

/-- A set of at most `s` tests is the set of the entries of a tuple, with repetitions. -/
theorem exists_tuple {s : ℕ} {T : Finset (Fin m)} (hT : #T ≤ s) (hne : T.Nonempty) :
    ∃ jt : Fin s → Fin m, univ.image jt = T := by
  obtain ⟨t0, ht0⟩ := hne
  let e := T.equivFin
  refine ⟨fun l => if h : (l : ℕ) < #T then (e.symm ⟨l, h⟩ : Fin m) else t0, ?_⟩
  ext t
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨l, rfl⟩
    split_ifs
    · exact (e.symm _).2
    · exact ht0
  · intro ht
    refine ⟨⟨e ⟨t, ht⟩, lt_of_lt_of_le (e ⟨t, ht⟩).2 hT⟩, ?_⟩
    simp

/-- The property that the circuit decides. -/
def Acc (α : ℝ) (w s : ℕ) (z : Fin (m * (k+2) * L) → Bool) : Prop :=
  Encodes z ∧ (∀ j ∈ (univ : Finset (Fin m)), ∃ Y ∈ smallSets k w, Supp z j Y) ∧
    ∀ jt ∈ (univ : Finset (Fin s → Fin m)), ∀ Yt ∈ Fintype.piFinset fun _ : Fin s => smallSets k w,
      (¬ ∀ l ∈ (univ : Finset (Fin s)), Supp z (jt l) (Yt l)) ∨ psi α Yt (table z jt Yt) = true

theorem acc_iff {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) {w : ℕ}
    (hw : ∀ (r : ℕ) (c₀ : ℝ) (c : Fin r → ℝ), w < #(univ.filter fun i => c i ≠ 0) →
      (passCount c₀ c : ℝ) < α * 2^r)
    {s : ℕ} (hs : 1 ≤ s) (hl : Local w α s) (z : Fin (m * (k+2) * L) → Bool) :
    Acc α w s z ↔ Encodes z ∧ α * 2^k ≤ solCount z := by
  constructor
  · rintro ⟨hz, h2, h3⟩
    refine ⟨hz, ?_⟩
    rw [solCount_eq hz]
    refine (test_locality_proof h₀ h₁ hw hs hl (ra z) (rb z)).mpr fun T hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have e : systemCount (ra z) (rb z) ∅ = 2 ^ k := by simp [systemCount]
      rw [e]
      push_cast
      have : (0:ℝ) < 2 ^ k := by positivity
      nlinarith
    · obtain ⟨jt, himage⟩ := exists_tuple hT hne
      have hS : ∀ l ∈ (univ : Finset (Fin s)), Supp z (jt l) (supp z (jt l)) :=
        fun l _ => supp_supp z (jt l)
      have hYt : (fun l => supp z (jt l)) ∈ Fintype.piFinset fun _ : Fin s => smallSets k w := by
        refine Fintype.mem_piFinset.mpr fun l => ?_
        obtain ⟨Y, hY, hSY⟩ := h2 (jt l) (mem_univ _)
        rw [← eq_supp hSY]
        exact hY
      rcases h3 jt (mem_univ _) _ hYt with h | h
      · exact absurd hS h
      · rw [psi_table hz (fun l => hS l (mem_univ l)), himage] at h
        exact h
  · rintro ⟨hz, hge⟩
    rw [solCount_eq hz] at hge
    refine ⟨hz, fun j _ => ⟨supp z j, ?_, supp_supp z j⟩, fun jt _ Yt _ => ?_⟩
    · simp only [smallSets, mem_filter, mem_univ, true_and]
      by_contra hlt
      push Not at hlt
      have hcard : #(univ.filter fun i => ra z j i ≠ 0) = #(supp z j) := by
        unfold supp
        refine congrArg card (filter_congr fun i _ => ?_)
        simp only [ra, var, ne_eq, div_eq_zero_iff, Int.cast_eq_zero, hz j, or_false]
      have h1 := hw k (rb z j) (ra z j) (by rw [hcard]; exact hlt)
      have h2 : systemCount (ra z) (rb z) univ ≤ systemCount (ra z) (rb z) {j} :=
        systemCount_anti _ _ (subset_univ _)
      rw [systemCount_single] at h2
      have : (systemCount (ra z) (rb z) univ : ℝ) ≤ passCount (rb z j) (ra z j) := by
        exact_mod_cast h2
      linarith
    · by_cases hS : ∀ l ∈ (univ : Finset (Fin s)), Supp z (jt l) (Yt l)
      · right
        rw [psi_table hz (fun l => hS l (mem_univ l))]
        exact hge.trans (by exact_mod_cast systemCount_anti _ _ (subset_univ _))
      · left
        exact hS

/-- The circuit for given `k`, `m`, `L`, with the exponents as parameters. -/
theorem decides_acc_of {α : ℝ} {w s N hT eT n0 a b : ℕ} (hN : 2 ≤ N) (hT2 : 2 ≤ hT)
    (hkN : k ≤ N) (hmN : m ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N)
    (htp : ∀ j Y', #Y' ≤ w →
      Decides N hT eT (fun z : Fin (m * (k+2) * L) → Bool => TPred z j Y'))
    (hn0 : s * 2 ^ w ≤ n0) (ha : #(Fintype.piFinset fun _ : Fin s => smallSets k w) ≤ N ^ a)
    (hb : #(univ : Finset (Fin s → Fin m)) ≤ N ^ b) :
    Decides N (hT + 8) (eT + 2 * n0 + s + a + b + 2 * w + 23)
      (fun z : Fin (m * (k+2) * L) → Bool => Acc α w s z) := by
  have hN1 : 1 ≤ N := by omega
  have hsN : s ≤ N ^ s := le_pow_self hN s
  have d1 : Decides N 2 4 (fun z : Fin (m * (k+2) * L) → Bool => Encodes z) := by
    have := decides_all hN (c := 1) (univ : Finset (Fin m)) (by simpa using hmN)
      (P := fun j z => coeff z j (Fin.last (k+1)) ≠ 0) fun j _ => decides_ne_zero hN hL hLN j _
    exact (this.mono hN1 (by omega) (by omega)).congr fun z => by simp [Encodes]
  have d2 : Decides N 5 (2 * w + 8) (fun z : Fin (m * (k+2) * L) → Bool =>
      ∀ j ∈ (univ : Finset (Fin m)), ∃ Y ∈ smallSets k w, Supp z j Y) := by
    have h := fun j (_ : j ∈ (univ : Finset (Fin m))) => decides_any hN (c := 2 * w)
      (smallSets k w) (card_smallSets hN hkN) (P := fun Y z => Supp z j Y)
      fun Y _ => decides_supp hN hL hLN hkN j Y
    have := decides_all hN (c := 1) (univ : Finset (Fin m)) (by simpa using hmN) h
    exact this.mono hN1 (by omega) (by omega)
  have part3 : ∀ (jt : Fin s → Fin m) (Yt : Fin s → Finset (Fin k)),
      Yt ∈ Fintype.piFinset (fun _ : Fin s => smallSets k w) →
      Decides N (hT + 4) (eT + 2 * n0 + s + 9) (fun z : Fin (m * (k+2) * L) → Bool =>
        (¬ ∀ l ∈ (univ : Finset (Fin s)), Supp z (jt l) (Yt l)) ∨
          psi α Yt (table z jt Yt) = true) := by
    intro jt Yt hYt
    have hYw : ∀ l, #(Yt l) ≤ w := fun l => by
      have := Fintype.mem_piFinset.mp hYt l
      simpa [smallSets] using this
    have dns : Decides N 5 (s + 7) (fun z : Fin (m * (k+2) * L) → Bool =>
        ¬ ∀ l ∈ (univ : Finset (Fin s)), Supp z (jt l) (Yt l)) := by
      have := decides_all hN (c := s) (univ : Finset (Fin s)) (by simpa using hsN)
        (P := fun l z => Supp z (jt l) (Yt l)) fun l _ => decides_supp hN hL hLN hkN (jt l) (Yt l)
      exact (this.not hN).mono hN1 (by omega) (by omega)
    have hκ : Fintype.card (Σ l : Fin s, (Yt l → Bool)) ≤ n0 := by
      rw [Fintype.card_sigma]
      calc ∑ l, Fintype.card (Yt l → Bool) ≤ ∑ _l : Fin s, 2 ^ w := sum_le_sum fun l _ => by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
            exact Nat.pow_le_pow_right (by norm_num) (hYw l)
        _ = s * 2 ^ w := by simp
        _ ≤ n0 := hn0
    have dpsi := decides_comb hN hκ (psi α Yt) (Q := fun i z => table z jt Yt i) fun i =>
      (htp (jt i.1) (ones (Yt i.1) i.2) ((card_ones _ _).trans (hYw i.1))).congr
        fun z => by simp [table]
    have := (dns.mono hN1 (by omega) (by omega) :
      Decides N (hT + 3) (eT + 2 * n0 + s + 7) _).or hN
      (dpsi.mono hN1 (le_refl _) (by omega))
    exact this.mono hN1 (by omega) (by omega)
  have d3 : Decides N (hT + 6) (eT + 2 * n0 + s + a + b + 11)
      (fun z : Fin (m * (k+2) * L) → Bool =>
        ∀ jt ∈ (univ : Finset (Fin s → Fin m)), ∀ Yt ∈ Fintype.piFinset fun _ : Fin s => smallSets k w,
          (¬ ∀ l ∈ (univ : Finset (Fin s)), Supp z (jt l) (Yt l)) ∨
            psi α Yt (table z jt Yt) = true) := by
    have inner : ∀ jt ∈ (univ : Finset (Fin s → Fin m)),
        Decides N (hT + 5) (eT + 2 * n0 + s + 9 + a + 1) (fun z : Fin (m * (k+2) * L) → Bool =>
          ∀ Yt ∈ Fintype.piFinset fun _ : Fin s => smallSets k w,
            (¬ ∀ l ∈ (univ : Finset (Fin s)), Supp z (jt l) (Yt l)) ∨
              psi α Yt (table z jt Yt) = true) := fun jt _ => by
      refine decides_all hN (c := a) _ ha fun Yt hYt => ?_
      exact part3 jt Yt hYt
    exact (decides_all hN (c := b) _ hb inner).mono hN1 (by omega) (by omega)
  have d23 := (d2.mono hN1 (by omega : 5 ≤ hT + 6)
      (by omega : 2 * w + 8 ≤ eT + 2 * n0 + s + a + b + 2 * w + 19)).and hN
    (d3.mono hN1 (le_refl _) (by omega : _ ≤ eT + 2 * n0 + s + a + b + 2 * w + 19))
  have := (d1.mono hN1 (by omega : 2 ≤ hT + 7)
    (by omega : 4 ≤ eT + 2 * n0 + s + a + b + 2 * w + 21)).and hN d23
  exact (this.mono hN1 (by omega) (by omega)).congr fun z => Iff.rfl

/-- The exponent of the size of `TPred` for sets of at most `w` variables. -/
def eT (w : ℕ) : ℕ := (2 * (w + 3) + 17) * (w + 1) + (w + 3) + 11

theorem decides_acc (α : ℝ) (w s : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    Decides (m * (k+2) * L) (8 * w + 22) (eT w + 2 * (s * 2 ^ w) + s + 2 * w * s + s + 2 * w + 23)
      (fun z : Fin (m * (k+2) * L) → Bool => Acc α w s z) := by
  have h1 : k + 2 ≤ m * (k + 2) := Nat.le_mul_of_pos_left _ hm
  have h2 : m * (k + 2) ≤ m * (k + 2) * L := Nat.le_mul_of_pos_right _ hL
  have h3 : m ≤ m * (k + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : L ≤ m * (k + 2) * L := Nat.le_mul_of_pos_left _ (by positivity)
  set N := m * (k + 2) * L with hNdef
  have hN : 2 ≤ N := by omega
  have hp : w + 3 ≤ N ^ (w + 2) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hN _)
  have hL' : L + w + 2 ≤ N ^ (w + 3) := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right N hp, Nat.mul_le_mul_left w (show 1 ≤ N by omega)]
  have htp : ∀ (j : Fin m) (Y' : Finset (Fin k)), #Y' ≤ w →
      Decides N (8 * w + 14) (eT w) (fun z : Fin (m * (k+2) * L) → Bool => TPred z j Y') := by
    intro j Y' hY'
    have := decides_tpred (N := N) hN hL hL' j Y' (by omega)
    refine this.mono (by omega) (by omega) ?_
    unfold eT
    have := Nat.mul_le_mul_left (2 * (w + 3) + 17) (show #Y' + 1 ≤ w + 1 by omega)
    omega
  have ha : #(Fintype.piFinset fun _ : Fin s => smallSets k w) ≤ N ^ (2 * w * s) := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left (card_smallSets hN (by omega)) s
  have hb : #(univ : Finset (Fin s → Fin m)) ≤ N ^ s := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) s
  exact (decides_acc_of hN (by omega) (by omega) (by omega) hL (by omega) htp (le_refl _) ha hb).mono
    (by omega) (by omega) (le_refl _)

/-- Theorem 1.5, second item. -/
theorem circuits_proof {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) : ∃ h e : ℕ, ∀ k m L : ℕ,
    1 ≤ k → 1 ≤ m → 1 ≤ L →
    ∃ C : Circuit (Fin (m * (k+2) * L)), C.depth ≤ h ∧ C.size ≤ (m * (k+2) * L) ^ e ∧
      ∀ z, C.eval z = true ↔ Encodes z ∧ α * 2^k ≤ solCount z := by
  obtain ⟨w, hw⟩ := width_proof.2 α h₀
  obtain ⟨s, hs, hl⟩ := locality_proof w h₀ h₁
  refine ⟨8 * w + 22, eT w + 2 * (s * 2 ^ w) + s + 2 * w * s + s + 2 * w + 23,
    fun k m L hk hm hL => ?_⟩
  obtain ⟨C, hd, hsz, hC⟩ := decides_acc α w s hk hm hL
  exact ⟨C, hd, hsz, fun z => (hC z).trans (acc_iff h₀ h₁ hw hs hl z)⟩

end FiniteMath.Verification.CubeSectionThresholds.Thr
