module

public import Review.ExpansionSecondProof.Pairs
public import Review.ExpansionProof.QuotientClearing
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-! # Two right relations at every prime power of an eligible order -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Matrix
open scoped Classical

variable {m N : ℕ}

/-- The integral matrix of a sample given by its rows. -/
def matZ (B : Fin m → Fin N → Fin 5) : Matrix (Fin m) (Fin N) ℤ := Matrix.of fun i j => val (B i j)

/-- The column with label j. -/
def col (B : Fin m → Fin N → Fin 5) (j : Fin N) : Fin m → Fin 5 := fun i => B i j

/-- Full row rank over the rationals. -/
def FullRow (B : Fin m → Fin N → Fin 5) : Prop := FiniteMath.Boundary.full (matZ B)

/-- An integral row with a unit coordinate modulo every prime divisor of q. -/
def PrimZ (q : ℕ) (v : Fin m → ℤ) : Prop := ∀ p, p.Prime → p ∣ q → ∃ i, ¬ (p : ℤ) ∣ v i

/-- The row v annihilates all columns modulo q. -/
def Kills (q : ℕ) (v : Fin m → ℤ) (B : Fin m → Fin N → Fin 5) : Prop :=
  ∀ j, (q : ℤ) ∣ dot v (col B j)

theorem mulVec_matZ (B : Fin m → Fin N → Fin 5) (u : Fin N → ℤ) (i : Fin m) :
    (matZ B *ᵥ u) i = dot u (B i) := by
  simp only [mulVec, dotProduct, matZ, of_apply, dot, mul_comm]

/-- Exchange of the two orders of summation. -/
theorem dot_dot (B : Fin m → Fin N → Fin 5) (v : Fin m → ℤ) (u : Fin N → ℤ) :
    ∑ i, v i * dot u (B i) = ∑ j, u j * dot v (col B j) := by
  simp only [dot, mul_sum, col]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- A primitive integral right relation. -/
theorem exists_kernel (hN : m < N) (B : Fin m → Fin N → Fin 5) :
    ∃ k : Fin N → ℤ, (∀ i, dot k (B i) = 0) ∧ ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ k j := by
  let f := ((matZ B).map (Int.castRingHom ℚ)).mulVecLin
  have hf : ¬ Function.Injective f := by
    intro h
    have := LinearMap.finrank_le_finrank_of_injective h
    simp at this
    omega
  obtain ⟨x, hx, hx₀⟩ : ∃ x, f x = 0 ∧ x ≠ 0 := by
    by_contra! h
    exact hf ((injective_iff_map_eq_zero f).mpr h)
  obtain ⟨h, hh, hz⟩ := FiniteMath.Boundary.exists_common_denominator
    (fun (_ : Fin 1) (j : Fin N) => x j)
  choose z hz using hz 0
  have hzker (i : Fin m) : dot z (B i) = 0 := by
    apply Int.cast_injective (α := ℚ)
    have := congrFun hx i
    simp only [f, mulVecLin_apply, mulVec, dotProduct, map_apply, matZ, of_apply,
      eq_intCast, Pi.zero_apply] at this
    unfold dot
    push_cast
    simp only [hz]
    calc ∑ j, (h : ℚ) * x j * (val (B i j) : ℚ) = h * ∑ j, (val (B i j) : ℚ) * x j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have hz₀ : ∃ j ∈ (univ : Finset (Fin N)), z j ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx₀
    refine ⟨j, mem_univ _, fun h0 => hj ?_⟩
    have := hz j
    rw [h0, Int.cast_zero] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact absurd (by exact_mod_cast h1) hh.ne'
    · exact h1
  obtain ⟨g, hg, hg1⟩ := univ.extract_gcd z ⟨hz₀.choose, mem_univ _⟩
  have hd : univ.gcd z ≠ 0 := by
    intro h0
    obtain ⟨j, hj, hj'⟩ := hz₀
    exact hj' (by rw [hg j hj, h0, zero_mul])
  refine ⟨g, fun i => ?_, fun p hp => ?_⟩
  · have h₁ : univ.gcd z * dot g (B i) = dot z (B i) := by
      unfold dot
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [← mul_assoc, ← hg j hj]
    rw [hzker] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left hd
  · by_contra! h
    have h₁ : (p : ℤ) ∣ univ.gcd g := dvd_gcd fun j _ => h j
    rw [hg1] at h₁
    have h₂ := Int.eq_one_of_dvd_one (by positivity) h₁
    exact hp.one_lt.ne' (by exact_mod_cast h₂)

/-- The second right relation at a prime power. -/
theorem exists_second {B : Fin m → Fin N → Fin 5} (hB : FullRow B) {q p e : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (hq : p ^ e ∣ q) {v : Fin m → ℤ} (hv : PrimZ q v) (hk : Kills q v B)
    (k : Fin N → ℤ) (hkB : ∀ i, dot k (B i) = 0) :
    ∃ u : Fin N → ℤ, (∀ i, ((p ^ e : ℕ) : ℤ) ∣ dot u (B i)) ∧
      ∀ c : ℤ, ∃ j, ¬ (p : ℤ) ∣ u j - c * k j := by
  have hex : ∃ h : ℕ, 0 < h ∧ FiniteMath.Boundary.clears (matZ B) h := hB.exists_clears
  obtain ⟨hE, hcl⟩ := Nat.find_spec hex
  set E := Nat.find hex
  have hdvd : p ^ e ∣ E := by
    obtain ⟨i, hi⟩ := hv p hp ((dvd_pow_self p (by omega)).trans hq)
    obtain ⟨u, hu⟩ := hcl i
    have h₁ := dot_dot B v u
    have h₂ : ∑ i', v i' * dot u (B i') = v i * E := by
      simp only [← mulVec_matZ, hu, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ,
        ite_true]
    have h₃ : ((p ^ e : ℕ) : ℤ) ∣ v i * E := by
      rw [← h₂, h₁]
      exact dvd_sum fun j _ => Dvd.dvd.mul_left
        ((Int.natCast_dvd_natCast.mpr hq).trans (hk j)) _
    have hc : IsCoprime ((p ^ e : ℕ) : ℤ) (v i) := by
      push_cast
      apply IsCoprime.pow_left
      exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hi
    exact Int.natCast_dvd_natCast.mp (hc.dvd_of_dvd_mul_left h₃)
  have hpE : p ∣ E := (dvd_pow_self p (by omega)).trans hdvd
  obtain ⟨E', hE'⟩ := hpE
  have hE'₀ : 0 < E' := Nat.pos_of_ne_zero fun h => by rw [hE', h, mul_zero] at hE; omega
  have hlt : E' < E := by rw [hE']; nlinarith [hp.two_le]
  have hnot := Nat.find_min hex hlt
  have hnc : ¬ FiniteMath.Boundary.clears (matZ B) E' := fun h => hnot ⟨hE'₀, h⟩
  unfold FiniteMath.Boundary.clears at hnc
  push Not at hnc
  obtain ⟨i₀, hi₀⟩ := hnc
  obtain ⟨u, hu⟩ := hcl i₀
  refine ⟨u, fun i => ?_, fun c => ?_⟩
  · rw [← mulVec_matZ, hu, Pi.single_apply]
    split
    · exact Int.natCast_dvd_natCast.mpr hdvd
    · exact dvd_zero _
  · by_contra! h
    choose u' hu' using h
    refine hi₀ u' ?_
    funext i
    have hp₀ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp₀
    have h₁ : (p : ℤ) * dot u' (B i) = dot u (B i) - c * dot k (B i) := by
      simp only [dot, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← hu' j]; ring
    rw [mulVec_matZ, h₁, hkB, mul_zero, sub_zero, ← mulVec_matZ, hu, hE']
    simp only [Pi.single_apply]
    split <;> simp

/-- The omitted column is recovered from the others, rationally and modulo q. -/
def Can (q : ℕ) (B : Fin m → Fin N → Fin 5) (j : Fin N) : Prop :=
  (∃ k : Fin N → ℤ, (∀ i, dot k (B i) = 0) ∧ k j ≠ 0) ∧
  ∀ v : Fin m → ℤ, (∀ j', j' ≠ j → (q : ℤ) ∣ dot v (col B j')) → (q : ℤ) ∣ dot v (col B j)

/-- A unit coordinate of a relation modulo each prime power recovers the column. -/
theorem dvd_of_relations {q : ℕ} {B : Fin m → Fin N → Fin 5} {j : Fin N}
    (h : ∀ p e : ℕ, p.Prime → 1 ≤ e → p ^ e ∣ q → ∃ z : Fin N → ℤ,
      (∀ i, ((p ^ e : ℕ) : ℤ) ∣ dot z (B i)) ∧ ¬ (p : ℤ) ∣ z j)
    (v : Fin m → ℤ) (hv : ∀ j', j' ≠ j → (q : ℤ) ∣ dot v (col B j')) :
    (q : ℤ) ∣ dot v (col B j) := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  rcases Nat.eq_zero_or_pos e with rfl | he₀
  · simp
  obtain ⟨z, hz, hzj⟩ := h p e hp he₀ he
  have h₁ := dot_dot B v z
  have h₂ : ((p ^ e : ℕ) : ℤ) ∣ ∑ j', z j' * dot v (col B j') := by
    rw [← h₁]
    exact dvd_sum fun i _ => Dvd.dvd.mul_left (hz i) _
  rw [← add_sum_erase _ _ (mem_univ j)] at h₂
  have h₃ : ((p ^ e : ℕ) : ℤ) ∣ ∑ j' ∈ univ.erase j, z j' * dot v (col B j') :=
    dvd_sum fun j' hj' => Dvd.dvd.mul_left
      ((Int.natCast_dvd_natCast.mpr he).trans (hv j' (mem_erase.mp hj').1)) _
  have h₄ := (dvd_add_left h₃).mp h₂
  have hc : IsCoprime ((p ^ e : ℕ) : ℤ) (z j) := by
    push_cast
    apply IsCoprime.pow_left
    exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hzj
  exact Int.natCast_dvd.mp (hc.dvd_of_dvd_mul_left h₄)

/-! ## Grouping the primes -/

theorem exists_groups {Y : ℕ} (hY : 1 ≤ Y) (J : ℕ) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p ≤ Y) → ∏ p ∈ P, p ≤ Y ^ J →
      ∃ f : Fin (J+1) → Finset ℕ, (∀ i, f i ⊆ P ∧ ∏ p ∈ f i, p ≤ Y ^ 2) ∧
        ∀ p ∈ P, ∃ i, p ∈ f i := by
  induction J with
  | zero =>
    intro P _ hprod
    refine ⟨fun _ => P, fun _ => ⟨subset_rfl, ?_⟩, fun p hp => ⟨0, hp⟩⟩
    rw [pow_zero] at hprod
    exact hprod.trans (Nat.one_le_pow _ _ hY)
  | succ J ih =>
    intro P hP hprod
    by_cases hsmall : ∏ p ∈ P, p ≤ Y ^ 2
    · exact ⟨fun _ => P, fun _ => ⟨subset_rfl, hsmall⟩, fun p hp => ⟨0, hp⟩⟩
    push Not at hsmall
    have hbig : ∃ S ⊆ P, Y ≤ ∏ p ∈ S, p :=
      ⟨P, subset_rfl, by nlinarith⟩
    -- a subset of least cardinality with product at least Y
    obtain ⟨S, hS⟩ : ∃ S, Minimal (fun S => S ⊆ P ∧ Y ≤ ∏ p ∈ S, p) S := by
      obtain ⟨S, hS, hYS⟩ := hbig
      have hfin : {S | S ⊆ P ∧ Y ≤ ∏ p ∈ S, p}.Finite :=
        (P.powerset.finite_toSet).subset fun S hS => mem_coe.mpr (mem_powerset.mpr hS.1)
      obtain ⟨S', hS'⟩ := hfin.exists_minimal ⟨S, hS, hYS⟩
      exact ⟨S', hS'⟩
    obtain ⟨⟨hSP, hYS⟩, hmin⟩ := hS
    have hS2 : ∏ p ∈ S, p ≤ Y ^ 2 := by
      by_cases he : S = ∅
      · rw [he, prod_empty]; exact Nat.one_le_pow _ _ hY
      obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.mp he
      have h₁ : ∏ r ∈ S.erase p, r < Y := by
        by_contra! h
        have := hmin ⟨(erase_subset _ _).trans hSP, h⟩ (erase_subset p S) hp
        exact absurd rfl (mem_erase.mp this).1
      rw [← mul_prod_erase S _ hp, sq]
      exact Nat.mul_le_mul (hP p (hSP hp)) h₁.le
    obtain ⟨f, hf, hcov⟩ := ih (P \ S) (fun p hp => hP p (mem_sdiff.mp hp).1) (by
      have h₁ : (∏ p ∈ P \ S, p) * ∏ p ∈ S, p = ∏ p ∈ P, p := prod_sdiff hSP
      have h₂ : (∏ p ∈ P \ S, p) * Y ≤ Y ^ J * Y := by
        rw [← pow_succ]
        exact (Nat.mul_le_mul_left _ hYS).trans (h₁.trans_le hprod)
      exact Nat.le_of_mul_le_mul_right h₂ hY)
    refine ⟨Fin.cons S f, fun i => ?_, fun p hp => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ⟨hSP, hS2⟩
      · simpa using ⟨(hf i).1.trans sdiff_subset, (hf i).2⟩
    · by_cases hpS : p ∈ S
      · exact ⟨0, by simpa using hpS⟩
      · obtain ⟨i, hi⟩ := hcov p (mem_sdiff.mpr ⟨hp, hpS⟩)
        exact ⟨i.succ, by simpa using hi⟩

/-- An order whose primes split into few groups. -/
structure Split (D Y J q : ℕ) : Prop where
  one_lt : 1 < q
  primes : ∀ p, p.Prime → p ∣ q → D < p
  large : (q.primeFactors.filter (Y < ·)).card ≤ J
  small : ∏ p ∈ q.primeFactors.filter (· ≤ Y), p ≤ Y ^ J

/-- The number of columns that cannot be removed. -/
theorem card_not_can {D Y J K₀ : ℕ} (hY : 1 ≤ Y) {K : ℝ} (hN : m < N) {B : Fin m → Fin N → Fin 5}
    (hB : FullRow B) (hnar : ¬ Narrow D K₀ B) (hmany : ¬ ManyZeros D (Y^2) K B) (hK : 0 ≤ K)
    {q : ℕ} (hq : Split D Y J q) {v : Fin m → ℤ} (hv : PrimZ q v) (hkill : Kills q v B) :
    ((univ.filter fun j => ¬ Can q B j).card : ℝ) ≤ (J+1) * ((N - K₀ : ℕ) + K) := by
  obtain ⟨k, hk, hkp⟩ := exists_kernel hN B
  have hq₀ : q ≠ 0 := by have := hq.one_lt; omega
  -- the second relation at the exact power of each prime
  have hsec : ∀ p, p.Prime → p ∣ q → ∃ u : Fin N → ℤ,
      (∀ i, ((p ^ q.factorization p : ℕ) : ℤ) ∣ dot u (B i)) ∧
        ∀ c : ℤ, ∃ j, ¬ (p : ℤ) ∣ u j - c * k j := fun p hp hpq =>
    exists_second hB hp (hp.factorization_pos_of_dvd hq₀ hpq) (Nat.ordProj_dvd q p) hv hkill k hk
  choose! u hu hu' using hsec
  -- zeros of the first relation modulo a prime
  let Z (p : ℕ) : Finset (Fin N) := univ.filter fun j => (p : ℤ) ∣ k j
  have hZ (p : ℕ) (hp : p.Prime) (hpq : p ∣ q) : (Z p).card ≤ N - K₀ := by
    by_contra! h
    refine hnar ⟨p, hp, hq.primes p hp hpq, fun j => ((k j : ℤ) : ZMod p), ?_, fun i => ?_, ?_⟩
    · intro h0
      obtain ⟨j, hj⟩ := hkp p hp
      exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 j))
    · have := congrArg (Int.cast : ℤ → ZMod p) (hk i)
      simpa [dot, test] using this
    · have h₁ : (univ.filter fun j => ((k j : ℤ) : ZMod p) ≠ 0) = univ \ Z p := by
        ext j
        simp [Z, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [h₁, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
  let C (p : ℕ) : Finset (Fin N) := univ.filter fun j => (p : ℤ) ∣ k j ∧ (p : ℤ) ∣ u p j
  obtain ⟨f, hf, hcov⟩ := exists_groups hY J (q.primeFactors.filter (· ≤ Y))
    (fun p hp => (mem_filter.mp hp).2) hq.small
  have hpf {p : ℕ} (hp : p ∈ q.primeFactors) : p.Prime ∧ p ∣ q :=
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  -- each group has few common zeros
  have hgroup (i : Fin (J+1)) : ((∑ p ∈ f i, (C p).card : ℕ) : ℝ) ≤ K := by
    by_cases he : f i = ∅
    · rw [he, sum_empty]; exact_mod_cast hK
    by_contra! hlt
    apply hmany
    let Q := ∏ p ∈ f i, p
    have hsub : ∀ p ∈ f i, p.Prime ∧ p ∣ q := fun p hp =>
      hpf (mem_filter.mp ((hf i).1 hp)).1
    have hQpf : Q.primeFactors = f i := Nat.primeFactors_prod fun p hp => (hsub p hp).1
    have hmemQ {p : ℕ} (hp : p.Prime) (hpQ : p ∣ Q) : p ∈ f i := by
      rw [← hQpf]
      refine Nat.mem_primeFactors.mpr ⟨hp, hpQ, ?_⟩
      exact prod_ne_zero_iff.mpr fun r hr => (hsub r hr).1.ne_zero
    have hQ₀ : NeZero Q := ⟨prod_ne_zero_iff.mpr fun r hr => (hsub r hr).1.ne_zero⟩
    have hmod : Modest D (Y^2) Q := by
      refine ⟨?_, ?_, (hf i).2, fun p hp hpQ => ?_⟩
      · refine (Nat.squarefree_prod_primeFactors q).squarefree_of_dvd ?_
        exact prod_dvd_prod_of_subset _ _ _ fun p hp => (mem_filter.mp ((hf i).1 hp)).1
      · obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.mp he
        exact (hsub p hp).1.one_lt.trans_le (Nat.le_of_dvd (NeZero.pos Q) (dvd_prod_of_mem _ hp))
      · exact hq.primes p hp (hsub p (hmemQ hp hpQ)).2
    -- combine the second relations
    have hcrt (j : Fin N) : ∃ y : ℤ, ∀ p ∈ f i, (p : ℤ) ∣ y - u p j := by
      obtain ⟨y, hy⟩ := Ideal.exists_forall_sub_mem_ideal
        (I := fun p : {p // p ∈ f i} => Ideal.span {((p : ℕ) : ℤ)}) (fun p r hpr => by
          change IsCoprime (Ideal.span {((p : ℕ) : ℤ)}) (Ideal.span {((r : ℕ) : ℤ)})
          rw [Ideal.isCoprime_span_singleton_iff]
          exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hsub p p.2).1
            (hsub r r.2).1).mpr fun h => hpr (Subtype.ext h)))
        (fun p => u p j)
      exact ⟨y, fun p hp => Ideal.mem_span_singleton.mp (hy ⟨p, hp⟩)⟩
    choose y hy using hcrt
    refine ⟨Q, hmod, fun j => ((k j : ℤ) : ZMod Q), fun j => ((y j : ℤ) : ZMod Q), ?_, ?_, ?_, ?_⟩
    · intro p hp hpQ a b hab
      have hpf := hmemQ hp hpQ
      have : Fact p.Prime := ⟨hp⟩
      have hyu (j : Fin N) : ((y j : ℤ) : ZMod p) = u p j := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hy j p hpf)
        push_cast at this
        exact sub_eq_zero.mp this
      have hab (j : Fin N) : a * ((k j : ℤ) : ZMod p) + b * ((u p j : ℤ) : ZMod p) = 0 := by
        have := hab j
        simp only [red, map_intCast] at this
        rwa [hyu] at this
      have hb : b = 0 := by
        by_contra hb
        obtain ⟨c, hc⟩ := ZMod.intCast_surjective (-(a / b))
        obtain ⟨j, hj⟩ := hu' p hp (hsub p hpf).2 c
        apply hj
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hc]
        have := hab j
        field_simp
        linear_combination this
      refine ⟨?_, hb⟩
      obtain ⟨j, hj⟩ := hkp p hp
      have h₁ := hab j
      rw [hb, zero_mul, add_zero] at h₁
      exact (mul_eq_zero.mp h₁).resolve_right fun h =>
        hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    · intro i'
      have := congrArg (Int.cast : ℤ → ZMod Q) (hk i')
      simpa [dot, test] using this
    · intro i'
      have h₁ : (Q : ℤ) ∣ dot y (B i') := by
        rw [Int.natCast_dvd]
        apply Finset.prod_primes_dvd
        · exact fun p hp => (hsub p hp).1.prime
        · intro p hp
          rw [← Int.natCast_dvd]
          have h₂ : (p : ℤ) ∣ dot (u p) (B i') :=
            (Int.natCast_dvd_natCast.mpr (dvd_pow_self p
              ((hsub p hp).1.factorization_pos_of_dvd hq₀ (hsub p hp).2).ne')).trans
              (hu p (hsub p hp).1 (hsub p hp).2 i')
          have h₃ : (p : ℤ) ∣ dot y (B i') - dot (u p) (B i') := by
            simp only [dot, ← sum_sub_distrib, ← sub_mul]
            exact dvd_sum fun j _ => Dvd.dvd.mul_right (hy j p hp) _
          exact (dvd_sub_left h₂).mp h₃
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₁
      simpa [dot, test] using this
    · refine hlt.le.trans_eq ?_
      unfold zeros
      rw [hQpf]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      have hpQ : p ∣ Q := dvd_prod_of_mem _ hp
      congr 1
      ext j
      simp only [C, mem_filter, mem_univ, true_and]
      have hval (z : ℤ) : p ∣ ((z : ZMod Q)).val ↔ (p : ℤ) ∣ z := by
        rw [← ZMod.natCast_eq_zero_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
          ← ZMod.cast_eq_val, ZMod.cast_intCast hpQ]
      rw [hval, hval]
      have : (p : ℤ) ∣ y j ↔ (p : ℤ) ∣ u p j := by
        constructor
        · intro h; exact (dvd_sub_right h).mp (hy j p hp)
        · intro h; exact (dvd_sub_left h).mp (hy j p hp)
      rw [this]
  -- every column that cannot be removed fails at some prime
  obtain ⟨p₀, hp₀, hp₀q⟩ := Nat.exists_prime_and_dvd hq.one_lt.ne'
  let big := q.primeFactors.filter (Y < ·)
  have hcover : (univ.filter fun j => ¬ Can q B j) ⊆
      Z p₀ ∪ (big.biUnion Z ∪ univ.biUnion fun i => (f i).biUnion C) := by
    intro j hj
    have hj := (mem_filter.mp hj).2
    by_contra hnot
    simp only [mem_union, mem_biUnion, mem_univ, true_and, not_or, not_exists, not_and] at hnot
    obtain ⟨h₀, h₁, h₂⟩ := hnot
    apply hj
    refine ⟨⟨k, hk, fun h => h₀ (mem_filter.mpr ⟨mem_univ _, by rw [h]; exact dvd_zero _⟩)⟩, ?_⟩
    intro v' hv'
    refine dvd_of_relations (fun p e hp he hpe => ?_) v' hv'
    have hpq : p ∣ q := (dvd_pow_self p (by omega)).trans hpe
    have hpm : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq₀⟩
    have hef : p ^ e ∣ p ^ q.factorization p :=
      pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hq₀).mp hpe)
    by_cases hkj : (p : ℤ) ∣ k j
    · rcases lt_or_ge Y p with hY' | hY'
      · exact (h₁ p (mem_filter.mpr ⟨hpm, hY'⟩) (mem_filter.mpr ⟨mem_univ _, hkj⟩)).elim
      · obtain ⟨i, hi⟩ := hcov p (mem_filter.mpr ⟨hpm, hY'⟩)
        refine ⟨u p, fun i' => (Int.natCast_dvd_natCast.mpr hef).trans (hu p hp hpq i'),
          fun huj => h₂ i p hi (mem_filter.mpr ⟨mem_univ _, hkj, huj⟩)⟩
    · exact ⟨k, fun i' => by rw [hk]; exact dvd_zero _, hkj⟩
  have hc := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hc₁ : (big.biUnion Z).card ≤ J * (N - K₀) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (N - K₀) fun p hp => ?_).trans ?_)
    · exact hZ p (hpf (mem_filter.mp hp).1).1 (hpf (mem_filter.mp hp).1).2
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hq.large
  have hc₂ : ((univ.biUnion fun i => (f i).biUnion C).card : ℝ) ≤ (J+1) * K := by
    calc _ ≤ ((∑ i, ∑ p ∈ f i, (C p).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
      _ = ∑ i, ((∑ p ∈ f i, (C p).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i : Fin (J+1), K := sum_le_sum fun i _ => hgroup i
      _ = _ := by simp
  have hc₀ := hZ p₀ hp₀ hp₀q
  have hc' : ((univ.filter fun j => ¬ Can q B j).card : ℝ) ≤
      (Z p₀).card + ((big.biUnion Z).card + (univ.biUnion fun i => (f i).biUnion C).card) := by
    exact_mod_cast hc
  have hc₀' : ((Z p₀).card : ℝ) ≤ (N - K₀ : ℕ) := by exact_mod_cast hc₀
  have hc₁' : ((big.biUnion Z).card : ℝ) ≤ J * (N - K₀ : ℕ) := by exact_mod_cast hc₁
  linarith

end FiniteMath.SecondTerm
end
