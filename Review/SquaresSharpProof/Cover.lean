module

public import Review.SquaresSharpProof.Expo
public import Review.SquaresSharpProof.Weigh

@[expose] public section

/-! # The finite form of the atom lemma -/

noncomputable section
namespace SquaresSh
open Finset MarginCost MarginLowRank MarginGood MarginGain SquaresAt SquaresCt SquaresRt
open scoped Classical

/-- A table with a relation that has a large atom modulo q. -/
def Viol {n : ℕ} (κ A p : ℝ) (a k : ℕ) (X : Table n n) : Prop :=
  MarginLowRank.Answer.Regular a a X ∧ Core p X ∧ ∃ u, SquaresLn.Rel X u ∧ ¬ Clash k u ∧ SpreadZ u ∧ ∃ q : ℕ, ∃ _ : NeZero q,
    2 / q < T κ (fun i => (u i : ZMod q)) ∧ Real.exp (-(2 * A)) < T κ (fun i => (u i : ZMod q))

lemma T_nonneg {n q : ℕ} [NeZero q] (n0 : 0 < n) (κ : ℝ) (v : Fin n → ZMod q) : 0 ≤ T κ v := le_trans (by unfold term; positivity) (term_le κ v ⟨0, n0⟩)

lemma T_le_one {n q : ℕ} [NeZero q] (n0 : 0 < n) {κ : ℝ} (hκ : 0 ≤ κ) (v : Fin n → ZMod q) : T κ v ≤ 1 := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  refine ciSup_le fun b => ?_
  unfold term
  calc _ ≤ 1 / (q : ℝ) * ∑ _z : ZMod q, (1 : ℝ) := by
        gcongr with z _
        refine Real.exp_le_one_iff.2 ?_
        have : 0 ≤ energy z fun i => v i - v b := sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
    _ = 1 := by simp [ZMod.card, q0.ne']

/-- A guess: a modulus and the residues on the list. -/
abbrev Gs (s : ℕ) := Σ q : {q : ℕ // q ≠ 0}, (Fin s → ZMod q.1)

/-- The atom of a guess. -/
def Tg {n : ℕ} (κ : ℝ) (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (z : Gs #K) : ℝ := haveI : NeZero z.1.1 := ⟨z.1.2⟩; T κ (Fw K F z.2)

/-- The guesses that the exposed columns allow. -/
def Sg {n : ℕ} (κ : ℝ) (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (k₀ : Fin n) (f : Fin #K → Fin n) (c : Fin n → Fin n → Bool) : Finset (Gs #K) :=
  if (Um K F k₀ f c).det = 0 then ∅ else
    ((Um K F k₀ f c).det.natAbs.divisors.subtype fun q => q ≠ 0).sigma fun q =>
      haveI : NeZero q.1 := ⟨q.2⟩
      univ.filter fun w : Fin #K → ZMod q.1 => ((Um K F k₀ f c).map (Int.cast : ℤ → ZMod q.1)).mulVec w = 0 ∧ 0 < T κ (Fw K F w)

def gg {n : ℕ} (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (k₀ : Fin n) (z : Gs #K) (c : Fin n → Fin n → Bool) (y : Fin n → Bool) : Prop :=
  ∑ i, (if y i then Fw K F z.2 i else 0) = ∑ i, (if c k₀ i then Fw K F z.2 i else 0)

def om' {n : ℕ} (κ L : ℝ) (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (z : Gs #K) : ℝ := (80 / (L * Tg κ K F z)) ^ (n - 1 - #K)

def Cc {n s : ℕ} (k₀ : Fin n) (f : Fin s → Fin n) : Finset (Fin n) := insert k₀ (univ.image f)

def Vl {n : ℕ} (κ L : ℝ) (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (k₀ : Fin n) (f : Fin #K → Fin n) (c : Fin n → Fin n → Bool) : ℝ :=
  ∑ z ∈ Sg κ K F k₀ f (fun k => if k ∈ Cc k₀ f then c k else fun _ => false),
    (if ∀ k ∉ Cc k₀ f, gg K F k₀ z (fun k => if k ∈ Cc k₀ f then c k else fun _ => false) (c k) then om' κ L K F z else 0)

lemma Tg_nonneg {n : ℕ} (n0 : 0 < n) (κ : ℝ) (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (z : Gs #K) : 0 ≤ Tg κ K F z := by
  haveI : NeZero z.1.1 := ⟨z.1.2⟩
  exact T_nonneg n0 _ _

lemma om'_nonneg {n : ℕ} (n0 : 0 < n) {κ L : ℝ} (L0 : 0 < L) (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (z : Gs #K) : 0 ≤ om' κ L K F z := by
  have := Tg_nonneg n0 κ K F z
  unfold om'; positivity

lemma Vl_nonneg {n : ℕ} (n0 : 0 < n) {κ L : ℝ} (L0 : 0 < L) (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (k₀ : Fin n) (f : Fin #K → Fin n) (c : Fin n → Fin n → Bool) : 0 ≤ Vl κ L K F k₀ f c :=
  sum_nonneg fun z _ => by split_ifs; exacts [om'_nonneg n0 L0 K F z, le_rfl]

lemma cut_Um {n : ℕ} (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (k₀ : Fin n) (f : Fin #K → Fin n) (c : Fin n → Fin n → Bool) :
    Um K F k₀ f (fun k => if k ∈ Cc k₀ f then c k else fun _ => false) = Um K F k₀ f c := by
  have k0 : k₀ ∈ Cc k₀ f := mem_insert_self _ _
  have kf : ∀ i, f i ∈ Cc k₀ f := fun i => mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  funext m l
  unfold Um
  simp only [ite_eq_left k0, ite_eq_left (kf m)]

lemma cut_Sg {n : ℕ} (κ : ℝ) (K : Finset (Fin n)) (F : Fin n → Fin n → ℤ) (k₀ : Fin n) (f : Fin #K → Fin n) (c : Fin n → Fin n → Bool) :
    Sg κ K F k₀ f (fun k => if k ∈ Cc k₀ f then c k else fun _ => false) = Sg κ K F k₀ f c := by
  unfold Sg; rw [cut_Um]

lemma Sg_card {n m : ℕ} (n1 : 1 ≤ n) (m1 : 1 ≤ m) (κ : ℝ) {K : Finset (Fin n)} (hK : #K ≤ m) {F : Fin n → Fin n → ℤ} (F1 : ∀ i j, |F i j| ≤ 1) (k₀ : Fin n) (f : Fin #K → Fin n) (c : Fin n → Fin n → Bool) :
    (Um K F k₀ f c).det.natAbs ≤ (m * n) ^ m ∧ #(Sg κ K F k₀ f c) ≤ ((m * n) ^ m) ^ 2 := by
  have dn : (Um K F k₀ f c).det.natAbs ≤ (m * n) ^ m := by
    calc _ ≤ (#K).factorial * n ^ #K := Um_det K F F1 k₀ f c
      _ ≤ m ^ m * n ^ m := Nat.mul_le_mul (((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hK _)).trans (Nat.pow_le_pow_right m1 hK)) (Nat.pow_le_pow_right n1 hK)
      _ = _ := (mul_pow _ _ _).symm
  refine ⟨dn, ?_⟩
  unfold Sg
  split_ifs with h
  · simp
  rw [card_sigma]
  calc _ ≤ ∑ _q ∈ (Um K F k₀ f c).det.natAbs.divisors.subtype fun q => q ≠ 0, (Um K F k₀ f c).det.natAbs := by
        refine sum_le_sum fun q _ => ?_
        haveI : NeZero q.1 := ⟨q.2⟩
        refine le_trans (card_le_card fun w hw => ?_) (SquaresKr.kernel_card (q := q.1) (Um K F k₀ f c) h)
        exact mem_fl.2 ⟨mem_univ _, (mem_fl.1 hw).2.1⟩
    _ = #((Um K F k₀ f c).det.natAbs.divisors.subtype fun q => q ≠ 0) * (Um K F k₀ f c).det.natAbs := by rw [sum_const, smul_eq_mul]
    _ ≤ (m * n) ^ m * (m * n) ^ m := by
        refine Nat.mul_le_mul (le_trans ?_ dn) dn
        rw [card_subtype]
        exact (card_filter_le _ _).trans (Nat.card_divisors_le_self _)
    _ = _ := (sq _).symm

set_option maxHeartbeats 2000000 in
/-- The cost of one description. -/
theorem one_cost {n m d : ℕ} (m1 : 1 ≤ m) (mn : 2 * (m + 1) ≤ n) {p η L : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hL : 80 ≤ L)
    (c1 : 40 / η / Real.sqrt n ≤ 1) {K : Finset (Fin n)} (hK : #K ≤ m) {F : Fin n → Fin n → ℤ} (F1 : ∀ i j, |F i j| ≤ 1) (k₀ : Fin n) (f : Fin #K → Fin n) :
    ∑ c : Fin n → Fin n → Bool, (if (∀ k, #{i | c k i = true} = d) ∧ ∀ i, #{k | c k i = true} = d then ∏ k, wt p (c k) else 0) * Vl (η / 8) L K F k₀ f c ≤
      (((m * n) ^ m) ^ 2 : ℕ) * (((m * n) ^ m : ℕ) * n * (40 / η / Real.sqrt n) ^ (2 * n - m - 2) * (80 / L) ^ (n - 1 - m)) := by
  have n0 : 0 < n := by omega
  have L0 : 0 < L := by linarith
  have p0 : 0 ≤ p := by linarith
  have p3 : p ≤ 1 := by linarith
  have cC : #(Cc k₀ f) ≤ #K + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (by simp)))
  refine weigh (Cc k₀ f) (Sg (η / 8) K F k₀ f) (gg K F k₀) (om' (η / 8) L K F) (om'_nonneg n0 L0 K F) p0 p3 (by positivity)
    (fun c => (Sg_card (by omega) m1 (η / 8) hK F1 k₀ f c).2) fun c z hz e => ?_
  obtain ⟨⟨q, qn⟩, w⟩ := z
  haveI : NeZero q := ⟨qn⟩
  have dn := (Sg_card (by omega) m1 (η / 8) hK F1 k₀ f c).1
  obtain ⟨qd, Tp⟩ : q ≤ (m * n) ^ m ∧ 0 < T (η / 8) (Fw K F w) := by
    unfold Sg at hz
    split_ifs at hz with h
    · simp at hz
    obtain ⟨h1, h2⟩ := mem_sigma.1 hz
    have h1 := mem_subtype.1 h1
    exact ⟨(Nat.divisor_le h1).trans dn, (mem_fl.1 h2).2.2⟩
  have T1 := T_le_one n0 (show 0 ≤ η / 8 by positivity) (Fw K F w)
  have cR : Fintype.card {k // k ∉ Cc k₀ f} = n - #(Cc k₀ f) := by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have J := joint (R := {k // k ∉ Cc k₀ f}) n0 (by omega) (by omega) hη hη1 p1 p2 (Fw K F w) (∑ i, (if c k₀ i then Fw K F w i else 0)) d e
  have oe : om' (η / 8) L K F ⟨⟨q, qn⟩, w⟩ = (80 / (L * T (η / 8) (Fw K F w))) ^ (n - 1 - #K) := rfl
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = T (η / 8) (Fw K F w) := ⟨_, rfl⟩
  rw [← hτ] at J Tp T1 oe
  have o0 : 0 ≤ (80 / (L * τ)) ^ (n - 1 - #K) := by positivity
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = 40 / η / Real.sqrt n := ⟨_, rfl⟩
  have c00 : 0 ≤ c0 := by rw [hc0]; positivity
  rw [← hc0] at J c1 ⊢
  rw [oe]
  obtain ⟨M, hM⟩ : ∃ M, M = Fintype.card {k // k ∉ Cc k₀ f} := ⟨_, rfl⟩
  rw [← hM] at J
  have M1 : n - 1 - #K ≤ M := by omega
  have r1 : 80 / L ≤ 1 := by rw [div_le_one L0]; exact hL
  have r0 : 0 ≤ 80 / L := by positivity
  refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ q * n * c0 ^ (M + (n - 1)) * τ ^ M) o0).trans ?_
  · refine le_trans (le_of_eq ?_) J
    unfold gg
    congr!
  calc q * n * c0 ^ (M + (n - 1)) * τ ^ M * (80 / (L * τ)) ^ (n - 1 - #K) = q * n * c0 ^ (M + (n - 1)) * ((80 / L) ^ (n - 1 - #K) * τ ^ (M - (n - 1 - #K))) := by
        have e1 : τ ^ M = τ ^ (M - (n - 1 - #K)) * τ ^ (n - 1 - #K) := by rw [← pow_add]; congr 1; omega
        have e2 : τ ^ (n - 1 - #K) * (80 / (L * τ)) ^ (n - 1 - #K) = (80 / L) ^ (n - 1 - #K) := by rw [← mul_pow]; congr 1; field_simp
        rw [e1, ← e2]; ring
    _ ≤ ((m * n) ^ m : ℕ) * n * c0 ^ (2 * n - m - 2) * ((80 / L) ^ (n - 1 - m) * 1) := by
        gcongr ?_ * _ * ?_ * (?_ * ?_)
        · exact_mod_cast qd
        · exact pow_le_pow_of_le_one c00 c1 (by omega)
        · exact pow_le_pow_of_le_one r0 r1 (by omega)
        · exact pow_le_one₀ Tp.le T1
    _ = _ := by ring

/-- Every violating table is covered. -/
theorem covered {n a k m : ℕ} (n2 : 2 ≤ n) {p κ A B L : ℝ} (ha : (a : ℝ) = p * n) (kn : k ≤ n) (many : (k + 1) * (2 * n + 1) ^ m < 2 ^ k)
    (hκ : 0 < κ) (h1 : 15 / L ^ 4 ≤ κ / 2) (h2 : 10 * L ≤ Real.exp (κ * L / 2)) (h3 : 100 ≤ L) (h4 : 20 * L ^ 3 < ell n ^ 5) (hA : 0 < A) (hB : 0 < B)
    (hAB : ((⌈20 * A⌉₊ : ℕ) : ℝ) * L ^ 5 ≤ B) (hm : ((⌈20 * A⌉₊ : ℕ) : ℝ) + B ≤ m) (k₀ : Fin n) {X : Table n n} (hX : Viol κ A p a k X) :
    1 ≤ ∑ r ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n) × Fin n)).filter (fun r => #r.2.1 ≤ m), ∑ G : Fin n → Fin n → Fin 3, lawG G *
      ∑ f : Fin #r.2.1 → Fin n, Vl κ L r.2.1 (Fm r.1 r.2.1 r.2.2 G) k₀ f (SquaresLn.tr X) := by
  obtain ⟨reg, core, u, hu, cl, sp, q, hq0, t1, t2⟩ := hX
  have n0 : 0 < n := by omega
  have L0 : 0 < L := by linarith
  have q0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  obtain ⟨b, I, i1, i2⟩ := greedy_T (κ := κ) (L := L) (D := ell n ^ 5) (A := A) (B := B) hκ h1 h2 h3 h4 n0 (spread_mod sp) t1 hA t2 hB hAB
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ZMod q, w = fun i => (u i : ZMod q) - (u b : ZMod q) := ⟨_, rfl⟩
  rw [← hw] at i1 i2
  have wu : ∀ i, w i = ((u i - u b : ℤ) : ZMod q) := by intro i; rw [hw]; push_cast; rfl
  have wb : w b = 0 := by rw [hw]; simp
  let K := (I ∪ badpos I w).erase b
  have cK : #K ≤ m := by
    have h1 : #K ≤ #(I ∪ badpos I w) := card_erase_le
    have h2 : (#(I ∪ badpos I w) : ℝ) ≤ m := by linarith
    exact h1.trans (by exact_mod_cast h2)
  have bK : b ∉ K := notMem_erase _ _
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = T κ (fun i => (u i : ZMod q)) := ⟨_, rfl⟩
  rw [← hτ] at i2 t1 t2
  have τ0 : 0 < τ := (Real.exp_pos _).trans t2
  have suc := success (I := I) (K := K) bK (fun j hj h => mem_erase.2 ⟨h, mem_union_left _ hj⟩) wb (r := L * τ / 80) (by positivity) fun i hi ib => by
    have hi' : i ∉ I ∪ badpos I w := fun h => hi (mem_erase.2 ⟨ib, h⟩)
    rw [mem_union, not_or] at hi'
    have := good_hit hi'.1 hi'.2
    linarith
  have mem : (I, K, b) ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n) × Fin n)).filter (fun r => #r.2.1 ≤ m) := mem_filter.2 ⟨mem_univ _, cK⟩
  have pos : ∀ r : Finset (Fin n) × Finset (Fin n) × Fin n, 0 ≤ ∑ G : Fin n → Fin n → Fin 3, lawG G * ∑ f : Fin #r.2.1 → Fin n, Vl κ L r.2.1 (Fm r.1 r.2.1 r.2.2 G) k₀ f (SquaresLn.tr X) :=
    fun r => sum_nonneg fun G _ => mul_nonneg (lawG_nonneg G) (sum_nonneg fun f _ => Vl_nonneg n0 L0 _ _ _ _ _)
  refine le_trans ?_ (single_le_sum (f := fun r : Finset (Fin n) × Finset (Fin n) × Fin n => ∑ G : Fin n → Fin n → Fin 3, lawG G * ∑ f : Fin #r.2.1 → Fin n, Vl κ L r.2.1 (Fm r.1 r.2.1 r.2.2 G) k₀ f (SquaresLn.tr X)) (fun r _ => pos r) mem)
  have one : (L * τ / 80) ^ (n - 1 - #K) * (80 / (L * τ)) ^ (n - 1 - #K) = 1 := by rw [← mul_pow]; rw [show L * τ / 80 * (80 / (L * τ)) = 1 by field_simp, one_pow]
  rw [← one]
  refine (mul_le_mul_of_nonneg_right suc (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun G _ => ?_
  split_ifs with hG
  swap
  · rw [zero_mul]; exact mul_nonneg (lawG_nonneg G) (sum_nonneg fun f _ => Vl_nonneg n0 L0 _ _ _ _ _)
  refine mul_le_mul_of_nonneg_left ?_ (lawG_nonneg G)
  have many' : (k + 1) * (2 * n + 1) ^ #K < 2 ^ k := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) cK)) many
  obtain ⟨f, hf⟩ := nonsing n2 ha reg core hu kn cl K (Fm I K b G) (Fm_abs I K b G) b (by
    intro j _; simp only [Fm]; rw [ite_eq_right bK]; simp) (by
    intro i hi j _; simp only [Fm]; rw [ite_eq_left hi]) many' k₀
  refine le_trans ?_ (single_le_sum (f := fun f => Vl κ L K (Fm I K b G) k₀ f (SquaresLn.tr X)) (fun f _ => Vl_nonneg n0 L0 _ _ _ _ _) (mem_univ f))
  obtain ⟨ke, qd, fw⟩ := kernel_mem (q := q) reg hu K (Fm I K b G) b (by intro i; simp only [← wu]; exact hG i) k₀ f
  obtain ⟨w', hw'⟩ : ∃ w' : Fin #K → ZMod q, w' = fun l => ((u (rho K l) - u b : ℤ) : ZMod q) := ⟨_, rfl⟩
  rw [← hw'] at ke fw
  have Te : T κ (Fw K (Fm I K b G) w') = τ := by
    have : Fw K (Fm I K b G) w' = fun i => (u i : ZMod q) + (-(u b : ZMod q)) := by funext i; rw [fw]; push_cast; ring
    rw [this, T_translate, hτ]
  let z : Gs #K := ⟨⟨q, NeZero.ne q⟩, w'⟩
  have zS : z ∈ Sg κ K (Fm I K b G) k₀ f (SquaresLn.tr X) := by
    unfold Sg
    rw [ite_eq_right hf]
    refine mem_sigma.2 ⟨mem_subtype.2 (Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 qd, Int.natAbs_ne_zero.2 hf⟩), mem_fl.2 ⟨mem_univ _, ke, ?_⟩⟩
    show 0 < T κ (Fw K (Fm I K b G) w')
    rw [Te]; exact τ0
  unfold Vl
  rw [cut_Sg]
  refine le_trans ?_ (single_le_sum (f := fun z => if ∀ k ∉ Cc k₀ f, gg K (Fm I K b G) k₀ z (fun k => if k ∈ Cc k₀ f then SquaresLn.tr X k else fun _ => false) (SquaresLn.tr X k) then om' κ L K (Fm I K b G) z else 0)
    (fun z _ => by split_ifs; exacts [om'_nonneg n0 L0 _ _ z, le_rfl]) zS)
  rw [ite_eq_left]
  · refine le_of_eq ?_
    show _ = (80 / (L * T κ (Fw K (Fm I K b G) w'))) ^ (n - 1 - #K)
    rw [Te]
  intro k _
  unfold gg
  have k0 : k₀ ∈ Cc k₀ f := mem_insert_self _ _
  simp only [ite_eq_left k0]
  obtain ⟨t, ht⟩ : ∃ t : ZMod q, ∀ m, ∑ i, (if SquaresLn.tr X m i then Fw K (Fm I K b G) w' i else 0) = t := by
    obtain ⟨⟨c₀, h⟩, -⟩ := hu
    refine ⟨((c₀ - u b * a : ℤ) : ZMod q), fun m => ?_⟩
    have e : ∑ i, (u i - u b) * SquaresLn.bi (X i m) = c₀ - u b * a := by
      simp only [sub_mul, sum_sub_distrib, h m, ← mul_sum]
      rw [SquaresLn.col_int (d := a) reg m]
    rw [← e]; push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [fw]; show (if X i m then _ else _) = _
    unfold SquaresLn.bi; split_ifs <;> simp
  exact (ht k).trans (ht k₀).symm

/-- The weight of all violating tables. -/
theorem viol_pay {n a k m : ℕ} (m1 : 1 ≤ m) (mn : 2 * (m + 1) ≤ n) {p η A B L : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (p1 : η ≤ p) (p2 : p ≤ 1 - η)
    (c1 : 40 / η / Real.sqrt n ≤ 1) (ha : (a : ℝ) = p * n) (kn : k ≤ n) (many : (k + 1) * (2 * n + 1) ^ m < 2 ^ k)
    (h1 : 15 / L ^ 4 ≤ η / 8 / 2) (h2 : 10 * L ≤ Real.exp (η / 8 * L / 2)) (h3 : 100 ≤ L) (h4 : 20 * L ^ 3 < ell n ^ 5) (hA : 0 < A) (hB : 0 < B)
    (hAB : ((⌈20 * A⌉₊ : ℕ) : ℝ) * L ^ 5 ≤ B) (hm : ((⌈20 * A⌉₊ : ℕ) : ℝ) + B ≤ m) :
    pay (n := n) p a (fun c => Viol (η / 8) A p a k (SquaresLn.tr c)) ≤ (2 ^ n * (2 ^ n * n) : ℕ) * ((n ^ m : ℕ) *
      ((((m * n) ^ m) ^ 2 : ℕ) * (((m * n) ^ m : ℕ) * n * (40 / η / Real.sqrt n) ^ (2 * n - m - 2) * (80 / L) ^ (n - 1 - m)))) := by
  have n0 : 0 < n := by omega
  have L0 : 0 < L := by linarith
  have p0 : 0 ≤ p := by linarith
  have p3 : p ≤ 1 := by linarith
  let k₀ : Fin n := ⟨0, n0⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (((m * n) ^ m) ^ 2 : ℕ) * (((m * n) ^ m : ℕ) * n * (40 / η / Real.sqrt n) ^ (2 * n - m - 2) * (80 / L) ^ (n - 1 - m)) := ⟨_, rfl⟩
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  rw [← hβ]
  let W : (Fin n → Fin n → Bool) → ℝ := fun c => if (∀ k, #{i | c k i = true} = a) ∧ ∀ i, #{k | c k i = true} = a then ∏ k, wt p (c k) else 0
  have W0 : ∀ c, 0 ≤ W c := fun c => by simp only [W]; split_ifs; exacts [prod_nonneg fun k _ => wt_nonneg p0 p3 _, le_rfl]
  let Idx := (univ : Finset (Finset (Fin n) × Finset (Fin n) × Fin n)).filter (fun r => #r.2.1 ≤ m)
  have pos : ∀ c, 0 ≤ ∑ r ∈ Idx, ∑ G : Fin n → Fin n → Fin 3, lawG G * ∑ f : Fin #r.2.1 → Fin n, Vl (η / 8) L r.2.1 (Fm r.1 r.2.1 r.2.2 G) k₀ f c :=
    fun c => sum_nonneg fun r _ => sum_nonneg fun G _ => mul_nonneg (lawG_nonneg G) (sum_nonneg fun f _ => Vl_nonneg n0 L0 _ _ _ _ _)
  calc _ ≤ ∑ c, W c * ∑ r ∈ Idx, ∑ G : Fin n → Fin n → Fin 3, lawG G * ∑ f : Fin #r.2.1 → Fin n, Vl (η / 8) L r.2.1 (Fm r.1 r.2.1 r.2.2 G) k₀ f c := by
        unfold pay
        refine sum_le_sum fun c _ => ?_
        split_ifs with h
        · have hc := covered (by omega) ha kn many (by positivity) h1 h2 h3 h4 hA hB hAB hm k₀ h.2.2
          have : W c = ∏ k, wt p (c k) := ite_eq_left ⟨h.1, h.2.1⟩
          rw [← this]
          exact le_mul_of_one_le_right (W0 c) hc
        · exact mul_nonneg (W0 c) (pos c)
    _ = ∑ r ∈ Idx, ∑ G : Fin n → Fin n → Fin 3, lawG G * ∑ f : Fin #r.2.1 → Fin n, ∑ c, W c * Vl (η / 8) L r.2.1 (Fm r.1 r.2.1 r.2.2 G) k₀ f c := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun G _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun f _ => sum_congr rfl fun c _ => by ring
    _ ≤ ∑ r ∈ Idx, ∑ G : Fin n → Fin n → Fin 3, lawG G * ((n ^ m : ℕ) * β) := by
        refine sum_le_sum fun r hr => sum_le_sum fun G _ => mul_le_mul_of_nonneg_left ?_ (lawG_nonneg G)
        have hK : #r.2.1 ≤ m := (mem_filter.1 hr).2
        calc _ ≤ ∑ _f : Fin #r.2.1 → Fin n, β := sum_le_sum fun f _ => hβ ▸ one_cost m1 mn hη hη1 p1 p2 (by linarith) c1 hK (Fm_abs _ _ _ G) k₀ f
          _ = (n ^ #r.2.1 : ℕ) * β := by simp
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ β0
              exact_mod_cast Nat.pow_le_pow_right n0 hK
    _ = #Idx * ((n ^ m : ℕ) * β) := by simp only [← sum_mul, lawG_sum, one_mul, sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : #Idx ≤ 2 ^ n * (2 ^ n * n) := (card_filter_le _ _).trans (le_of_eq (by simp [Fintype.card_prod, Fintype.card_finset]))
        exact_mod_cast this

end SquaresSh
