module

public import Review.SymmBiasProof.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Lemma E: attaining the available rank -/

noncomputable section
namespace FiniteMath.SymmBias
open Finset Module Matrix
open scoped Classical

variable {κ K : Type} [Fintype κ] [Field K]

/-- A column outside the column space, from the nullity. -/
theorem escape {n : ℕ} {w : Fin n → κ → ℝ} (h0 : ∀ i x, 0 ≤ w i x)
    (h1 : ∀ i, ∑ x, w i x = 1) (val : Fin n → κ → K) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hq : ∀ i z, ∑ x, w i x * ind (val i x = z) ≤ q) (N : Matrix (Fin n) (Fin n) K) :
    ∑ c, wt w c * ind ((fun i => val i (c i)) ∈ Submodule.span K (Set.range N.col)) ≤
      q^(n - N.rank) := by
  have := subspace_le h0 h1 val q0 q1 hq (Submodule.span K (Set.range N.col))
  rwa [Fintype.card_fin, finrank_span_range_col] at this

/-- The laws and the atoms of the entries met when the vertex `n` is added. -/
structure Col (w : ℕ → ℕ → κ → ℝ) (val : ℕ → ℕ → κ → K) (q : ℝ) (n : ℕ) : Prop where
  pos : ∀ i, i ≤ n → ∀ x, 0 ≤ w i n x
  sum : ∀ i, i ≤ n → ∑ x, w i n x = 1
  atom : ∀ i, i < n → ∀ z, ∑ x, w i n x * ind (val i n x = z) ≤ q

variable {w : ℕ → ℕ → κ → ℝ} {val : ℕ → ℕ → κ → K} {q : ℝ} {n : ℕ}

theorem stepEx_ge (h : Col w val q n) (f : Matrix (Fin (n+1)) (Fin (n+1)) K → ℝ)
    (N : Matrix (Fin n) (Fin n) K) (g : (Fin n → κ) → ℝ)
    (hg : ∀ c δ, g c ≤ f (adj N (fun i => val i n (c i)) δ)) :
    ∑ c, wt (fun i : Fin n => w i n) c * g c ≤ stepEx w val n f N := by
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg (w := fun i : Fin n => w i n) (fun i x => h.pos i i.2.le x) c)
  calc g c = ∑ x, w n n x * g c := by rw [← sum_mul, h.sum n le_rfl, one_mul]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg c _) (h.pos n le_rfl x)

theorem stepEx_le (h : Col w val q n) (f : Matrix (Fin (n+1)) (Fin (n+1)) K → ℝ)
    (N : Matrix (Fin n) (Fin n) K) (g : (Fin n → κ) → ℝ)
    (hg : ∀ c δ, f (adj N (fun i => val i n (c i)) δ) ≤ g c) :
    stepEx w val n f N ≤ ∑ c, wt (fun i : Fin n => w i n) c * g c := by
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg (w := fun i : Fin n => w i n) (fun i x => h.pos i i.2.le x) c)
  calc _ ≤ ∑ x, w n n x * g c :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg c _) (h.pos n le_rfl x)
    _ = g c := by rw [← sum_mul, h.sum n le_rfl, one_mul]

theorem escape_col (h : Col w val q n) (q0 : 0 ≤ q) (q1 : q ≤ 1) (N : Matrix (Fin n) (Fin n) K) :
    ∑ c, wt (fun i : Fin n => w i n) c *
      ind ((fun i : Fin n => val i n (c i)) ∈ Submodule.span K (Set.range N.col)) ≤ q^(n - N.rank) :=
  escape (w := fun i : Fin n => w i n) (fun i x => h.pos i i.2.le x) (fun i => h.sum i i.2.le)
    (fun i : Fin n => val i n) q0 q1 (fun i z => h.atom i i.2 z) N

theorem col_one (h : Col w val q n) : ∑ c : Fin n → κ, wt (fun i : Fin n => w i n) c = 1 :=
  wt_sum fun i => h.sum i i.2.le

theorem ind_not (P : Prop) : ind (¬ P) = 1 - ind P := by
  by_cases h : P <;> simp [ind, h]

/-- The rank grows by two with probability at least `1 - q^nullity`. -/
theorem step_two (h : Col w val q n) (q0 : 0 ≤ q) (q1 : q ≤ 1) {N : Matrix (Fin n) (Fin n) K}
    (hN : ∀ i j, N i j = N j i) :
    1 - q^(n - N.rank) ≤ stepEx w val n (fun A => ind (A.rank = N.rank + 2)) N := by
  refine le_trans ?_ (stepEx_ge h _ N
    (fun c => ind (¬ (fun i : Fin n => val i n (c i)) ∈ Submodule.span K (Set.range N.col)))
    fun c δ => ind_mono fun hc => rank_adj_out hN _ δ hc)
  simp only [ind_not, mul_sub, mul_one, sum_sub_distrib]
  rw [col_one h]
  linarith [escape_col h q0 q1 N]

/-- Part 1 for the model on natural indices. -/
theorem grow (m r d : ℕ) (hd : r + d = m) (q0 : 0 ≤ q) (q1 : q ≤ 1) : ∀ a : ℕ, a ≤ d →
    (∀ i j, i < m+a → j < m+a → ∀ x, 0 ≤ w i j x) →
    (∀ i j, i < m+a → j < m+a → ∑ x, w i j x = 1) →
    (∀ i j, i < j → m ≤ j → j < m+a → ∀ z, ∑ x, w i j x * ind (val i j x = z) ≤ q) →
    (∀ ω, (mat val m ω).rank = r) →
    ∏ j ∈ range a, (1 - q^(d-j)) ≤ ex w (m+a) fun ω => ind ((mat val (m+a) ω).rank = r + 2*a) := by
  intro a
  induction a with
  | zero =>
    intro _ _ h1 _ hr
    rw [range_zero, prod_empty]
    have : (fun ω : Fin (m+0) → Fin (m+0) → κ => ind ((mat val (m+0) ω).rank = r + 2*0)) =
        fun _ => 1 := funext fun ω => ind_true (hr ω)
    rw [this, ex_const h1]
  | succ a ih =>
    intro ha h0 h1 hq hr
    have ih' := ih (by omega) (fun i j hi hj => h0 i j (by omega) (by omega))
      (fun i j hi hj => h1 i j (by omega) (by omega)) (fun i j hi hj hj' => hq i j hi hj (by omega)) hr
    have hcol : Col w val q (m+a) := ⟨fun i hi => h0 i _ (by omega) (by omega),
      fun i hi => h1 i _ (by omega) (by omega), fun i hi => hq i _ hi (by omega) (by omega)⟩
    have hs := ex_succ val (n := m+a) h1 (fun A => ind (A.rank = r + 2*(a+1)))
    refine le_trans ?_ (le_of_eq hs.symm)
    rw [prod_range_succ, mul_comm]
    have p0 : 0 ≤ 1 - q^(d-a) := sub_nonneg.2 (pow_le_one₀ q0 q1)
    refine (mul_le_mul_of_nonneg_left ih' p0).trans ?_
    rw [← ex_mul]
    refine ex_nonneg_mono (fun i j hi hj => h0 i j (by omega) (by omega)) fun ω => ?_
    by_cases hω : (mat val (m+a) ω).rank = r + 2*a
    · rw [ind_true hω, mul_one]
      have := step_two hcol q0 q1 (mat_symm val (m+a) ω)
      rw [hω] at this
      have e : m + a - (r + 2*a) = d - a := by omega
      rwa [e] at this
    · rw [ind_false hω, mul_zero]
      refine le_trans (le_of_eq ?_) (stepEx_ge hcol _ _ (fun _ => 0) fun _ _ => ind_nonneg _)
      simp

/-- The nullity. -/
def nul {n : ℕ} (N : Matrix (Fin n) (Fin n) K) : ℕ := n - N.rank

theorem rank_add_nul (N : Matrix (Fin n) (Fin n) K) : N.rank + nul N = n :=
  Nat.add_sub_cancel' (by simpa using N.rank_le_width)

theorem nul_adj_le (N : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (δ : K) :
    nul (adj N c δ) ≤ nul N + 1 := by
  have := rank_le_adj N c δ
  have := rank_add_nul N
  unfold nul at *; omega

theorem nul_adj_out {N : Matrix (Fin n) (Fin n) K} (hN : ∀ i j, N i j = N j i) (c : Fin n → K)
    (δ : K) (hc : c ∉ Submodule.span K (Set.range N.col)) : nul (adj N c δ) + 1 = nul N := by
  have := rank_adj_out hN c δ hc
  have := rank_add_nul N
  have := rank_add_nul (adj N c δ)
  omega

/-- One step of the moment bound. -/
theorem moment_step (h : Col w val q n) (q0 : 0 ≤ q) (q1 : q ≤ 1) {D : ℕ} (hD : q^D ≤ 1/6)
    {N : Matrix (Fin n) (Fin n) K} (hN : ∀ i j, N i j = N j i) :
    stepEx w val n (fun A => (2:ℝ)^nul A) N ≤ 3/4*2^nul N + 2^D := by
  by_cases hd : nul N < D
  · refine (stepEx_le h _ N (fun _ => 2^D) fun c δ => ?_).trans ?_
    · exact pow_le_pow_right₀ one_le_two ((nul_adj_le N _ δ).trans hd)
    · rw [← sum_mul, col_one h, one_mul]
      have : (0:ℝ) ≤ 3/4*2^nul N := by positivity
      linarith
  · have hd' : q^nul N ≤ 1/6 := (pow_le_pow_of_le_one q0 q1 (not_lt.1 hd)).trans hD
    refine (stepEx_le h _ N (fun c => 2^nul N * (1/2) + 2^nul N * (3/2) *
      ind ((fun i : Fin n => val i n (c i)) ∈ Submodule.span K (Set.range N.col))) fun c δ => ?_).trans ?_
    · by_cases hc : (fun i : Fin n => val i n (c i)) ∈ Submodule.span K (Set.range N.col)
      · rw [ind_true hc]
        calc (2:ℝ)^nul (adj N _ δ) ≤ 2^(nul N+1) := pow_le_pow_right₀ one_le_two (nul_adj_le N _ δ)
          _ = _ := by ring
      · rw [ind_false hc, mul_zero, add_zero]
        rw [← nul_adj_out hN _ δ hc]
        rw [pow_succ]; linarith
    · simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, col_one h, one_mul]
      have e := escape_col h q0 q1 N
      have : ∑ c, wt (fun i : Fin n => w i n) c * (2^nul N * (3/2) *
          ind ((fun i : Fin n => val i n (c i)) ∈ Submodule.span K (Set.range N.col))) =
          2^nul N * (3/2) * ∑ c, wt (fun i : Fin n => w i n) c *
            ind ((fun i : Fin n => val i n (c i)) ∈ Submodule.span K (Set.range N.col)) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [this]
      have p : (0:ℝ) < 2^nul N := by positivity
      have pD : (0:ℝ) < 2^D := by positivity
      have := mul_le_mul_of_nonneg_left (e.trans hd') (by positivity : (0:ℝ) ≤ 2^nul N * (3/2))
      nlinarith

theorem moment (q0 : 0 ≤ q) (q1 : q ≤ 1) {D : ℕ} (hD : q^D ≤ 1/6) : ∀ n : ℕ,
    (∀ i j, i < n → j < n → ∀ x, 0 ≤ w i j x) →
    (∀ i j, i < n → j < n → ∑ x, w i j x = 1) → (∀ j, j < n → Col w val q j) →
    ex w n (fun ω => (2:ℝ)^nul (mat val n ω)) ≤ 4*2^D := by
  intro n
  induction n with
  | zero =>
    intro _ h1 _
    have : (fun ω : Fin 0 → Fin 0 → κ => (2:ℝ)^nul (mat val 0 ω)) = fun _ => 1 :=
      funext fun ω => by simp [nul]
    rw [this, ex_const h1]
    have : (1:ℝ) ≤ 2^D := one_le_pow₀ one_le_two
    linarith
  | succ n ih =>
    intro h0 h1 hc
    have ih' := ih (fun i j hi hj => h0 i j (by omega) (by omega))
      (fun i j hi hj => h1 i j (by omega) (by omega)) (fun j hj => hc j (by omega))
    rw [ex_succ val h1 (fun A => (2:ℝ)^nul A)]
    calc _ ≤ ex w n (fun ω => 3/4*2^nul (mat val n ω) + 2^D) :=
          ex_nonneg_mono (fun i j hi hj => h0 i j (by omega) (by omega)) fun ω =>
            moment_step (hc n (by omega)) q0 q1 hD (mat_symm val n ω)
      _ = 3/4*ex w n (fun ω => 2^nul (mat val n ω)) + 2^D := by
          rw [ex_add, ex_mul, ex_const fun i j hi hj => h1 i j (by omega) (by omega)]
      _ ≤ _ := by linarith

/-- Reserve the last steps: at each one the nullity drops, or stays at zero. -/
theorem reserve_step (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (h0 : ∀ i j, i < n+1 → j < n+1 → ∀ x, 0 ≤ w i j x)
    (h1 : ∀ i j, i < n+1 → j < n+1 → ∑ x, w i j x = 1) (hc : Col w val q n)
    (stay : ∀ ω, IsUnit (mat val n ω) →
      (1-q)^2 ≤ stepEx w val n (fun A => ind (nul A ≤ 0)) (mat val n ω)) (j : ℕ) :
    (1-q)^2 * ex w n (fun ω => ind (nul (mat val n ω) ≤ j+1)) ≤
      ex w (n+1) (fun ω => ind (nul (mat val (n+1) ω) ≤ j)) := by
  rw [ex_succ val h1 (fun A => ind (nul A ≤ j)), ← ex_mul]
  refine ex_nonneg_mono (fun i j hi hj => h0 i j (by omega) (by omega)) fun ω => ?_
  have hz : 0 ≤ stepEx w val n (fun A => ind (nul A ≤ j)) (mat val n ω) :=
    le_trans (le_of_eq (by simp)) (stepEx_ge hc _ _ (fun _ => 0) fun _ _ => ind_nonneg _)
  by_cases hω : nul (mat val n ω) ≤ j+1
  · rw [ind_true hω, mul_one]
    by_cases hz' : nul (mat val n ω) = 0
    · have hu : IsUnit (mat val n ω) := isUnit_iff_rank.2 (by have := rank_add_nul (mat val n ω); omega)
      refine (stay ω hu).trans ?_
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
        (wt_nonneg (w := fun i : Fin n => w i n) (fun i x => hc.pos i i.2.le x) c)
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (ind_mono fun h => h.trans (Nat.zero_le _)) (hc.pos n le_rfl x)
    · have e := step_two hc q0 q1 (mat_symm val n ω)
      have e2 : q^(n - (mat val n ω).rank) ≤ q :=
        pow_le_of_le_one q0 q1 hz'
      have e3 : (1-q)^2 ≤ 1-q := by nlinarith
      refine (e3.trans (by linarith)).trans (e.trans ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
        (wt_nonneg (w := fun i : Fin n => w i n) (fun i x => hc.pos i i.2.le x) c)
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ind_mono fun h => ?_) (hc.pos n le_rfl x)
      have := rank_add_nul (mat val n ω)
      unfold nul at *; omega
  · rw [ind_false hω, mul_zero]; exact hz

/-- The second part for the model on natural indices, from a start at order `k`. -/
theorem nonsingular (q0 : 0 ≤ q) (q1 : q < 1) {D : ℕ} (hD : q^D ≤ 1/6) (k n : ℕ) (hkn : k ≤ n)
    (h0 : ∀ i j, i < n → j < n → ∀ x, 0 ≤ w i j x)
    (h1 : ∀ i j, i < n → j < n → ∑ x, w i j x = 1) (hc : ∀ j, j < n → Col w val q j)
    (stay : ∀ l, k ≤ l → l < n → ∀ ω, IsUnit (mat val l ω) →
      (1-q)^2 ≤ stepEx w val l (fun A => ind (nul A ≤ 0)) (mat val l ω))
    (start : 1-q ≤ ex w k (fun ω => ind (nul (mat val k ω) ≤ 0))) :
    (1-q)^(2*(D+3)+1) / 2 ≤ ex w n (fun ω => ind (nul (mat val n ω) ≤ 0)) := by
  have p0 : 0 < 1-q := by linarith
  have p1 : 1-q ≤ 1 := by linarith
  have back : ∀ i j l : ℕ, k ≤ l → l + i = n →
      (1-q)^(2*i) * ex w l (fun ω => ind (nul (mat val l ω) ≤ j+i)) ≤
        ex w n (fun ω => ind (nul (mat val n ω) ≤ j)) := by
    intro i
    induction i with
    | zero => intro j l _ e; obtain rfl : l = n := by omega
              simp
    | succ i ih =>
      intro j l hl e
      have s := reserve_step q0 q1.le (fun a b ha hb => h0 a b (by omega) (by omega))
        (fun a b ha hb => h1 a b (by omega) (by omega)) (hc l (by omega)) (stay l hl (by omega)) (j+i)
      refine le_trans ?_ (ih j (l+1) (by omega) (by omega))
      rw [show 2*(i+1) = 2*i+2 by ring, pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by rwa [add_assoc] at s) (by positivity)
  by_cases hbig : k + (D+3) ≤ n
  · have b := back (D+3) 0 (n-(D+3)) (by omega) (by omega)
    rw [zero_add] at b
    have m := moment (val := val) q0 q1.le hD (n-(D+3)) (fun a b ha hb => h0 a b (by omega) (by omega))
      (fun a b ha hb => h1 a b (by omega) (by omega)) (fun j hj => hc j (by omega))
    have g : (1/2:ℝ) ≤ ex w (n-(D+3)) (fun ω => ind (nul (mat val (n-(D+3)) ω) ≤ D+3)) := by
      have c1 := ex_const (n := n-(D+3)) (w := w) (fun a b ha hb => h1 a b (by omega) (by omega)) 1
      have c2 : ex w (n-(D+3)) (fun _ => 1) ≤ ex w (n-(D+3)) (fun ω =>
          ind (nul (mat val (n-(D+3)) ω) ≤ D+3) + 1/(16*2^D) * 2^nul (mat val (n-(D+3)) ω)) := by
        refine ex_nonneg_mono (fun a b ha hb => h0 a b (by omega) (by omega)) fun ω => ?_
        by_cases hω : nul (mat val (n-(D+3)) ω) ≤ D+3
        · rw [ind_true hω]
          have : (0:ℝ) ≤ 1/(16*2^D) * 2^nul (mat val (n-(D+3)) ω) := by positivity
          linarith
        · rw [ind_false hω, zero_add, one_div, ← div_eq_inv_mul, one_le_div (by positivity)]
          calc (16:ℝ)*2^D = 2^(D+4) := by rw [pow_add]; norm_num; ring
            _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
      rw [c1, ex_add, ex_mul] at c2
      have : 1/(16*(2:ℝ)^D) * (4*2^D) = 1/4 := by field_simp; norm_num
      have := mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ 1/(16*2^D))
      linarith
    refine le_trans ?_ b
    have e1 : (1-q)^(2*(D+3)+1) ≤ (1-q)^(2*(D+3)) := pow_le_pow_of_le_one p0.le p1 (by omega)
    have : 0 < (1-q)^(2*(D+3)) := by positivity
    nlinarith
  · obtain ⟨i, hi⟩ : ∃ i, k + i = n := ⟨n-k, by omega⟩
    have b := back i 0 k le_rfl hi
    rw [zero_add] at b
    refine le_trans ?_ b
    have s : 1-q ≤ ex w k (fun ω => ind (nul (mat val k ω) ≤ i)) :=
      start.trans (ex_nonneg_mono (fun a b ha hb => h0 a b (by omega) (by omega))
        fun ω => ind_mono fun h => h.trans (Nat.zero_le _))
    have e1 : (1-q)^(2*(D+3)+1) ≤ (1-q)^(2*i+1) := pow_le_pow_of_le_one p0.le p1 (by omega)
    have e2 := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ (1-q)^(2*i))
    rw [← pow_succ] at e2
    have : 0 < (1-q)^(2*(D+3)+1) := by positivity
    linarith

end FiniteMath.SymmBias
