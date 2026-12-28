module

public import Review.LawMoreProof.Examples

@[expose] public section

/-! Sign matrices with a prescribed count of positive entries. -/

noncomputable section
namespace FiniteMath.LawExamples
open Finset Filter Matrix
open scoped Classical Topology

variable {k n : ℕ} {p : ℝ}

def prescribed (N : ℕ) (E : Matrix (Fin n) (Fin n) ℂ → Prop) : ℝ :=
  (#{X : Matrix (Fin n) (Fin n) Bool | #{c : Fin n × Fin n | X c.1 c.2 = true} = N ∧ E (X.map sign)} : ℝ) /
    #{X : Matrix (Fin n) (Fin n) Bool | #{c : Fin n × Fin n | X c.1 c.2 = true} = N}

/-- The two counts. -/
def pair (n N : ℕ) (b : Bool) : ℕ := if b then N else n ^ 2 - N

theorem count_true (X : Matrix (Fin n) (Fin n) Bool) :
    LawHistogram.count X true = #{c : Fin n × Fin n | X c.1 c.2 = true} := by
  unfold LawHistogram.count
  congr!

theorem counts_iff {N : ℕ} (hN : N ≤ n ^ 2) (X : Matrix (Fin n) (Fin n) Bool) :
    (∀ x, LawHistogram.count X x = pair n N x) ↔ #{c : Fin n × Fin n | X c.1 c.2 = true} = N := by
  have h : LawHistogram.count X true + LawHistogram.count X false = n ^ 2 := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n))) (fun c => X c.1 c.2 = true)
    simp only [Bool.not_eq_true] at h1
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at h1
    rw [count_true, ← h1]
    congr 1
    unfold LawHistogram.count
    congr!
  constructor
  · intro h1
    exact (count_true X).symm.trans (h1 true)
  · intro h1
    have h2 : LawHistogram.count X true = N := (count_true X).trans h1
    rintro (_ | _)
    · change _ = n ^ 2 - N
      omega
    · exact h2

theorem prescribed_eq {N : ℕ} (hN : N ≤ n ^ 2) (E : Matrix (Fin n) (Fin n) ℂ → Prop) :
    prescribed N E = LawHistogram.prescribed (pair n N) (fun X : Matrix (Fin n) (Fin n) Bool => E (X.map sign)) := by
  unfold prescribed LawHistogram.prescribed
  simp only [counts_iff hN]

/-- The filter of large `n`, uniformly in the counts near `n²p`. -/
def near (p B : ℝ) : Filter (ℕ × ℕ) := (atTop ×ˢ ⊤) ⊓ 𝓟 {c | |(c.2 : ℝ) - (c.1 : ℝ) ^ 2 * p| ≤ B}

theorem eventually_near {B : ℝ} {P : ℕ × ℕ → Prop} :
    (∀ᶠ c in near p B, P c) ↔ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, |(N : ℝ) - (n : ℝ) ^ 2 * p| ≤ B → P (n, N) := by
  rw [near, eventually_inf_principal, eventually_prod_iff]
  constructor
  · rintro ⟨Q, hQ, R, hR, h⟩
    rw [eventually_top] at hR
    filter_upwards [hQ] with n hn N hN using h hn (hR N) hN
  · intro h
    exact ⟨fun n => ∀ N : ℕ, |(N : ℝ) - (n : ℝ) ^ 2 * p| ≤ B → P (n, N), h, fun _ => True,
      Eventually.of_forall fun _ => trivial, fun {n} hn {N} _ hN => hn N hN⟩

theorem near_fst (p B : ℝ) : Tendsto Prod.fst (near p B) atTop := tendsto_fst.mono_left inf_le_left

theorem allowed (hp' : p < 1) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, |(N : ℝ) - (n : ℝ) ^ 2 * p| ≤ B →
      N ≤ n ^ 2 ∧ LawHistogram.Near (two p) B n (pair n N) ∧
        ∀ x, |LawHistogram.dev (two p) n (pair n N) x| ≤ B / n := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 - p)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_mul_const (sub_pos.2 hp')
  filter_upwards [h1.eventually (eventually_ge_atTop B), eventually_ge_atTop 1] with n hn hn1 N hN
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hB : 0 ≤ B := (abs_nonneg _).trans hN
  have hle : N ≤ n ^ 2 := by
    have : (N : ℝ) ≤ (n : ℝ) ^ 2 := by linarith [(abs_le.1 hN).2]
    exact_mod_cast this
  have hd (x : Bool) : |LawHistogram.dev (two p) n (pair n N) x| ≤ B / n := by
    unfold LawHistogram.dev
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hn0)]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hn0)
    cases x
    · have e : ((pair n N false : ℕ) : ℝ) - (n : ℝ) ^ 2 * two p false = -((N : ℝ) - (n : ℝ) ^ 2 * p) := by
        simp only [pair, two, Bool.false_eq_true, ite_false]
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [e, abs_neg]
      exact hN
    · exact hN
  refine ⟨hle, ⟨?_, fun x => (hd x).trans (div_le_self hB hn0)⟩, hd⟩
  simp only [Fintype.sum_bool, pair, ite_true, Bool.false_eq_true, ite_false]
  omega

/-- The factor of the histogram formula at deviations that tend to zero. -/
theorem factor_limit (hp : 0 < p) (hp' : p < 1) (k : ℕ) (B : ℝ) :
    Tendsto (fun c : ℕ × ℕ => LawHistogram.factor (two p) (LawHistogram.dev (two p) c.1 (pair c.1 c.2))
      (fun x => (k + 1) * (LawHistogram.common (two p) k x - two p x))) (near p B) (𝓝 (factor p k)) := by
  have hz : Tendsto (fun c : ℕ × ℕ => LawHistogram.dev (two p) c.1 (pair c.1 c.2)) (near p B) (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro x
    have h0 : Tendsto (fun c : ℕ × ℕ => B / (c.1 : ℝ)) (near p B) (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (near_fst p B)
    refine squeeze_zero_norm' ?_ h0
    rw [eventually_near]
    filter_upwards [allowed hp' B] with n hn N hN
    exact (hn N hN).2.2 x
  have hc : Continuous fun z : Bool → ℝ => LawHistogram.factor (two p) z
      (fun x => (k + 1) * (LawHistogram.common (two p) k x - two p x)) := by
    unfold LawHistogram.factor LawHistogram.normSq
    fun_prop
  have h := (hc.tendsto 0).comp hz
  refine (h.congr fun _ => rfl).trans_eq ?_
  congr 1
  have hA := (agree_pos hp hp' k).ne'
  have hq : 1 - p ≠ 0 := (sub_pos.2 hp').ne'
  have hp0 := hp.ne'
  have hsum : ∑ y, two p y ^ (k + 1) = agree p k := two_coll p k
  unfold LawHistogram.factor LawHistogram.normSq LawHistogram.common factor
  rw [hsum]
  simp only [Fintype.sum_bool, two, ite_true, Bool.false_eq_true, ite_false, Pi.zero_apply]
  congr 1
  have e : (1 - p) ^ (k + 1) / agree p k = 1 - p ^ (k + 1) / agree p k := by
    rw [eq_sub_iff_add_eq, ← add_div, add_comm]
    exact div_self hA
  rw [e]
  field_simp
  ring

theorem prescribed_ratio (hp : 0 < p) (hp' : p < 1) (h : p ≠ 1 / 2) (hk : 0 < k) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, |(N : ℝ) - (n : ℝ) ^ 2 * p| ≤ B →
      |prescribed (n := n) N (atLeast k) / prob (n := n) sign (two p) (atLeast k) - factor p k| < ε ∧
      |prescribed (n := n) N (exactly k) / prob (n := n) sign (two p) (exactly k) - factor p k| < ε := by
  have hw := two_pos hp hp'
  let L (c : ℕ × ℕ) : ℝ := LawHistogram.leading sign (two p) k c.1 (LawHistogram.dev (two p) c.1 (pair c.1 c.2))
  have hL : ∀ᶠ c in near p B, L c / (((c.1.choose (k + 1) : ℕ) : ℝ) * agree p k ^ c.1) =
      2 * LawHistogram.factor (two p) (LawHistogram.dev (two p) c.1 (pair c.1 c.2))
        (fun x => (k + 1) * (LawHistogram.common (two p) k x - two p x)) := by
    have hcount : Set.ncard {t | LawHistogram.lawMultiplier sign (two p) t} = 1 :=
      count_one sign_injective hw (sign_symmetries hp h)
    have hsum : ∑ x, two p x ^ (k + 1) = agree p k := two_coll p k
    have hz : LawHistogram.zeroMass sign (two p) = 0 := sign_zmass _
    filter_upwards [(near_fst p B).eventually (eventually_gt_atTop k)] with c hc
    have h0 : (0 : ℝ) < c.1.choose (k + 1) := by exact_mod_cast Nat.choose_pos hc
    have hA := agree_pos hp hp' k
    have hck : c.1 * k ≠ 0 := Nat.mul_ne_zero (by omega) hk.ne'
    simp only [L, LawHistogram.leading]
    rw [hcount, hsum, hz, zero_pow hck, mul_zero, zero_mul, zero_add, Nat.cast_one, one_pow]
    field_simp
  have hL2 := ((factor_limit hp hp' k B).const_mul 2).congr' (hL.mono fun _ h => h.symm)
  have key {P : ℕ × ℕ → ℝ} {T : ℕ → ℝ}
      (hP : ∀ e : ℝ, 0 < e → ∀ᶠ c in near p B, 0 < L c ∧ |P c - L c| ≤ e * L c)
      (hT : Tendsto (fun n : ℕ => T n / ((n.choose (k + 1) : ℝ) * agree p k ^ n)) atTop (𝓝 2)) :
      ∀ᶠ c in near p B, |P c / T c.1 - factor p k| < ε := by
    have h1 : Tendsto (fun c => P c / L c) (near p B) (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro e he
      filter_upwards [hP (e / 2) (half_pos he)] with c hc
      rw [Real.dist_eq, div_sub_one hc.1.ne', abs_div, abs_of_pos hc.1, div_lt_iff₀ hc.1]
      exact hc.2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hc.1)
    have h2 := (h1.mul hL2).div (hT.comp (near_fst p B)) two_ne_zero
    rw [one_mul, mul_div_cancel_left₀ _ two_ne_zero] at h2
    have h3 := (Metric.tendsto_nhds.1 h2) ε hε
    filter_upwards [h3, hP 1 one_pos, (near_fst p B).eventually (eventually_gt_atTop k)] with c hc hc1 hck
    have h0 : (0 : ℝ) < c.1.choose (k + 1) := by exact_mod_cast Nat.choose_pos hck
    have hA := agree_pos hp hp' k
    have e : P c / L c * (L c / (((c.1.choose (k + 1) : ℕ) : ℝ) * agree p k ^ c.1)) /
        (T c.1 / (((c.1.choose (k + 1) : ℕ) : ℝ) * agree p k ^ c.1)) = P c / T c.1 := by
      have := hc1.1.ne'
      field_simp
    rw [Real.dist_eq] at hc
    simp only [Pi.div_apply, Function.comp_apply] at hc
    rwa [e] at hc
  have hasym := sign_asymptotics hp hp' h hk
  have hmain (e : ℝ) (he : 0 < e) := LawHistogram.leading_asymptotics (k := k) sign_injective hw (two_sum p)
    (two_ne h) hk B he
  have r1 := key (P := fun c => prescribed (n := c.1) c.2 (atLeast k)) (fun e he => by
    rw [eventually_near]
    filter_upwards [hmain e he, allowed hp' B] with n h1 h2 N hN
    obtain ⟨h3, h4, -⟩ := h2 N hN
    obtain ⟨h5, h6, -⟩ := h1 _ h4
    exact ⟨h5, by rw [prescribed_eq h3]; exact h6⟩) hasym.1
  have r2 := key (P := fun c => prescribed (n := c.1) c.2 (exactly k)) (fun e he => by
    rw [eventually_near]
    filter_upwards [hmain e he, allowed hp' B] with n h1 h2 N hN
    obtain ⟨h3, h4, -⟩ := h2 N hN
    obtain ⟨h5, -, h6⟩ := h1 _ h4
    exact ⟨h5, by rw [prescribed_eq h3]; exact h6⟩) hasym.2
  rw [eventually_near] at r1 r2
  filter_upwards [r1, r2] with n h1 h2 N hN using ⟨h1 N hN, h2 N hN⟩

theorem prescribed_rate (hp : 0 < p) (hp' : p < 1) (hk : 0 < k) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, |(N : ℝ) - (n : ℝ) ^ 2 * p| ≤ B →
      |Real.log (prescribed (n := n) N (atLeast k)) / n - Real.log (agree p k)| < ε ∧
      |Real.log (prescribed (n := n) N (exactly k)) / n - Real.log (agree p k)| < ε := by
  have hbase : JSS.Exact.base sign (two p) k = agree p k := by
    have h1 : (∑ i, if sign i = 0 then two p i else 0) = 0 := sign_zmass _
    have h2 : ∑ x, two p x ^ (k + 1) = agree p k := two_coll p k
    rw [JSS.Exact.base, h1, h2, zero_pow hk.ne', max_eq_right (agree_pos hp hp' k).le]
  have h := LawHistogram.prescribed_rate (k := k) sign_injective (two_pos hp hp') (two_sum p) hk B hε
  rw [hbase] at h
  filter_upwards [h, allowed hp' B] with n h1 h2 N hN
  obtain ⟨h3, h4, -⟩ := h2 N hN
  obtain ⟨⟨-, h5⟩, -, h6⟩ := h1 _ h4
  rw [prescribed_eq h3, prescribed_eq h3]
  exact ⟨h5, h6⟩

end FiniteMath.LawExamples
