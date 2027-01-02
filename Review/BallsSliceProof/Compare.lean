module

public import Review.BallsSliceProof.Strip

@[expose] public section

/-! # The Gaussian comparison for words with given totals and row sums -/

set_option linter.unusedSectionVars false
noncomputable section
namespace BallsSlice
open Finset MeasureTheory
open BallsNormal (lam chi lam_pos lam_ge lam_sum orthogonal res coef Nonaffine gauss)
open scoped Classical

variable {S Γ : Type} [Fintype S] {r : S → Γ} {n d : ℕ}

lemma inv_slice {F : Finset S → ℝ} (hF : Inv r F) {w : Finset S → ℝ} (hw : ∀ g : Cl r, ∑ x with kd r x = g, w x = 0) : ∑ x, F x * w x = 0 := by
  rw [← sum_fiberwise univ (kd r)]
  refine sum_eq_zero fun g _ => ?_
  obtain ⟨y, rfl⟩ := kd_rep g
  have := hw (kd r y)
  rw [sum_congr rfl fun x hx => by rw [hF x y (kd_eq.1 (mem_filter.1 hx).2)], ← mul_sum]
  exact mul_eq_zero_of_right _ this

lemma share_total {y₀ : Fin n → Finset S} (h₀ : ∀ i, #{j | i ∈ y₀ j} = d) (i : S) : ∑ j, share r i (y₀ j) = d := by
  unfold share
  rw [← sum_div]
  have : ∑ j, (#{k ∈ y₀ j | r k = r i} : ℝ) = size r i * d := by
    have e : ∑ j, #{k ∈ y₀ j | r k = r i} = ∑ k with r k = r i, #{j | k ∈ y₀ j} := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← card_filter, ← card_filter, filter_filter]; congr 1; ext k; simp [and_comm]
    have e2 : ∑ k with r k = r i, #{j | k ∈ y₀ j} = size r i * d := by
      rw [sum_congr rfl fun k _ => h₀ k, sum_const, smul_eq_mul]; rfl
    exact_mod_cast e.trans e2
  rw [this, mul_div_cancel_left₀ _ (size_pos i).ne']

/-- The frequency of a word when the words are uniform in their classes. -/
def freq (r : S → Γ) (y₀ : Fin n → Finset S) (x : Finset S) : ℝ := (#{j | Like r (y₀ j) x} : ℝ) / n * q r x

lemma mean_freq (n0 : 0 < n) (y₀ : Fin n → Finset S) (x : Finset S) : BallsCell.mean (fun j => kd r (y₀ j)) (kd r) (q r) x = n * freq r y₀ x := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  unfold BallsCell.mean BallsCell.size freq
  have : #{j | kd r (y₀ j) = kd r x} = #{j | Like r (y₀ j) x} := by simp only [kd_eq]
  simp only [this]; field_simp

theorem near {p η ν : ℝ} (η0 : 0 < η) (p0 : η ≤ p) (p1 : p ≤ 1 - η) (y₀ : Fin n → Finset S)
    (hν : ∀ x, |(#{j | Like r (y₀ j) x} : ℝ) / n - many r x * lam p x| ≤ ν) :
    Near p (ν / η ^ Fintype.card S) r (freq r y₀) (fun x => freq r y₀ x / lam p x) := by
  have q0 : 0 < p := by linarith
  have q1 : p < 1 := by linarith
  refine ⟨fun x => (mul_div_cancel₀ _ (lam_pos q0 q1 x).ne').symm, fun x y e => ?_, fun x => ?_⟩
  · change freq r y₀ x / lam p x = freq r y₀ y / lam p y
    have a : #{j | Like r (y₀ j) x} = #{j | Like r (y₀ j) y} := by congr 1; ext j; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.trans e, fun h => h.trans e.symm⟩
    unfold freq q; rw [a, many_inv e, BallsNormal.lam_eq, BallsNormal.lam_eq, like_card e]
  · have l0 := lam_pos q0 q1 x
    have l1 := lam_ge η0 p0 p1 x
    have m0 := many_pos (r := r) x
    have m1 : (1 : ℝ) ≤ many r x := by exact_mod_cast (Nat.cast_pos.1 m0 : 0 < many r x)
    have pw : 0 < η ^ Fintype.card S := by positivity
    have e : freq r y₀ x / lam p x - 1 = ((#{j | Like r (y₀ j) x} : ℝ) / n - many r x * lam p x) / (many r x * lam p x) := by
      unfold freq q; field_simp
    rw [e, abs_div, abs_of_pos (mul_pos m0 l0)]
    have ν0 : 0 ≤ ν := (abs_nonneg _).trans (hν x)
    calc _ ≤ ν / (many r x * lam p x) := by gcongr; exact hν x
      _ ≤ _ := by gcongr; nlinarith

theorem compare {η B : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 2) (B0 : 0 ≤ B) (κ h D : ℕ) {f : ℕ → ℝ} (hf : Nonaffine h f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → 0 < n → ∀ (p ν : ℝ), η ≤ p → p ≤ 1 - η → ∀ (S Γ : Type) [Fintype S] (r : S → Γ) (y₀ : Fin n → Finset S) (K : ℕ),
      (∀ i, #{j | i ∈ y₀ j} = d) → 2 ≤ K → (∀ i, K ≤ size r i ∧ size r i ≤ K + 1) →
      (∀ x, |(#{j | Like r (y₀ j) x} : ℝ) / n - many r x * lam p x| ≤ ν) → ν / η ^ Fintype.card S ≤ 1 / 2 →
      2 * (1 / η) ^ Fintype.card S ≤ (n : ℝ) ^ (1 / 100 : ℝ) →
      ∀ L : Fin κ → Finset S, (∀ i, #(L i) = h) → ∃ (m : ℕ) (v : Fin κ → Fin m → ℝ),
        (∀ i j, |∑ k, v i k * v j k - BallsGumbel.rho h p f #(L i ∩ L j)| ≤
          ν / η ^ Fintype.card S * (2 * (1 / η) ^ h * (2 * (1 / η) ^ h)) + (h : ℝ) ^ 4 / (K * (K - 1)) +
            Fintype.card S * (2 * (1 / η) ^ h * (ν / η ^ Fintype.card S)) ^ 2 * (4 * (K + 2) / (p * (1 - p)))) ∧
        ∀ (T : Type) [Fintype T] (c : T → Fin κ → ℝ), (∀ a i, |c a i| ≤ B) → ∀ t : T → ℝ,
          (#{y ∈ fam r d y₀ | ∀ a, t a ≤ ∑ i, c a i * ((∑ j, cell h p f (L i) (y j) - ∑ j, psi h p f r (L i) (y₀ j)) / Real.sqrt n)} : ℝ) / #(fam r d y₀) ≤
            (1 + ε) * (gauss (Fin m)).real {ξ | ∀ a, t a - 13 * (1 + κ * (B * (1 / η) ^ h)) ^ 2 * (2 * (1 / η) ^ Fintype.card S) ^ 3 / Real.sqrt n <
              ∑ i, c a i * ∑ k, v i k * ξ k} + 1 / (n : ℝ) ^ D ∧
          (gauss (Fin m)).real {ξ | ∀ a, t a + 13 * (1 + κ * (B * (1 / η) ^ h)) ^ 2 * (2 * (1 / η) ^ Fintype.card S) ^ 3 / Real.sqrt n <
              ∑ i, c a i * ∑ k, v i k * ξ k} ≤
            (1 + ε) * ((#{y ∈ fam r d y₀ | ∀ a, t a < ∑ i, c a i * ((∑ j, cell h p f (L i) (y j) - ∑ j, psi h p f r (L i) (y₀ j)) / Real.sqrt n)} : ℝ) /
              #(fam r d y₀)) + 1 / (n : ℝ) ^ D := by
  set MM : ℝ := (1 / η) ^ h with hMM
  have MM0 : 0 ≤ MM := by positivity
  set B' : ℝ := 1 + κ * (B * MM) with hB'
  have B1 : 1 ≤ B' := by have : 0 ≤ κ * (B * MM) := by positivity
                         linarith
  obtain ⟨n₀, H⟩ := BallsCell.cells (B := B') B1 D hε
  refine ⟨n₀, fun n d hn n0 p ν p0 p1 S Γ _ r y₀ K h₀ K2 hK hν hδ hP L hL => ?_⟩
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 nr
  have q0 : 0 < p := by linarith
  have q1 : p < 1 := by linarith
  set P : ℝ := 2 * (1 / η) ^ Fintype.card S with hPd
  set δ : ℝ := ν / η ^ Fintype.card S with hδd
  have e2 : (2 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ η0]; linarith
  have pw1 : (1 : ℝ) ≤ (1 / η) ^ Fintype.card S := one_le_pow₀ (by linarith)
  have P1 : 1 ≤ P := by linarith
  have hM : ∀ t ≤ h, |res h p f t| ≤ MM := fun t ht => BallsNormal.res_bound η0 p0 p1 hf ht
  have N := near (r := r) η0 p0 p1 y₀ hν
  set θ : Finset S → ℝ := fun x => freq r y₀ x / lam p x
  have half : ∀ x, η ^ Fintype.card S / 2 ≤ freq r y₀ x := fun x => by
    have a := lam_ge η0 p0 p1 x
    have b := (abs_le.1 (N.close x)).1
    rw [N.eq]
    have : 0 < η ^ Fintype.card S := by positivity
    nlinarith
  have fpos : ∀ x, 0 < freq r y₀ x := fun x => lt_of_lt_of_le (by positivity) (half x)
  have mpos : ∀ x, 0 < BallsCell.mean (fun j => kd r (y₀ j)) (kd r) (q r) x := fun x => by rw [mean_freq n0]; exact mul_pos nr (fpos x)
  have mdiv : ∀ x, BallsCell.mean (fun j => kd r (y₀ j)) (kd r) (q r) x / n = freq r y₀ x := fun x => by rw [mean_freq n0]; field_simp
  -- the projections
  choose a a1 a2 a3 using fun i => project (r := r) q0 q1 hf N hδ (fun i => (hK i).2) (Z := tops r) (fun i => ⟨top r i, top_mem i, top_group i⟩) hM (hL i)
  let z : Fin κ → Finset S → ℝ := fun i x => resid h p f r (L i) x - comb r (a i) x
  have zmean : ∀ i {F : Finset S → ℝ}, Inv r F → ∑ x, freq r y₀ x * (F x * z i x) = 0 := by
    intro i F hF
    have g : Inv r (fun x => θ x * F x) := N.inv.mul hF
    have e1 := resid_mean (h := h) (p := p) (f := f) g (L i)
    have e3 : ∑ x, lam p x * (θ x * F x * comb r (a i) x) = 0 := by
      have : ∀ x, lam p x * (θ x * F x * comb r (a i) x) = ∑ k, a i k * (lam p x * (θ x * F x * dev r k x)) := fun x => by
        unfold comb; rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
      rw [sum_congr rfl fun x _ => this x, sum_comm]
      exact sum_eq_zero fun k _ => by rw [← mul_sum, dev_mean (p := p) g k, mul_zero]
    have : ∀ x, freq r y₀ x * (F x * z i x) = lam p x * (θ x * F x * resid h p f r (L i) x) - lam p x * (θ x * F x * comb r (a i) x) := fun x => by
      rw [N.eq x]; simp only [z]; ring
    rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, e1, e3, sub_zero]
  have zbit : ∀ i k, k ∉ tops r → ∑ x, freq r y₀ x * (z i x * ind k x) = 0 := by
    intro i k hk
    have e1 := a2 i k hk
    have e3 := zmean i (share_inv (r := r) k)
    have : ∀ x, freq r y₀ x * (z i x * ind k x) = freq r y₀ x * ((resid h p f r (L i) x - comb r (a i) x) * dev r k x) + freq r y₀ x * (share r k x * z i x) := fun x => by
      simp only [z, dev]; ring
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib, e1, e3, add_zero]
  obtain ⟨m, e, einj, erange, v, cov, form, law⟩ := slice_gauss (T := Fin κ) nr mpos (kd r) (cons r) (fun i => cell h p f (L i)) z
    (fun i => by
      simp only [mdiv]
      refine ⟨fun g => ?_, fun k => ?_⟩
      · obtain ⟨y, rfl⟩ := kd_rep g
        have w : Inv r (fun x => if Like r y x then (1 : ℝ) else 0) := fun a b e => by
          change (if _ then _ else _) = if _ then _ else _
          by_cases h : Like r y a
          · rw [ite_eq_left h, ite_eq_left (h.trans e)]
          · rw [ite_eq_right h, ite_eq_right fun h2 => h (h2.trans e.symm)]
        have := zmean i w
        simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ← sum_filter] at this
        rw [← this]
        refine sum_congr (filter_congr fun x _ => ⟨fun h => (kd_eq.1 h).symm, fun h => (kd_eq.2 h.symm)⟩) fun _ _ => rfl
      · rw [← zbit i k.1 k.2]
        refine sum_congr rfl fun x _ => ?_
        unfold cons ind; split_ifs <;> simp)
    (fun i w hw => by
      have w1 : ∑ x, psi h p f r (L i) x * w x = 0 := inv_slice (psi_inv (L i)) hw.1
      have w2 : ∑ x, comb r (a i) x * w x = 0 := by
        have : ∀ x, comb r (a i) x * w x = ∑ k, a i k * (dev r k x * w x) := fun x => by
          unfold comb; rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
        rw [sum_congr rfl fun x _ => this x, sum_comm]
        refine sum_eq_zero fun k _ => ?_
        rw [← mul_sum]
        by_cases hk : k ∈ tops r
        · rw [a1 i k hk, zero_mul]
        · have u1 : ∑ x, share r k x * w x = 0 := inv_slice (share_inv k) hw.1
          have u2 : ∑ x, ind k x * w x = 0 := by
            rw [← hw.2 ⟨k, hk⟩]
            refine sum_congr rfl fun x _ => ?_
            unfold cons ind; split_ifs <;> simp
          simp only [dev, sub_mul, sum_sub_distrib, u1, u2, sub_zero, mul_zero]
      have : ∀ x, z i x * w x = cell h p f (L i) x * w x - psi h p f r (L i) x * w x - comb r (a i) x * w x := fun x => by simp only [z, resid]; ring
      rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, sum_sub_distrib, w1, w2]; ring)
  refine ⟨m, v, fun i j => ?_, fun T _ c hc t => ?_⟩
  · rw [cov]
    simp only [mdiv]
    have := pair_cov (r := r) q0 q1 hf N hδ K2 (fun i => (hK i).1) hM (hL i) (hL j) (a1 i) (a1 j) (a2 i) (a2 j) (a3 i) (a3 j)
    exact this
  -- the setting
  have cbit : ∀ i y, ∑ x with Like r y x, q r x * ind i x = share r i y := fun i y =>
    class_mean q0 q1 (F := ind i) (F' := share r i) (share_inv i) (fun {W} hW => by
      have := dev_mean (p := p) hW i
      simp only [dev, mul_sub, sum_sub_distrib] at this; linarith) y
  have set0 : BallsCell.Setting (n : ℝ) B' P (fun j => kd r (y₀ j)) (kd r) (ref r) (q r) (cons r) (fun _ => (d : ℤ)) (fun i : Kept r => {i.1}) := by
    refine ⟨good, q_pos, q_sum, ?_, ?_, fun x => ?_, fun i x => ?_, fun i => ?_⟩
    · rw [Fintype.card_fin, sub_self, abs_zero]; linarith
    · rw [Fintype.card_finset]; push_cast
      calc (2 : ℝ) ^ Fintype.card S ≤ (1 / η) ^ Fintype.card S := by gcongr
        _ ≤ P := by linarith
    · rw [mean_freq n0, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (half x)) nr.le
      rw [hPd, mul_inv, one_div, inv_pow, inv_inv]; ring
    · unfold cons; split_ifs <;> simp <;> linarith
    · have : ∑ x, (cons r i x : ℝ) * BallsCell.mean (fun j => kd r (y₀ j)) (kd r) (q r) x = d := by
        have e1 := mean_sum (r := r) y₀ (ind i.1)
        rw [sum_congr rfl fun j _ => cbit i.1 (y₀ j), share_total h₀] at e1
        rw [← e1]; refine sum_congr rfl fun x _ => ?_
        unfold cons ind; split_ifs <;> simp
      rw [this]; simp; linarith
  have C := H n hn P P1 hP _ _ _ _ _ _ _ _ _ _ _ set0 m e einj erange T (fun a x => ∑ i, c a i * cell h p f (L i) x) (fun a x => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin κ, B * MM := sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul (hc a i) (cell_abs hM (hL i) x) (abs_nonneg _) B0
      _ ≤ B' := by simp [hB']) t
  have tr : ∀ (y : Fin n → Finset S) (a : T), ∑ x, (∑ i, c a i * cell h p f (L i) x) * (((BallsNormal.times y x : ℝ) - BallsCell.mean (fun j => kd r (y₀ j)) (kd r) (q r) x) / Real.sqrt n) =
      ∑ i, c a i * ((∑ j, cell h p f (L i) (y j) - ∑ j, psi h p f r (L i) (y₀ j)) / Real.sqrt n) := by
    intro y a
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have e1 := times_sum y (cell h p f (L i))
    have e3 := mean_sum (r := r) y₀ (cell h p f (L i))
    rw [sum_congr rfl fun j _ => class_mean q0 q1 (F := cell h p f (L i)) (F' := psi h p f r (L i)) (psi_inv _) (fun {W} hW => psi_mean hW (L i)) (y₀ j)] at e3
    rw [← e1, ← e3, ← sum_sub_distrib, sum_div, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have tr2 : ∀ (ξ : Fin m → ℝ) (a : T), ∑ x, (∑ i, c a i * cell h p f (L i) x) * e ξ x = ∑ i, c a i * ∑ k, v i k * ξ k := by
    intro ξ a
    simp only [sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← form, mul_sum]; exact sum_congr rfl fun x _ => by ring
  have meas : ∀ (u : T → ℝ), MeasurableSet {w : Finset S → ℝ | ∀ a, u a < ∑ x, (∑ i, c a i * cell h p f (L i) x) * w x} := fun u => by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun a => measurableSet_lt measurable_const (by fun_prop)
  have meas2 : ∀ (u : T → ℝ), MeasurableSet {w : Finset S → ℝ | ∀ a, u a ≤ ∑ x, (∑ i, c a i * cell h p f (L i) x) * w x} := fun u => by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun a => measurableSet_le measurable_const (by fun_prop)
  obtain ⟨C1, C2⟩ := C
  rw [law _ (meas _), cond_fam h₀] at C1
  rw [law _ (meas2 _), cond_fam h₀] at C2
  simp only [tr, tr2] at C1 C2
  refine ⟨C1, le_trans (measureReal_mono ?_) C2⟩
  intro ξ hξ a
  exact (hξ a).le

end BallsSlice
