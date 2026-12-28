module

public import Review.MarginEntropyProof.Count
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

/-! # Choice of the parameters

Paper 8, end of Section 11.3. -/

noncomputable section
namespace MarginEntropy
open Finset Matrix
open scoped Classical

/-- The errors with all parameters fixed. The order J = D², ζ, b, ν of the choices is the paper's. -/
lemma errors_small {ε c ζ δ β w S g ν D J b U W m n : ℝ} (hε : 0 < ε) (c0 : 0 ≤ c) (ζ0 : 0 < ζ) (D1 : 1 ≤ D)
    (hD : 24 / ε ≤ D) (hJ : J = D * D) (b1 : 1 ≤ b) (n1 : 1 ≤ n) (m0 : 0 ≤ m) (mn : m ≤ n) (U0 : 0 ≤ U) (W0 : 0 ≤ W)
    (hU : J * U ≤ m) (hW : J * W ≤ n) (hU' : m ≤ J * U + J * b) (hW' : n ≤ J * W + J * b)
    (hζ : (2 * c + 1) * ζ ≤ ε / 8) (hw : w = 3 * S * n ^ 2 + S * n ^ 2) (hS : S = ε / (32 * J))
    (hg : g = ε * ζ / (64 * J)) (hν : ν ≤ g) (hν' : ν ≤ ε / (32 * (c + 1) * J * (J + 1)))
    (hβ : β = 2 * n * (2 * g) / ζ) (hδ : δ = 2 * ((J + 1) * (n * √n + ν * n ^ 2)))
    (big : 8 * (4 + (J + 1) * (J + 1) + 2 + 2 * J + 4 * c * J * (J + 1) + 2 * J * b) / ε ≤ √n) :
    4 * (n * √n) + (J + 1) * (J + 1) * n + 2 * n + (n * (m / D) +
      J * ((m + n) + U * W + 2 * (c * δ) + β * n + m * β + W * ((2 * c + 1) * ζ * n) + w) +
        (m - (J - D) * U) * n + m * (n - J * W)) ≤ ε * n ^ 2 := by
  have D0 : 0 < D := by linarith
  have J1 : 1 ≤ J := by rw [hJ]; nlinarith
  have J0 : 0 < J := by linarith
  have n0 : 0 < n := by linarith
  have g0 : 0 < g := by rw [hg]; positivity
  have s1 : 1 ≤ √n := by rw [Real.le_sqrt (by norm_num) n0.le]; linarith
  have sq : √n * √n = n := Real.mul_self_sqrt n0.le
  have ns : n ≤ n * √n := by nlinarith
  have iD : 1 / D ≤ ε / 24 := by
    rw [div_le_iff₀ hε] at hD
    rw [div_le_div_iff₀ D0 (by norm_num)]; linarith
  have q1 : n * (m / D) ≤ ε / 24 * n ^ 2 := by
    calc n * (m / D) ≤ n * (n / D) := by gcongr
      _ = 1 / D * n ^ 2 := by ring
      _ ≤ _ := by gcongr
  have W1 : W ≤ n / D := by
    rw [le_div_iff₀ D0]
    have : W * D ≤ J * W := by rw [hJ]; nlinarith [mul_nonneg W0 D0.le]
    linarith
  have U1 : D * U ≤ m / D := by
    rw [le_div_iff₀ D0]; rw [hJ] at hU; linarith
  have q2 : J * (U * W) ≤ ε / 24 * n ^ 2 := by
    calc J * (U * W) = (J * U) * W := by ring
      _ ≤ n * (n / D) := mul_le_mul (hU.trans mn) W1 W0 n0.le
      _ = 1 / D * n ^ 2 := by ring
      _ ≤ _ := by gcongr
  have q3 : (m - (J - D) * U) * n ≤ J * b * n + ε / 24 * n ^ 2 := by
    calc (m - (J - D) * U) * n ≤ (J * b + n / D) * n := by
          gcongr
          have : m / D ≤ n / D := by gcongr
          linarith
      _ = J * b * n + 1 / D * n ^ 2 := by ring
      _ ≤ _ := by gcongr
  have q4 : m * (n - J * W) ≤ J * b * n := by
    calc m * (n - J * W) ≤ n * (J * b) := mul_le_mul mn (by linarith) (by linarith) n0.le
      _ = _ := by ring
  have q5 : J * (2 * (c * δ)) ≤ 4 * c * J * (J + 1) * (n * √n) + ε / 8 * n ^ 2 := by
    have a : 4 * c * J * (J + 1) * ν ≤ ε / 8 := by
      calc 4 * c * J * (J + 1) * ν ≤ 4 * (c + 1) * J * (J + 1) * (ε / (32 * (c + 1) * J * (J + 1))) := by
            have : 0 ≤ ε / (32 * (c + 1) * J * (J + 1)) := by positivity
            have h1 : 4 * c * J * (J + 1) * ν ≤ 4 * c * J * (J + 1) * (ε / (32 * (c + 1) * J * (J + 1))) := by gcongr
            refine h1.trans ?_
            gcongr; linarith
        _ = ε / 8 := by field_simp; ring
    have := mul_le_mul_of_nonneg_right a (sq_nonneg n)
    rw [hδ]; linarith
  have q6 : J * (β * n + m * β) ≤ ε / 8 * n ^ 2 := by
    have β0 : 0 ≤ β := by rw [hβ]; positivity
    calc J * (β * n + m * β) ≤ J * (β * n + n * β) := by gcongr
      _ = ε / 8 * n ^ 2 := by rw [hβ, hg]; field_simp; ring
  have q7 : J * (W * ((2 * c + 1) * ζ * n)) ≤ ε / 8 * n ^ 2 := by
    calc J * (W * ((2 * c + 1) * ζ * n)) = (J * W) * ((2 * c + 1) * ζ * n) := by ring
      _ ≤ n * (ε / 8 * n) := by gcongr
      _ = _ := by ring
  have q8 : J * w = ε / 8 * n ^ 2 := by rw [hw, hS]; field_simp; ring
  have q9 : (4 + (J + 1) * (J + 1) + 2 + 2 * J + 4 * c * J * (J + 1) + 2 * J * b) * (n * √n) ≤ ε / 8 * n ^ 2 := by
    rw [div_le_iff₀ hε] at big
    have h := mul_le_mul_of_nonneg_right big (show 0 ≤ n * √n by positivity)
    have e : √n * ε * (n * √n) = ε * n ^ 2 := by
      calc _ = ε * n * (√n * √n) := by ring
        _ = _ := by rw [sq]; ring
    rw [e] at h; linarith
  have q10 : ((J + 1) * (J + 1) + 2 + 2 * J + 2 * J * b) * n ≤ ((J + 1) * (J + 1) + 2 + 2 * J + 2 * J * b) * (n * √n) := by
    gcongr
  have q11 : J * (m + n) ≤ 2 * J * n := by nlinarith
  have e2 : 0 ≤ ε * n ^ 2 := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- The bound with an error in n², for all shapes. -/
theorem thick {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ r₀ : ℕ,
      (#{A : Fin m → Fin n → Bool | deviation p A ≤ ν * m * n ∧ (realMat A).rank ≤ r₀} : ℝ) ≤
        Real.exp (n * r₀ * Real.binEntropy p + ε * n ^ 2) := by
  set c := Real.log (1 / η) with hc
  have c0 : 0 ≤ c := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  obtain ⟨D, hD⟩ := exists_nat_ge (max 1 (24 / ε))
  have D1 : (1 : ℝ) ≤ D := (le_max_left _ _).trans hD
  have D1n : 1 ≤ D := by exact_mod_cast D1
  set J : ℕ := D * D with hJ
  have Jr : (J : ℝ) = D * D := by rw [hJ]; push_cast; ring
  have J1n : 1 ≤ J := Nat.mul_pos D1n D1n
  have J0 : (0 : ℝ) < J := by exact_mod_cast J1n
  set ζ : ℝ := min (1 / 2) (ε / (8 * (2 * c + 1))) with hζ
  have ζ0 : 0 < ζ := by positivity
  have ζs : (2 * c + 1) * ζ ≤ ε / 8 := by
    calc (2 * c + 1) * ζ ≤ (2 * c + 1) * (ε / (8 * (2 * c + 1))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set S : ℝ := ε / (32 * J) with hS
  have S0 : 0 < S := by positivity
  set g : ℝ := ε * ζ / (64 * J) with hg
  have g0 : 0 < g := by positivity
  obtain ⟨b, hb⟩ := exists_nat_ge (max 1 (1 / g ^ 2))
  have b1 : (1 : ℝ) ≤ b := (le_max_left _ _).trans hb
  have b1n : 1 ≤ b := by exact_mod_cast b1
  have sb : 1 / g ≤ √b := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, one_pow]; exact (le_max_right _ _).trans hb
  set θ : ℝ := Real.exp (-(3 * b ^ 2 / S + 1)) with hθ
  have θ0 : 0 < θ := Real.exp_pos _
  have θ1 : θ < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 ≤ 3 * (b : ℝ) ^ 2 / S := by positivity
    linarith)
  have small : 3 * b ^ 2 / S < Real.log (1 / θ) := by
    rw [one_div, Real.log_inv, hθ, Real.log_exp]; linarith
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt (2 * 4 ^ b / θ)
  obtain ⟨ℓ, hℓ1, hℓ2⟩ := Nat.exists_infinite_primes ℓ₀
  have _ : Fact ℓ.Prime := ⟨hℓ2⟩
  have hℓ : 2 * 4 ^ b / θ < ℓ := hℓ₀.trans_le (by exact_mod_cast hℓ1)
  obtain ⟨n₀, HL⟩ := list_blocks (ℓ := ℓ) hη hη1 b1n ζ0 S0 θ0 θ1 small hℓ S0
  set ν : ℝ := min g (ε / (32 * (c + 1) * J * (J + 1))) with hν
  have ν0 : 0 < ν := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((8 * (4 + ((J : ℝ) + 1) * (J + 1) + 2 + 2 * J + 4 * c * J * (J + 1) + 2 * J * b) / ε) ^ 2)
  refine ⟨ν, ν0, max (max n₀ n₁) (max 1 (J * b)), fun m n hm mn p p1 p2 r₀ => ?_⟩
  have m1 : 1 ≤ m := by have := (le_max_left 1 (J * b)).trans (le_max_right (max n₀ n₁) _); omega
  have mJ : J * b ≤ m := ((le_max_right 1 (J * b)).trans (le_max_right (max n₀ n₁) _)).trans hm
  have nn₀ : n₀ ≤ n := (((le_max_left n₀ n₁).trans (le_max_left _ _)).trans hm).trans mn
  have nn₁ : n₁ ≤ n := (((le_max_right n₀ n₁).trans (le_max_left _ _)).trans hm).trans mn
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have mnr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have nr : (1 : ℝ) ≤ n := mr.trans mnr
  have Jb0 : 0 < J * b := Nat.mul_pos J1n b1n
  set u := m / (J * b) with hu
  set v := n / (J * b) with hv
  have uv : u ≤ v := Nat.div_le_div_right mn
  have u1 : 1 ≤ u := (Nat.one_le_div_iff Jb0).2 mJ
  have um : J * (u * b) ≤ m := by
    have := Nat.div_mul_le_self m (J * b)
    calc J * (u * b) = m / (J * b) * (J * b) := by rw [hu]; ring
      _ ≤ m := this
  have vn : J * (v * b) ≤ n := by
    have := Nat.div_mul_le_self n (J * b)
    calc J * (v * b) = n / (J * b) * (J * b) := by rw [hv]; ring
      _ ≤ n := this
  have um' : m ≤ J * (u * b) + J * b := by
    have := (Nat.lt_div_mul_add (a := m) Jb0).le
    calc m ≤ m / (J * b) * (J * b) + J * b := this
      _ = _ := by rw [hu]; ring
  have vn' : n ≤ J * (v * b) + J * b := by
    have := (Nat.lt_div_mul_add (a := n) Jb0).le
    calc n ≤ n / (J * b) * (J * b) + J * b := this
      _ = _ := by rw [hv]; ring
  have umr : (J : ℝ) * (u * b) ≤ m := by exact_mod_cast um
  have vnr : (J : ℝ) * (v * b) ≤ n := by exact_mod_cast vn
  set δ : ℝ := 2 * ((J + 1) * (n * √n + ν * n ^ 2)) with hδ
  set β : ℝ := 2 * n * (2 * g) / ζ with hβ
  set w : ℝ := 3 * S * n ^ 2 + S * n ^ 2 with hw
  set F : Finset (Fin m → Fin n → Bool) := {A | deviation p A ≤ ν * m * n ∧ (realMat A).rank ≤ r₀} with hF
  have sbpos : 0 < √(b : ℝ) := Real.sqrt_pos.2 (by linarith)
  -- the number of bad lines
  have badb : ∀ X t s : ℝ, 0 ≤ X → 0 ≤ t → 0 ≤ s → t * b ≤ n → s ≤ n → X * (ζ * n) ≤ 2 * (t * (s * √b + b * (ν * s))) → X ≤ β := by
    intro X t s X0 t0 s0 ht hs h
    have a1 : √(b : ℝ) ≤ b * g := by
      have h1 : 1 ≤ √(b : ℝ) * g := by rwa [div_le_iff₀ g0] at sb
      calc √(b : ℝ) = √(b : ℝ) * 1 := (mul_one _).symm
        _ ≤ √(b : ℝ) * (√(b : ℝ) * g) := by gcongr
        _ = b * g := by rw [← mul_assoc, Real.mul_self_sqrt (by linarith)]
    have a2 : 2 * (t * (s * √b + b * (ν * s))) ≤ 2 * (n * (n * (2 * g))) := by
      calc 2 * (t * (s * √b + b * (ν * s))) ≤ 2 * (t * (s * (b * g) + b * (g * s))) := by
            have : ν ≤ g := min_le_left _ _
            gcongr
        _ = 2 * ((t * b) * (s * (2 * g))) := by ring
        _ ≤ _ := by gcongr
    rw [hβ, le_div_iff₀ ζ0]
    have := h.trans a2
    have n0 : (0 : ℝ) < n := by linarith
    nlinarith
  have ord : ∀ A ∈ F, ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      (∀ l ≤ J, ∑ i, |(#{j ∈ pre (l * (v * b)) | A (σ i) (τ j) = true} : ℝ) - p * #(pre (m := n) (l * (v * b)))| ≤ δ) ∧
      (∀ k ≤ J, ∑ j, |(#{i ∈ pre (k * (u * b)) | A (σ i) (τ j) = true} : ℝ) - p * #(pre (m := m) (k * (u * b)))| ≤ δ) ∧
      (#(badLines b (J * u) p (ζ * n) fun i j => A (σ i) (τ j)) : ℝ) ≤ β ∧
      (#(badLines b (J * v) p (ζ * n) fun j i => A (σ i) (τ j)) : ℝ) ≤ β := by
    intro A hA
    have dv := (mem_filter.1 hA).2.1
    have dc : ∑ j, |(#{i | A i j = true} : ℝ) - p * m| ≤ ν * m * n :=
      le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)) dv
    have dr : ∑ i, |(#{j | A i j = true} : ℝ) - p * n| ≤ ν * m * n :=
      le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)) dv
    have D₀0 : 0 ≤ ν * m * n := by positivity
    have z0 : 0 < ζ * n := by positivity
    obtain ⟨σ, s1, s2⟩ := half_order (K := J * u) (J := J) (s := u * b) (z := ζ * n) b1n (Nat.mul_pos J1n u1)
      (m1.trans mn) (by rw [mul_assoc]; exact um) um z0 D₀0 A dc
    obtain ⟨τ, t1, t2⟩ := half_order (K := J * v) (J := J) (s := v * b) (z := ζ * n) b1n (Nat.mul_pos J1n (u1.trans uv))
      m1 (by rw [mul_assoc]; exact vn) vn z0 D₀0 (fun j i => A i j) dr
    have m0' : (m : ℝ) ≠ 0 := by positivity
    have n0' : (n : ℝ) ≠ 0 := by positivity
    refine ⟨σ, τ, fun l hl => ?_, fun k hk => ?_, ?_, ?_⟩
    · have e := Equiv.sum_comp σ (fun i => |(#{j ∈ pre (l * (v * b)) | A i (τ j) = true} : ℝ) - p * #(pre (m := n) (l * (v * b)))|)
      rw [e]
      refine (t1 l hl).trans ?_
      rw [hδ]
      have : ν * m * n ≤ ν * n ^ 2 := by rw [sq, ← mul_assoc]; gcongr
      gcongr
    · have e := Equiv.sum_comp τ (fun j => |(#{i ∈ pre (k * (u * b)) | A (σ i) j = true} : ℝ) - p * #(pre (m := m) (k * (u * b)))|)
      rw [e]
      refine (s1 k hk).trans ?_
      rw [hδ]
      have : ν * m * n ≤ ν * n ^ 2 := by rw [sq, ← mul_assoc]; gcongr
      gcongr
    · have e : (badLines b (J * u) p (ζ * n) fun i j => A (σ i) (τ j)) = badLines b (J * u) p (ζ * n) fun i => A (σ i) := by
        unfold badLines
        ext i
        have := Equiv.sum_comp τ (fun j => |(#{i' ∈ grp b (i.1 / b) | A (σ i') j = true} : ℝ) / b - p|)
        simp only [mem_filter, mem_univ, true_and]
        rw [this]
      rw [e]
      refine badb _ (J * u) n (Nat.cast_nonneg _) (by positivity) (by positivity) (by rw [mul_assoc]; exact umr.trans mnr) le_rfl
        (s2.trans (le_of_eq ?_))
      push_cast; field_simp
    · have e : (badLines b (J * v) p (ζ * n) fun j i => A (σ i) (τ j)) = badLines b (J * v) p (ζ * n) fun j i => A i (τ j) := by
        unfold badLines
        ext j
        have := Equiv.sum_comp σ (fun i => |(#{j' ∈ grp b (j.1 / b) | A i (τ j') = true} : ℝ) / b - p|)
        simp only [mem_filter, mem_univ, true_and]
        rw [this]
      rw [e]
      refine badb _ (J * v) m (Nat.cast_nonneg _) (by positivity) (by positivity) (by rw [mul_assoc]; exact vnr) mnr
        (t2.trans (le_of_eq ?_))
      push_cast; field_simp
  have cnt := all_classes (ℓ := ℓ) (w := w) (β := β) (δ := δ) (r₀ := r₀) (D := D) hη hη1 p1 p2 b1n ζ0.le (by positivity)
    (by positivity) (by positivity) uv um vn mn (fun R hR V hV u' v' hu' hv' => by
      have := HL n nn₀ p p1 p2 R hR V hV u' v' hu' hv'
      rw [add_assoc] at this
      rw [hw]; exact this) D1n (Nat.le_mul_of_pos_left _ D1n) F (fun A hA => (mem_filter.1 hA).2.2) ord
  refine cnt.trans ?_
  have big : 8 * (4 + ((J : ℝ) + 1) * (J + 1) + 2 + 2 * J + 4 * c * J * (J + 1) + 2 * J * b) / ε ≤ √n := by
    apply Real.le_sqrt_of_sq_le
    exact hn₁.trans (by exact_mod_cast nn₁)
  have err := errors_small (U := u * b) (W := v * b) (β := β) (δ := δ) (w := w) hε c0 ζ0 D1 ((le_max_right _ _).trans hD) Jr b1 nr
    (by positivity) mnr (by positivity) (by positivity) umr vnr (by exact_mod_cast um') (by exact_mod_cast vn') ζs hw hS hg
    (min_le_left _ _) (min_le_right _ _) hβ hδ big
  have pw : (n : ℝ) ^ n ≤ Real.exp (2 * (n * √n)) := by
    have h1 : (n : ℝ) ≤ Real.exp (2 * √n) := by
      have h2 : √(n : ℝ) ≤ Real.exp √n := by linarith [Real.add_one_le_exp √(n : ℝ)]
      calc (n : ℝ) = √(n : ℝ) * √n := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ Real.exp √n * Real.exp √n := by gcongr
        _ = _ := by rw [← Real.exp_add]; ring_nf
    calc (n : ℝ) ^ n ≤ Real.exp (2 * √n) ^ n := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have pw2 : ((m : ℝ) + 1) ^ ((J + 1) * (J + 1)) ≤ Real.exp ((J + 1) * (J + 1) * n) := by
    calc ((m : ℝ) + 1) ^ ((J + 1) * (J + 1)) ≤ Real.exp n ^ ((J + 1) * (J + 1)) := by
          gcongr; linarith [Real.add_one_le_exp (n : ℝ)]
      _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; rfl
  calc _ ≤ Real.exp (2 * (n * √n)) * Real.exp (2 * (n * √n)) * Real.exp ((J + 1) * (J + 1) * n) * Real.exp m * Real.exp n *
        Real.exp _ := by
        gcongr
        · exact two_pow_le m
        · exact two_pow_le n
    _ ≤ _ := by
        simp only [← Real.exp_add]
        apply Real.exp_le_exp.2
        unfold errorBound
        linarith

/-- Theorem 11.1. -/
theorem entropy {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ r₀ : ℕ,
      (#{A : Fin m → Fin n → Bool | deviation p A ≤ ν * m * n ∧ (realMat A).rank ≤ r₀} : ℝ) ≤
        Real.exp (n * r₀ * Real.binEntropy p + ε * m * n) := by
  set c := Real.log (1 / η) with hc
  have c0 : 0 ≤ c := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  obtain ⟨ν, ν0, m₀, H⟩ := thick hη hη1 (show 0 < ε * (ε / 4) by positivity)
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (8 / ε)
  refine ⟨min ν (ε / (4 * (c + 1))), by positivity, max (max m₀ m₁) 1, fun m n hm mn p p1 p2 r₀ => ?_⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ 1).trans hm
  have mnr : (m : ℝ) ≤ n := by exact_mod_cast mn
  have m8 : 8 / ε ≤ m := hm₁.trans (by exact_mod_cast ((le_max_right m₀ m₁).trans (le_max_left _ _)).trans hm)
  rw [div_le_iff₀ hε] at m8
  rcases le_total (ε / 4 * n) m with h | h
  · have mono : (#{A : Fin m → Fin n → Bool | deviation p A ≤ min ν (ε / (4 * (c + 1))) * m * n ∧ (realMat A).rank ≤ r₀} : ℝ) ≤
        #{A : Fin m → Fin n → Bool | deviation p A ≤ ν * m * n ∧ (realMat A).rank ≤ r₀} := by
      norm_cast
      apply card_le_card
      intro A hA
      obtain ⟨-, a1, a2⟩ := mem_filter.1 hA
      refine mem_filter.2 ⟨mem_univ _, a1.trans ?_, a2⟩
      gcongr; exact min_le_left _ _
    refine mono.trans ((H m n (((le_max_left m₀ m₁).trans (le_max_left _ _)).trans hm) mn p p1 p2 r₀).trans ?_)
    apply Real.exp_le_exp.2
    have : ε * (ε / 4) * n ^ 2 ≤ ε * m * n := by
      calc ε * (ε / 4) * (n : ℝ) ^ 2 = ε * (ε / 4 * n) * n := by ring
        _ ≤ _ := by gcongr
    linarith
  · refine (thin hη hη1 p1 p2).trans (Real.exp_le_exp.2 ?_)
    have a1 : c * (min ν (ε / (4 * (c + 1))) * m * n) ≤ ε / 4 * m * n := by
      have : c * min ν (ε / (4 * (c + 1))) ≤ ε / 4 := by
        calc c * min ν (ε / (4 * (c + 1))) ≤ (c + 1) * (ε / (4 * (c + 1))) := by
              gcongr
              · linarith
              · exact min_le_right _ _
          _ = _ := by field_simp
      calc _ = (c * min ν (ε / (4 * (c + 1)))) * (m * n) := by ring
        _ ≤ ε / 4 * (m * n) := by gcongr
        _ = _ := by ring
    have a2 : (m : ℝ) * m ≤ ε / 4 * m * n := by nlinarith
    have a3 : (n : ℝ) + n ≤ ε / 4 * m * n := by nlinarith
    have a4 : 0 ≤ ε * m * n := by positivity
    linarith

end MarginEntropy
