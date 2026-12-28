module

public import Review.CubeSectionProof.FixedLower

@[expose] public section
/-!
# The fixed-threshold growth theorem

Both families have order k^(2^d-1). The same order holds for the
difference starting at d = 3. Comparisons use actual cardinalities
of finite sets, across all admissible ambient dimensions for planes.
-/
noncomputable section
namespace CubeSections
open Filter

/-- Two-sided bounds by positive constant multiples of (k+1)^e. -/
def HasOrder (e : ℕ) (f : ℕ → ℕ) :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k in atTop, (k+1)^e ≤ C*f k ∧ f k ≤ C*(k+1)^e

variable {d : ℕ} {α : ℝ}

private theorem order_of_bounds (f : ℕ → ℕ) {C : ℕ} (high : ∀ k, f k ≤ C*(k+1)^(2^d-1))
    (low : ∀ k t : ℕ, 0 < t → d + Cuts.price d*t ≤ k → t^(2^d-1) ≤ f k) :
    HasOrder (2^d-1) f := by
  let p := Cuts.price d
  let L := d+2*p+1
  refine ⟨C+L^(2^d-1)+1,Nat.succ_pos _,?_⟩
  filter_upwards [eventually_ge_atTop (d+p)] with k hk
  let t := (k-d)/p
  have hp : 0 < p := Cuts.price_pos d
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hl : d + p*t ≤ k := by
    have : p*t ≤ k-d := Nat.mul_div_le _ _
    omega
  have hu : k-d < (t+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (show (k-d)/p < t+1 by exact Nat.lt_succ_self _)
  have h1 : k+1 ≤ L*t := by
    have h2 := Nat.le_mul_of_pos_right (d+p+1) ht
    have h3 : k < d+(t+1)*p := by omega
    unfold L
    nlinarith
  constructor
  · apply (Nat.pow_le_pow_left h1 _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul (by omega) (low _ _ ht hl)
  exact (high _).trans (Nat.mul_le_mul_right _ (by omega))

theorem fixed_growth (lo : 1 < α*2^(d+1)) (hi : α*2^d ≤ 1) :
    HasOrder (2^d-1) (fun k => (graphTail k α).ncard) ∧
    HasOrder (2^d-1) (fun k => (linearTail k α).ncard) ∧
    HasOrder (2^d-1) (fun k => (upperTail k α).ncard) := by
  obtain ⟨C,h⟩ := fixed_upper lo
  have gl (k) := Set.ncard_le_ncard (graph_subset k α) (linear_finite k α)
  have la (k) := Set.ncard_le_ncard (upper_subset k α) (upper_finite k α)
  exact ⟨order_of_bounds _ (fun k => ((gl k).trans (la k)).trans (h k))
      (fun _ _ ht hk => graph_lower hi ht hk),
    order_of_bounds _ (fun k => (la k).trans (h k))
      (fun k _ ht hk => (graph_lower hi ht hk).trans (gl k)),
    order_of_bounds _ h (fun k _ ht hk => (graph_lower hi ht hk).trans ((gl k).trans (la k)))⟩

theorem separation_growth (lo : 1 < α*2^(d+1)) (hi : α*2^d ≤ 1) (hd : 3 ≤ d) :
    HasOrder (2^d-1) (fun k => (linearTail k α \ graphTail k α).ncard) := by
  obtain ⟨C,h⟩ := fixed_upper lo
  apply order_of_bounds _ (C := C)
  · intro k
    apply le_trans _ (h k)
    exact Set.ncard_le_ncard (Set.sdiff_subset.trans (upper_subset k α)) (upper_finite k α)
  exact fun _ _ ht hk => extra_lower hi hd ht hk

/-- Strictly above the dyadic boundary. -/
theorem missed_growth (d : ℕ) (hd : 3 ≤ d) :
    HasOrder (2^d-1) (fun k => (missedSizes k d).ncard) := by
  have h : (1:ℝ) < 1/2^d * 2^(d+1) := by
    rw [pow_succ,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity : (2:ℝ)^d ≠ 0)]
    norm_num
  obtain ⟨C,hc⟩ := fixed_upper h
  apply order_of_bounds _ (C := C)
  · intro k
    apply le_trans _ (hc k)
    apply Set.ncard_le_ncard _ (upper_finite k _)
    intro n hn
    have hp : 1/(2:ℝ)^d * 2^k ≤ 2^(k-d) := by
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨linear_subset k hn.1,hp.trans (by exact_mod_cast hn.2.1.le)⟩
  exact fun _ _ ht hk => Cuts.prescribed hd ht hk

theorem one_eighth : HasOrder 7 (fun k => (missedSizes k 3).ncard) :=
  missed_growth 3 (by decide)

end CubeSections
