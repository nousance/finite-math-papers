module

public import Review.CliqueMoreProof.CliqueChoice
public import Review.CliqueMoreProof.CliqueCost
public import Review.CliqueCountProof.CliquePrecision

@[expose] public section
/-!
# The program finds the graphs in polynomial time
-/
namespace CliqueMore
open Finset FiniteMath.Verification.CliqueConstruction
open scoped Classical

namespace Code

theorem analysis : (Cost.analyze main [.small ⟨1, 1, 0⟩, .big ⟨2, 1, 0⟩]).map (fun r => r.2) =
    some ⟨47380029, 5, 6⟩ := by decide +kernel

theorem main_time {n y : ℕ} (hn : 0 < n) (hy : y ≤ 2^n) : (main.run [n, y]).2 ≤ 5*10^7*n^5*n.size^6 := by
  obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp analysis
  have h1 : (Cost.Bound.small ⟨1, 1, 0⟩).Holds n n := by simp [Cost.Bound.Holds, Cost.Mono.at]
  have h2 : (Cost.Bound.big ⟨2, 1, 0⟩).Holds n y := by
    have : y.size ≤ n+1 := by rw [Nat.size_le, pow_succ]; have := Nat.two_pow_pos n; omega
    simp only [Cost.Bound.Holds, Cost.Mono.at, pow_one, pow_zero, mul_one]
    omega
  have key := (Cost.sound hn main (.cons h1 (.cons h2 .nil)) hr).2
  rw [h] at key
  refine key.trans ?_
  simp only [Cost.Mono.at]
  gcongr
  norm_num

theorem main_finds {n t N g s y : ℕ} (hn : n ≤ 2^N) (hN : N < 2^g) (hs : 0 < s)
    (ht : t + reserve N s g ≤ n) (lo : n < y) (hi : y ≤ 2^t) :
    ∃ G : SimpleGraph (Fin n), #(univ.filter fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n))) = y ∧
      ∀ i j : Fin n, G.Adj i j ↔ (main.run [n, y]).1.testBit (i*n+j) := by
  obtain ⟨N', s', g', m', z', H, hv⟩ := val_main hn hN hs ht lo hi
  obtain ⟨G, hG, ha⟩ := H.realizes
  refine ⟨G, hG, fun i j => ?_⟩
  change (main.run [n, y]).1 = _ at hv
  have hp : i.val*n+j.val < n*n := by
    have := Nat.mul_le_mul_right n (show i.val+1 ≤ n from i.isLt)
    rw [add_one_mul] at this; have := j.isLt; omega
  have hn : 0 < n := by have := i.isLt; omega
  rw [ha, hv, (bits_sum (n*n) fun p => matrix n y N' s' g' m' (p/n) (p%n)).2 _ hp,
    mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, add_zero]

theorem main_range : ∃ D : ℕ → ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    (0 < (D n:ℝ) ∧ |(Real.logb 2 n)^2/(2*D n) - (Real.logb 2 (Real.logb 2 n) - Real.logb 2 (Real.logb 2 (Real.logb 2 n)))| ≤ 512 ∧
      |(D n:ℝ) - (Real.logb 2 n)^2/(2*Real.logb 2 (Real.logb 2 n)) -
        (Real.logb 2 n)^2*Real.logb 2 (Real.logb 2 (Real.logb 2 n))/(2*(Real.logb 2 (Real.logb 2 n))^2)| ≤
        1024*(Real.logb 2 n)^2/(Real.logb 2 (Real.logb 2 n))^2) ∧
    ∀ y, n < y → y ≤ 2^(n - D n) →
    ∃ G : SimpleGraph (Fin n), #(univ.filter fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n))) = y ∧
      ∀ i j : Fin n, G.Adj i j ↔ (main.run [n, y]).1.testBit (i*n+j) := by
  refine ⟨CliqueCounts.Build.budget, ?_⟩
  have h := CliqueCounts.Window.precision (fun n => (n:ℝ) - CliqueCounts.Build.budget n) (by
    filter_upwards [CliqueCounts.endpoint_window] with n h
    exact ⟨by linarith, by linarith [h.1, h.2]⟩)
  filter_upwards [h, CliqueCounts.Build.works, CliqueCounts.Build.enough] with n h hw he
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [sub_sub_cancel] at h1 h2 h3
  refine ⟨⟨h1, h2, h3⟩, fun y lo hi => main_finds hw.1 hw.2.1 hw.2.2.1 ?_ lo hi⟩
  change n - CliqueCounts.Build.budget n + CliqueCounts.Build.budget n ≤ n
  omega

end Code
end CliqueMore
