module

public import Review.CubeSectionArityProof.Ones
public import Mathlib.Tactic

@[expose] public section
/-! # Carries -/

noncomputable section
namespace CubeStrict
open Finset FiniteMath.Verification.CubeSectionArity.ArityProof
open scoped Classical

/-- The digits of `α` through place `E` have more than `T` ones, or `α` terminates there. -/
def Cut (α : ℝ) (E T : ℕ) : Prop := T + 1 ≤ ones ⌊α * 2^E⌋₊ ∨ ∃ n : ℕ, α * 2^E = n

lemma ones_div (x T : ℕ) : ones (x / 2^T) ≤ ones x := by
  induction T with
  | zero => simp
  | succ T ih =>
    refine le_trans ?_ ih
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have h := ones_step (x/2^T/2) (x/2^T%2) (Nat.mod_lt _ (by norm_num))
    rw [Nat.mod_add_div] at h
    omega

lemma floor_shift (α : ℝ) (E T : ℕ) : ⌊α * 2^E⌋₊ = ⌊α * 2^(E+T)⌋₊ / 2^T := by
  have h : α * 2^(E+T) = (α * 2^E) * ((2^T : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
  rw [h, Nat.mul_cast_floor_div_cancel (by positivity)]

lemma Cut.mono {α : ℝ} {E E' T : ℕ} (h : Cut α E T) (hE : E ≤ E') : Cut α E' T := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hE
  rcases h with h | ⟨n, hn⟩
  · left; rw [floor_shift α E d] at h; exact h.trans (ones_div _ _)
  · right; refine ⟨n * 2^d, ?_⟩; push_cast; rw [← hn, pow_add]; ring

lemma ones_add (s n : ℕ) : ones (s + n) ≤ ones s + n := by
  induction n with
  | zero => simp
  | succ n ih => have := ones_succ (s+n); rw [← add_assoc]; omega

lemma ones_sum {β : Type*} (R : Finset β) (f : β → ℕ) : ones (∑ x ∈ R, 2^f x) ≤ #R := by
  induction R using Finset.induction_on with
  | empty => simp [ones]
  | insert x R hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, add_comm]
    exact (ones_add_pow _ _).trans (by omega)

lemma ones_pred (T n : ℕ) (hn : 1 ≤ n) : T ≤ ones (n * 2^T - 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 : 1 ≤ n * 2^T := Nat.mul_pos hn (by positivity)
    have h : n * 2^(T+1) - 1 = 1 + 2 * (n * 2^T - 1) := by rw [pow_succ, ← mul_assoc]; omega
    rw [h, ones_step _ 1 (by norm_num)]; omega

/-- Small terms cannot carry a sum from below `α` to `α`. -/
lemma no_carry {α : ℝ} {E T s d : ℕ} (hc : Cut α E T) (hs : ones s + d ≤ T)
    (h : (s:ℝ) < α * 2^(E+T)) : d = 0 ∨ (s:ℝ) + d/2 < α * 2^(E+T) := by
  by_cases hd : d = 0
  · exact Or.inl hd
  right
  by_contra hcon
  push Not at hcon
  rcases hc with hc | ⟨n, hn⟩
  · rw [floor_shift α E T] at hc
    replace hc := hc.trans (ones_div _ _)
    set A := ⌊α * 2^(E+T)⌋₊ with hA
    have h1 : s ≤ A := Nat.le_floor h.le
    have h2 : (A:ℝ) ≤ α * 2^(E+T) := Nat.floor_le ((Nat.cast_nonneg s).trans h.le)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
    rw [hr] at h2 hc
    have h3 := ones_add s r
    have h4 : (2*r : ℝ) ≤ d := by push_cast at h2; linarith
    have h5 : 2*r ≤ d := by exact_mod_cast h4
    omega
  · have e : α * 2^(E+T) = ((n * 2^T : ℕ) : ℝ) := by push_cast; rw [← hn, pow_add]; ring
    rw [e] at h hcon
    have h1 : s < n * 2^T := by exact_mod_cast h
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h; · simp at h1
      exact h
    have h2 := ones_pred T n hn1
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show s ≤ n * 2^T - 1 by omega)
    have h3 := ones_add s r
    rw [hr] at h2
    have h4 : ((n * 2^T : ℕ) : ℝ) = s + r + 1 := by exact_mod_cast (by omega : n * 2^T = s + r + 1)
    rw [h4] at hcon
    have h5 : (2*r + 2 : ℝ) ≤ d := by linarith
    have h6 : 2*r + 2 ≤ d := by exact_mod_cast h5
    omega

/-- The value of a sum of inverse powers of two with the small terms described by their number. -/
lemma split_sum {β : Type*} (X : Finset β) (e : β → ℕ) (K : ℕ) :
    ∃ r : ℝ, (∑ x ∈ X, (1/2:ℝ)^e x) * 2^K = ((∑ x ∈ X.filter (e · ≤ K), 2^(K - e x) : ℕ) : ℝ) + r ∧
      r ≤ (#(X.filter (¬ e · ≤ K)) : ℝ) / 2 ∧ 0 ≤ r ∧ (0 < #(X.filter (¬ e · ≤ K)) → 0 < r) := by
  refine ⟨∑ x ∈ X.filter (¬ e · ≤ K), (1/2:ℝ)^e x * 2^K, ?_, ?_, ?_, ?_⟩
  · rw [sum_mul, ← sum_filter_add_sum_filter_not X (e · ≤ K)]
    congr 1
    push_cast
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (mem_filter.mp hx).2
    rw [hd, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  · refine le_trans (sum_le_card_nsmul _ _ (1/2:ℝ) fun x hx => ?_) (by rw [nsmul_eq_mul]; linarith)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (not_le.mp (mem_filter.mp hx).2)
    rw [hd, show K + d + 1 = K + (d + 1) by ring, pow_add, mul_right_comm, ← mul_pow]
    norm_num
    rw [pow_succ]
    have : (1/2:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · positivity
  · intro h
    exact sum_pos (fun x _ => by positivity) (card_pos.mp h)

/-- The comparison in terms of the retained sum and the number of deleted terms. -/
lemma compare_sum {α : ℝ} {E T : ℕ} (hc : Cut α E T) {β : Type*} (X : Finset β) (e : β → ℕ)
    (hX : #X ≤ T) :
    let s : ℕ := ∑ x ∈ X.filter (e · ≤ E+T), 2^(E+T - e x)
    let d := #(X.filter (¬ e · ≤ E+T))
    (∑ x ∈ X, (1/2:ℝ)^e x < α ↔ (s:ℝ) < α * 2^(E+T)) ∧
    (∑ x ∈ X, (1/2:ℝ)^e x = α ↔ d = 0 ∧ (s:ℝ) = α * 2^(E+T)) := by
  intro s d
  obtain ⟨r, h1, h2, h3, h4⟩ := split_sum X e (E+T)
  have hs : ones s + d ≤ T := by
    have : ones s ≤ _ := ones_sum (X.filter (e · ≤ E+T)) (fun x => E+T - e x)
    have h5 := card_filter_add_card_filter_not (s := X) (e · ≤ E+T)
    have h6 : #(X.filter (e · ≤ E+T)) + d = #X := h5
    omega
  have hp : (0:ℝ) < 2^(E+T) := by positivity
  have k1 : ∑ x ∈ X, (1/2:ℝ)^e x < α ↔ (s:ℝ) + r < α * 2^(E+T) := by
    rw [← h1]; exact (mul_lt_mul_iff_left₀ hp).symm
  have k2 : ∑ x ∈ X, (1/2:ℝ)^e x = α ↔ (s:ℝ) + r = α * 2^(E+T) := by
    rw [← h1]; exact (mul_left_inj' hp.ne').symm
  have h2' : r ≤ (d:ℝ)/2 := h2
  have h4' : 0 < d → 0 < r := h4
  rw [k1, k2]
  refine ⟨⟨fun h => by linarith, fun h => ?_⟩, ⟨fun h => ?_, fun ⟨hd, h⟩ => ?_⟩⟩
  · rcases no_carry hc hs h with hd | hd
    · rw [hd] at h2'; norm_num at h2'; linarith
    · linarith
  · have hd : d = 0 := by
      by_contra hd
      have h5 := h4' (Nat.pos_of_ne_zero hd)
      rcases no_carry hc hs (by linarith) with hd' | hd'
      · exact hd hd'
      · linarith
    rw [hd] at h2'; norm_num at h2'
    exact ⟨hd, by linarith⟩
  · rw [hd] at h2'; norm_num at h2'; linarith

/-- Two families that agree except at exponents beyond `E + T` compare in the same way with `α`. -/
lemma compare_congr {α : ℝ} {E T : ℕ} (hc : Cut α E T) {β : Type*} (X : Finset β) (e e' : β → ℕ)
    (hX : #X ≤ T) (h : ∀ x ∈ X, e x = e' x ∨ (E+T < e x ∧ E+T < e' x)) :
    (∑ x ∈ X, (1/2:ℝ)^e x < α ↔ ∑ x ∈ X, (1/2:ℝ)^e' x < α) ∧
    (∑ x ∈ X, (1/2:ℝ)^e x = α ↔ ∑ x ∈ X, (1/2:ℝ)^e' x = α) := by
  have h1 := compare_sum hc X e hX
  have h2 := compare_sum hc X e' hX
  have hf : X.filter (e · ≤ E+T) = X.filter (e' · ≤ E+T) :=
    filter_congr fun x hx => by have := h x hx; omega
  have hf' : X.filter (¬ e · ≤ E+T) = X.filter (¬ e' · ≤ E+T) :=
    filter_congr fun x hx => by have := h x hx; omega
  have hs : ∑ x ∈ X.filter (e · ≤ E+T), 2^(E+T - e x) = ∑ x ∈ X.filter (e' · ≤ E+T), 2^(E+T - e' x) := by
    rw [hf]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, h3⟩ := mem_filter.mp hx
    have := h x hx
    rw [show e x = e' x by omega]
  dsimp only at h1 h2
  rw [hs, hf'] at h1
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

lemma equal_small {α : ℝ} {E T : ℕ} (hc : Cut α E T) {β : Type*} (X : Finset β) (e : β → ℕ)
    (hX : #X ≤ T) (h : ∑ x ∈ X, (1/2:ℝ)^e x = α) : ∀ x ∈ X, e x ≤ E+T := by
  have h1 := ((compare_sum hc X e hX).2.mp h).1
  intro x hx
  by_contra hcon
  rw [card_eq_zero] at h1
  have : x ∈ X.filter (¬ e · ≤ E+T) := mem_filter.mpr ⟨hx, hcon⟩
  rw [h1] at this
  simp at this

end CubeStrict
