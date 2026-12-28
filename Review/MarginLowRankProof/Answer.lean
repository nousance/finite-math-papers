module

public import Review.MarginLowRankProof.Finite
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! # Tables of low rank: the statements -/

noncomputable section
namespace MarginLowRank.Answer
open Finset Matrix
open scoped Classical

def Regular {m n : ℕ} (a c : ℕ) (Y : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | Y i j = true} = a) ∧ ∀ j, #{i | Y i j = true} = c

def deficiency {m n : ℕ} (Y : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank

def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{Y : Fin m → Fin n → Bool | Regular a c Y ∧ E Y} : ℝ) /
    #{Y : Fin m → Fin n → Bool | Regular a c Y}

def minRank (m n a c : ℕ) : ℕ :=
  sInf {r | ∃ Y : Fin m → Fin n → Bool, Regular a c Y ∧
    (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank = r}

def bufferSize (η : ℝ) (M : ℕ) : ℕ := 3 * ⌈2 / η⌉₊ + (⌈2 / η⌉₊ + 1) * Nat.log 2 M

lemma reg_same {m n : ℕ} (a c : ℕ) (Y : Fin m → Fin n → Bool) : Regular a c Y ↔ Reg a c Y := by
  simp only [Regular, Reg, sum_ind]

lemma ceil_ok {η : ℝ} (hη : 0 < η) : 2 ≤ (⌈2 / η⌉₊ : ℝ) * η := by
  have := Nat.le_ceil (2 / η)
  rwa [div_le_iff₀ hη] at this

lemma weight_pos {η p : ℝ} {n a : ℕ} (hη : 0 < η) (h1 : η ≤ p) (h2 : p ≤ 1 - η) (hn : 0 < n)
    (ha : (a : ℝ) = p * n) : 0 < a ∧ a < n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < a := by
    rw [ha]; have : 0 < p := by linarith
    positivity
  have h : (a : ℝ) < n := by rw [ha]; nlinarith
  exact ⟨by exact_mod_cast this, by exact_mod_cast h⟩

theorem buffer {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {M n a : ℕ} (hn : 0 < n) (ha : (a : ℝ) = p * n) (t : Fin n → ℕ) (ht : ∀ j, t j ≤ M)
    (hs : ∑ j, t j = M * a)
    (room : (η * M - 2) * n ≤ ((∑ j, min (t j) (M - t j) : ℕ) : ℝ)) :
    ∃ Y : Fin M → Fin n → Bool, (∀ i, #{j | Y i j = true} = a) ∧
      (∀ j, #{i | Y i j = true} = t j) ∧ #(univ.image Y) ≤ bufferSize η M := by
  obtain ⟨a0, an⟩ := weight_pos hη h1 h2 hn ha
  obtain ⟨Q, q1, q2, q3⟩ := buffer_table hη hη1 (ceil_ok hη) a0 an t ht (by rw [hs, Nat.mul_comm]) room
  exact ⟨Q, fun i => (sum_ind _).trans (q1 i), fun j => (sum_ind _).trans (q2 j), q3⟩

lemma exists_few {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {m n a c : ℕ} (hn : 0 < n) (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) :
    ∃ Y : Table m n, Reg a c Y ∧ #(univ.image Y) ≤ bufferSize η m := by
  obtain ⟨a0, an⟩ := weight_pos hη h1 h2 hn ha
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have cm : c ≤ m := by
    have : (c : ℝ) ≤ m := by
      rw [hc]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    exact_mod_cast this
  have tot : ∑ _j : Fin n, c = a * m := by
    have : ((n * c : ℕ) : ℝ) = (a * m : ℕ) := by push_cast; rw [ha, hc]; ring
    simpa using (by exact_mod_cast this : n * c = a * m)
  obtain ⟨Q, q1, q2, q3⟩ := buffer_table hη hη1 (ceil_ok hη) a0 an (fun _ => c) (fun _ => cm) tot
    (room_near h1 h2 _ (fun _ => cm) (fun j => by rw [hc]; simp))
  exact ⟨Q, ⟨q1, q2⟩, q3⟩

lemma attained {m n a c : ℕ} (h : ∃ Y : Table m n, Reg a c Y) :
    ∃ Y : Table m n, Reg a c Y ∧ (real Y).rank = minRank m n a c := by
  obtain ⟨Y, hY⟩ := h
  have := Nat.sInf_mem (s := {r | ∃ Y : Fin m → Fin n → Bool, Regular a c Y ∧
    (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank = r}) ⟨_, Y, (reg_same _ _ _).2 hY, rfl⟩
  obtain ⟨Z, z1, z2⟩ := this
  exact ⟨Z, (reg_same _ _ _).1 z1, z2⟩

lemma minRank_le_rank {m n a c : ℕ} (Y : Table m n) (h : Reg a c Y) :
    minRank m n a c ≤ (real Y).rank :=
  Nat.sInf_le (m := (real Y).rank) ⟨Y, (reg_same _ _ _).2 h, rfl⟩

theorem minRank_log {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {m n a c : ℕ} (hn : 0 < n) (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) :
    minRank m n a c ≤ bufferSize η m := by
  obtain ⟨Y, h, h'⟩ := exists_few hη hη1 h1 h2 (m := m) hn ha hc
  exact (minRank_le_rank Y h).trans ((rank_le_rows Y).trans h')

theorem minRank_period {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {m n a c s b : ℕ} (hb : 0 < b) (cop : s.Coprime b) (hp : p = s / b)
    (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) :
    minRank m n a c ≤ bufferSize η b := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have dv : ∀ x N : ℕ, (x : ℝ) = p * N → ∃ h, N = h * b ∧ x = h * s := by
    intro x N hx
    rw [hp] at hx
    have e : x * b = s * N := by
      have : (x : ℝ) * b = s * N := by rw [hx]; field_simp
      exact_mod_cast this
    have : b ∣ N := cop.symm.dvd_of_dvd_mul_left ⟨x, by rw [← e, Nat.mul_comm]⟩
    obtain ⟨h, rfl⟩ := this
    refine ⟨h, Nat.mul_comm _ _, ?_⟩
    have : b * x = b * (h * s) := by rw [Nat.mul_comm b x, e]; ring
    exact Nat.eq_of_mul_eq_mul_left hb this
  obtain ⟨g, rfl, rfl⟩ := dv a n ha
  obtain ⟨h, rfl, rfl⟩ := dv c m hc
  have hs : (s : ℝ) = p * b := by rw [hp]; field_simp
  obtain ⟨Q, hQ, few⟩ := exists_few hη hη1 h1 h2 (m := b) hb hs hs
  let Y : Table (h * b) (g * b) := fun i j => Q (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
  have hY : Reg (g * s) (h * s) Y := by
    constructor
    · intro i
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Y, Equiv.symm_apply_apply, hQ.1]
      simp
    · intro j
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Y, Equiv.symm_apply_apply, hQ.2]
      simp
  refine (minRank_le_rank Y hY).trans ((rank_le_rows Y).trans (le_trans ?_ few))
  have : univ.image Y ⊆ (univ.image Q).image fun x j => x (finProdFinEquiv.symm j).2 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact mem_image.2 ⟨Q (finProdFinEquiv.symm i).2, mem_image_of_mem _ (mem_univ _), rfl⟩
  exact (card_le_card this).trans card_image_le

theorem finite_lower {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {m n a c k M : ℕ} (hm : 0 < m) (hmn : m ≤ n) (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m)
    (hk : k ≤ m - minRank m n a c) (hM : k < M) (hB : bufferSize η M ≤ M - k)
    (hex : ¬(m = 4 ∧ n = 4 ∧ p = 1 / 2)) :
    ((n.choose a : ℝ) ^ min m M)⁻¹ ≤ pr m n a c (fun Y => k ≤ deficiency Y) ∧
    ((n.choose a : ℝ) ^ min m M)⁻¹ / ((m + 1) * (m * n) ^ (2 * m)) ≤
      pr m n a c (fun Y => deficiency Y = k) := by
  have hn : 0 < n := by omega
  obtain ⟨Y₀, r0, -⟩ := exists_few hη hη1 h1 h2 (m := m) hn ha hc
  obtain ⟨Y₁, r1, r2⟩ := attained ⟨Y₀, r0⟩
  have T := tail_count hη hη1 h1 h2 (ceil_ok hη) hn ha hc hM hB ⟨Y₁, r1, by rw [r2]; exact hk⟩
  have S := switch_count (s := m) hm hmn ha hc (by linarith) (by linarith : p < 1)
    (show k ≤ m by omega) hex
  have pos : 0 < #{Y : Table m n | Reg a c Y} := card_pos.2 ⟨Y₀, by simpa using r0⟩
  have an := weight_pos hη h1 h2 hn ha
  have ch : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos an.2.le
  have S' : #{Y : Table m n | Reg a c Y ∧ k ≤ m - (real Y).rank} ≤
      (m + 1) * (m * n) ^ (2 * m) * #{Y : Table m n | Reg a c Y ∧ m - (real Y).rank = k} := by
    refine le_trans (card_le_card ?_) S
    intro Y hY
    simp only [mem_filter, mem_univ, true_and] at hY ⊢
    exact ⟨hY.1, hY.2, by omega⟩
  have e1 : pr m n a c (fun Y => k ≤ deficiency Y) =
      (#{Y : Table m n | Reg a c Y ∧ k ≤ m - (real Y).rank} : ℝ) / #{Y : Table m n | Reg a c Y} := by
    unfold pr; simp only [reg_same]; rfl
  have e2 : pr m n a c (fun Y => deficiency Y = k) =
      (#{Y : Table m n | Reg a c Y ∧ m - (real Y).rank = k} : ℝ) / #{Y : Table m n | Reg a c Y} := by
    unfold pr; simp only [reg_same]; rfl
  have pr0 : (0 : ℝ) < #{Y : Table m n | Reg a c Y} := by exact_mod_cast pos
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have first : ((n.choose a : ℝ) ^ min m M)⁻¹ ≤ pr m n a c (fun Y => k ≤ deficiency Y) := by
    rw [e1, le_div_iff₀ pr0, inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast T
  refine ⟨first, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  refine first.trans ?_
  rw [e1, e2, div_mul_eq_mul_div]
  gcongr
  rw [mul_comm]
  exact_mod_cast S'

theorem exact_from_tail {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {m n a c k : ℕ} (hm : 0 < m) (hmn : m ≤ n) (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m)
    (hk : 0 < k) (hex : ¬(m = 4 ∧ n = 4 ∧ p = 1 / 2)) :
    (pr m n a c (fun Y => k ≤ deficiency Y) - pr m n a c (fun Y => 2 * k ≤ deficiency Y)) /
      (k * (m * n) ^ (2 * k)) ≤ pr m n a c (fun Y => deficiency Y = k) := by
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have kr : (0 : ℝ) < k := by exact_mod_cast hk
  have cp : 0 ≤ pr m n a c (fun Y => deficiency Y = k) := by unfold pr; positivity
  by_cases km : k ≤ m
  swap
  · have z : ∀ l, k ≤ l → pr m n a c (fun Y => l ≤ deficiency Y) = 0 := by
      intro l hl
      unfold pr
      have none : ∀ Y : Fin m → Fin n → Bool, ¬ (Regular a c Y ∧ l ≤ deficiency Y) := by
        rintro Y ⟨-, h⟩
        unfold deficiency at h; omega
      simp [none]
    rw [z k le_rfl, z (2 * k) (by omega)]; simpa using cp
  have S := switch_count (s := k - 1) hm hmn ha hc hp hp1 km hex
  have sub : #{Y : Table m n | Reg a c Y ∧ k ≤ m - (real Y).rank} ≤
      #{Y : Table m n | Reg a c Y ∧ k ≤ m - (real Y).rank ∧ m - (real Y).rank ≤ k + (k - 1)} +
      #{Y : Table m n | Reg a c Y ∧ 2 * k ≤ m - (real Y).rank} := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro Y hY
    simp only [mem_filter, mem_univ, true_and, mem_union] at hY ⊢
    by_cases h : 2 * k ≤ m - (real Y).rank
    · exact Or.inr ⟨hY.1, h⟩
    · exact Or.inl ⟨hY.1, hY.2, by omega⟩
  have e1 : ∀ l, pr m n a c (fun Y => l ≤ deficiency Y) =
      (#{Y : Table m n | Reg a c Y ∧ l ≤ m - (real Y).rank} : ℝ) / #{Y : Table m n | Reg a c Y} := by
    intro l; unfold pr; simp only [reg_same]; rfl
  have e2 : pr m n a c (fun Y => deficiency Y = k) =
      (#{Y : Table m n | Reg a c Y ∧ m - (real Y).rank = k} : ℝ) / #{Y : Table m n | Reg a c Y} := by
    unfold pr; simp only [reg_same]; rfl
  have mn1 : 1 ≤ m * n := Nat.mul_pos hm (by omega)
  have S2 : #{Y : Table m n | Reg a c Y ∧ k ≤ m - (real Y).rank ∧ m - (real Y).rank ≤ k + (k - 1)} ≤
      k * (m * n) ^ (2 * k) * #{Y : Table m n | Reg a c Y ∧ m - (real Y).rank = k} := by
    refine S.trans ?_
    rw [show k - 1 + 1 = k by omega]
    gcongr
    omega
  rw [e1, e1, e2, div_le_iff₀ (by positivity), ← sub_div, div_mul_eq_mul_div]
  gcongr
  have : (#{Y : Table m n | Reg a c Y ∧ k ≤ m - (real Y).rank} : ℝ) ≤
      k * (m * n) ^ (2 * k) * #{Y : Table m n | Reg a c Y ∧ m - (real Y).rank = k} +
      #{Y : Table m n | Reg a c Y ∧ 2 * k ≤ m - (real Y).rank} := by
    exact_mod_cast sub.trans (Nat.add_le_add_right S2 _)
  linarith

end MarginLowRank.Answer
