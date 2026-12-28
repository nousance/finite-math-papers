module

public import Review.MarginHalfProof.Words
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! # Lemma 9.1 and Proposition 9.2 -/

noncomputable section
namespace MarginHalf
open Finset MarginHalf.Answer
open scoped Classical

variable {n : ℕ}

lemma card_same {α : Type*} [Fintype α] {A : α → Prop} {dA : DecidablePred A} {s : Finset α}
    (h : ∀ x, A x ↔ x ∈ s) : #{x | A x} = #s := by
  congr 1; ext x; rw [mem_filter, h]; simp

lemma bits {ι : Type*} [Fintype ι] {x : ι → Bool} {d : DecidablePred fun j => x j = true} :
    #{j | x j = true} = ∑ j, (x j).toNat := by
  rw [card_filter]
  apply sum_congr rfl; intro j _; by_cases h : x j = true <;> simp [h]

lemma reg_iff {u a c : ℕ} (Y : Fin u → Fin n → Bool) : Regular a c Y ↔ Y ∈ Sums u a fun _ => c := by
  rw [mem_sums, funext_iff]
  unfold Regular cols
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · rw [bits]
  · rw [bits (x := fun i => Y i j)]

lemma F_eq {a u h : ℕ} (hu : u = h + h) : F (a + a) u = #(Sums u a fun _ : Fin (a + a) => h) := by
  subst hu
  unfold F
  rw [show (a + a) / 2 = a by omega, show (h + h) / 2 = h by omega]
  exact card_same reg_iff

lemma pr_eq {u a c : ℕ} (E : (Fin u → Fin n → Bool) → Prop) :
    Answer.pr u n a c E = (#{Y ∈ Sums u a (fun _ : Fin n => c) | E Y} : ℝ) / #(Sums u a fun _ : Fin n => c) := by
  unfold Answer.pr
  congr 1
  · refine congrArg _ (card_same fun Y => ?_)
    rw [mem_filter, reg_iff]
  · exact congrArg _ (card_same reg_iff)

lemma F_pos {a h : ℕ} : 0 < #(Sums (h + h) a fun _ : Fin (a + a) => h) := by
  apply Nat.pos_of_ne_zero
  intro h0
  have := many h a
  rw [h0, mul_zero] at this
  have : 0 < (a + a).choose a ^ (h + h) := pow_pos (Nat.choose_pos (by omega)) _
  omega

theorem Answer.counts {n u : ℕ} (hn : Even n) (hu : Even u) (_ : 2 ≤ u) (_ : u ≤ n) :
    (n.choose (n / 2) : ℝ) ^ u * ((u : ℝ) / 2 + 1) ^ (-n : ℤ) ≤ F n u ∧ (F n u : ℝ) ≤ (n.choose (n / 2) : ℝ) ^ u := by
  obtain ⟨a, rfl⟩ := hn
  obtain ⟨h, rfl⟩ := hu
  rw [F_eq rfl, show (a + a) / 2 = a by omega]
  constructor
  · have := many h a
    have e : (((h + h : ℕ) : ℝ) / 2 + 1) = h + 1 := by push_cast; ring
    rw [e, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm (#_ : ℝ)]
    exact_mod_cast this
  · exact_mod_cast few (h + h) a _

theorem Answer.fewer {n m k : ℕ} (hn : Even n) (hm : Even m) (_ : m ≤ n) (hk : 2 ≤ m - 2 * k) :
    F n m ≤ n.choose (n / 2) ^ (2 * k) * F n (m - 2 * k) := by
  obtain ⟨a, rfl⟩ := hn
  obtain ⟨h', rfl⟩ := hm
  obtain ⟨h, rfl⟩ : ∃ h, h' = k + h := ⟨h' - k, by omega⟩
  have e : k + h + (k + h) - 2 * k = h + h := by omega
  have e' : k + h + (k + h) = 2 * k + (h + h) := by omega
  rw [e, F_eq (u := h + h) (h := h) rfl, show (a + a) / 2 = a by omega, e', F_eq (h := k + h) (by omega)]
  exact remove (2 * k) h a _

lemma power_swap {n u : ℕ} (h0 : 0 < u) (h : u ≤ n) : ((n : ℝ) + 1) ^ u ≤ ((u : ℝ) + 1) ^ n := by
  have ur : (0 : ℝ) < u := by exact_mod_cast h0
  have p : (1 : ℝ) ≤ n / u := by rw [le_div_iff₀ ur, one_mul]; exact_mod_cast h
  have B := one_add_mul_self_le_rpow_one_add (s := u) (by linarith) p
  have e : (n : ℝ) / u * u = n := by field_simp
  rw [e] at B
  calc ((n : ℝ) + 1) ^ u ≤ ((1 + (u : ℝ)) ^ ((n : ℝ) / u)) ^ u := by gcongr; linarith
    _ = _ := by
      rw [← Real.rpow_natCast ((1 + (u : ℝ)) ^ ((n : ℝ) / u)), ← Real.rpow_mul (by positivity), e, Real.rpow_natCast,
        add_comm]

lemma two_pow_le (a : ℕ) : (2 : ℝ) ^ (a + a) ≤ ((a + a : ℕ) + 1 : ℝ) * ((a + a).choose a : ℝ) := by
  have := Nat.four_pow_le_two_mul_add_one_mul_centralBinom a
  rw [Nat.centralBinom, show 2 * a = a + a by ring, show 4 = 2 * 2 from rfl, mul_pow, ← pow_add] at this
  exact_mod_cast this

lemma choose_le_two (n a : ℕ) : (n.choose a : ℝ) ≤ 2 ^ n := by
  by_cases h : a ≤ n
  · have : n.choose a ≤ ∑ m ∈ range (n + 1), n.choose m :=
      single_le_sum (f := fun m => n.choose m) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
    rw [Nat.sum_range_choose] at this
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; push_cast; positivity

theorem Answer.fair_cost {n u : ℕ} (hn : Even n) (hu : Even u) (h2 : 2 ≤ u) (h : u ≤ n) :
    ((n : ℝ) + 1) ^ (-u : ℤ) * ((u : ℝ) / 2 + 1) ^ (-n : ℤ) ≤ (F n u : ℝ) / 2 ^ (u * n) ∧
    ((u : ℝ) + 1) ^ (-(2 * n) : ℤ) ≤ ((n : ℝ) + 1) ^ (-u : ℤ) * ((u : ℝ) / 2 + 1) ^ (-n : ℤ) := by
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right (Answer.counts hn hu h2 h).1 (by positivity))
    obtain ⟨a, rfl⟩ := hn
    rw [show (a + a) / 2 = a by omega, mul_div_right_comm]
    gcongr
    rw [zpow_neg, zpow_natCast, mul_comm u, pow_mul, ← div_pow, ← inv_pow]
    gcongr
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := two_pow_le a
    push_cast at this ⊢; linarith
  · have s := power_swap (n := n) (u := u) (by omega) h
    have ur : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    rw [zpow_neg, zpow_neg, zpow_neg, ← mul_inv, zpow_natCast, zpow_natCast]
    apply inv_anti₀ (by positivity)
    calc _ ≤ ((u : ℝ) + 1) ^ n * ((u : ℝ) + 1) ^ n := by gcongr; linarith
      _ = _ := by rw [← pow_add, ← two_mul]; norm_cast

lemma deficiency_iff {m : ℕ} (Y : Fin m → Fin n → Bool) (k : ℕ) (hk : k ≤ m) :
    k ≤ deficiency Y ↔ (mat Y).rank + k ≤ m := by
  unfold deficiency mat
  have := Matrix.rank_le_height (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0)
  omega

theorem Answer.half_tail {n m k : ℕ} (hn : Even n) (hm : Even m) (_ : m ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ m - 2) :
    (n.choose (n / 2) : ℝ) ^ (-k : ℤ) ≤ pr m n (n / 2) (m / 2) (fun Y => k ≤ deficiency Y) := by
  obtain ⟨a, rfl⟩ := hn
  obtain ⟨h', rfl⟩ := hm
  obtain ⟨h, t, j, h0, e1, e2, jt⟩ : ∃ h t j, 0 < h ∧ h' = t + h ∧ k + j = t + t ∧ j ≤ t :=
    ⟨max 1 (h' - k), h' - max 1 (h' - k), (h' - max 1 (h' - k)) + (h' - max 1 (h' - k)) - k,
      by omega, by omega, by omega, by omega⟩
  have em : h' + h' = t + t + (h + h) := by omega
  have ec : (h' + h') / 2 = t + h := by omega
  rw [ec, show (a + a) / 2 = a by omega]
  clear ec
  rw [em, pr_eq]
  set b := (a + a).choose a with hb
  have b0 : (0 : ℝ) < b := by exact_mod_cast Nat.choose_pos (by omega : a ≤ a + a)
  have p1 := pairs_count (a := a) h0 jt
  have p2 := remove (t + t) h a fun _ => t + h
  have F0 := F_pos (a := a) (h := h)
  have G0 : 0 < #(Sums (t + t + (h + h)) a fun _ : Fin (a + a) => t + h) := by
    have := F_pos (a := a) (h := t + h)
    rwa [show t + h + (t + h) = t + t + (h + h) by omega] at this
  have sub : #{X ∈ Sums (t + t + (h + h)) a (fun _ : Fin (a + a) => t + h) | (mat X).rank ≤ h + h + j} ≤
      #{X ∈ Sums (t + t + (h + h)) a (fun _ : Fin (a + a) => t + h) | k ≤ deficiency X} := by
    apply card_le_card
    intro X hX
    obtain ⟨x1, x2⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨x1, (deficiency_iff X k (by omega)).2 (by omega)⟩
  have p3 : (#(Sums (h + h) a fun _ : Fin (a + a) => h) : ℝ) * b ^ j ≤
      #{X ∈ Sums (t + t + (h + h)) a (fun _ : Fin (a + a) => t + h) | k ≤ deficiency X} := by
    exact_mod_cast p1.trans sub
  have p4 : (#(Sums (t + t + (h + h)) a fun _ : Fin (a + a) => t + h) : ℝ) ≤
      b ^ (t + t) * #(Sums (h + h) a fun _ : Fin (a + a) => h) := by exact_mod_cast p2
  rw [le_div_iff₀ (by exact_mod_cast G0), zpow_neg, zpow_natCast]
  refine le_trans ?_ (p3.trans (le_of_eq (by congr!)))
  calc _ ≤ ((b : ℝ) ^ k)⁻¹ * (b ^ (t + t) * #(Sums (h + h) a fun _ : Fin (a + a) => h)) := by gcongr
    _ = _ := by rw [← e2, pow_add]; field_simp

end MarginHalf
