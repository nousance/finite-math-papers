module

public import Review.CliqueTopologyProof.Basic
public import Review.CliqueCountProof.CliqueInterval
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

/-! # The runs, the widths and the first missing number exist -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical Topology

/-- The largest `t` such that every integer from `a` to `t` lies in `A`. -/
def runEnd (A : Set ℕ) (a : ℕ) : ℕ := sSup {t | ∀ y, a ≤ y → y ≤ t → y ∈ A}

/-- The largest `b` such that `A` meets every residue class modulo `2^b`. -/
def width (A : Set ℕ) : ℕ := sSup {b | ∀ y : ℕ, ∃ x ∈ A, x ≡ y [MOD 2^b]}

/-- The least integer `k ≥ 2` that is not the number of open sets of a topology on `n` points. -/
def firstMissing (n : ℕ) : ℕ := sInf {k | 2 ≤ k ∧ k ∉ T n}

theorem T_finite (n : ℕ) : (T n).Finite := by
  refine ((Set.finite_Iic (2^n))).subset ?_
  rintro k ⟨t, rfl⟩
  refine Set.mem_Iic.mpr ((Set.ncard_le_card _).trans_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

theorem T₀_finite (n : ℕ) : (T₀ n).Finite :=
  (T_finite n).subset fun _ ⟨t, _, h⟩ => ⟨t, h⟩

section
variable {A : Set ℕ} {a : ℕ}

theorem run_greatest (hA : A.Finite) (ha : a ∈ A) :
    IsGreatest {t | ∀ y, a ≤ y → y ≤ t → y ∈ A} (runEnd A a) := by
  obtain ⟨B, hB⟩ := hA.bddAbove
  have bdd : BddAbove {t | ∀ y, a ≤ y → y ≤ t → y ∈ A} := by
    refine ⟨B, fun t ht => ?_⟩
    rcases Nat.lt_or_ge t a with h | h
    · exact h.le.trans (hB ha)
    · exact hB (ht t h le_rfl)
  have mem : a ∈ {t | ∀ y, a ≤ y → y ≤ t → y ∈ A} := fun y h1 h2 => by
    rwa [le_antisymm h2 h1]
  exact ⟨Nat.sSup_mem ⟨a, mem⟩ bdd, fun t ht => le_csSup bdd ht⟩

/-- A set that meets all residue classes modulo `2^b` has at least `2^b` elements. -/
theorem residues_card (hA : A.Finite) {b : ℕ} (h : ∀ y : ℕ, ∃ x ∈ A, x ≡ y [MOD 2^b]) :
    2^b ≤ A.ncard := by
  rw [Set.ncard_eq_toFinset_card A hA]
  refine le_trans ?_ (card_image_le (f := fun x => x % 2^b))
  refine (card_range (2^b)).symm.le.trans (card_le_card fun y hy => ?_)
  obtain ⟨x, hx, hxy⟩ := h y
  exact mem_image.mpr ⟨x, hA.mem_toFinset.mpr hx, Eq.trans hxy (Nat.mod_eq_of_lt (mem_range.mp hy))⟩

theorem width_greatest (hA : A.Finite) (ha : a ∈ A) :
    IsGreatest {b | ∀ y : ℕ, ∃ x ∈ A, x ≡ y [MOD 2^b]} (width A) := by
  have bdd : BddAbove {b | ∀ y : ℕ, ∃ x ∈ A, x ≡ y [MOD 2^b]} :=
    ⟨A.ncard, fun b hb => Nat.lt_two_pow_self.le.trans (residues_card hA hb)⟩
  exact ⟨Nat.sSup_mem ⟨0, fun y => ⟨a, ha, by simp [Nat.ModEq, Nat.mod_one]⟩⟩ bdd,
    fun b hb => le_csSup bdd hb⟩

end

/-- A chain gives the least element of `T₀(n)`. -/
theorem T₀_least (n : ℕ) : IsLeast (T₀ n) (n+1) := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [T₀_eq]
    exact ⟨_, chain_count n⟩
  · rw [T₀_eq] at hk
    obtain ⟨P, rfl⟩ := hk
    have h : insert ∅ (Set.range fun x : Fin n => ({x} : Set (Fin n))) ⊆
        {S : Set (Fin n) | IsAntichain P.le S} := by
      rintro S (rfl | ⟨x, rfl⟩)
      · exact IsAntichain.empty
      · exact IsAntichain.singleton
    have h := Set.ncard_le_ncard h (Set.toFinite _)
    rwa [Set.ncard_insert_of_notMem (by simp), Set.ncard_range_of_injective (Set.singleton_injective),
      Nat.card_eq_fintype_card, Fintype.card_fin] at h

theorem T_least {n : ℕ} (hn : 1 ≤ n) : IsLeast (T n) 2 :=
  ⟨T_sup hn (.inr ⟨le_rfl, by omega⟩), fun _ hk => two_le hn hk⟩

theorem first_least (n : ℕ) : IsLeast {k | 2 ≤ k ∧ k ∉ T n} (firstMissing n) := by
  obtain ⟨B, hB⟩ := (T_finite n).bddAbove
  have ne : {k | 2 ≤ k ∧ k ∉ T n}.Nonempty :=
    ⟨B+2, by omega, fun h => absurd (hB h) (by omega)⟩
  exact ⟨Nat.sInf_mem ne, fun k hk => Nat.sInf_le hk⟩

theorem first_eq {n : ℕ} (hn : 1 ≤ n) : firstMissing n = runEnd (T n) 2 + 1 := by
  have run := run_greatest (T_finite n) (T_least hn).1
  refine (first_least n).unique ⟨⟨?_, fun h => ?_⟩, fun k hk => ?_⟩
  · have := run.2 (show 2 ∈ _ from fun y h1 h2 => by rw [le_antisymm h2 h1]; exact (T_least hn).1)
    omega
  · have : runEnd (T n) 2 + 1 ≤ runEnd (T n) 2 := run.2 fun y h1 h2 => by
      rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
      · exact run.1 y h1 (by omega)
      · exact h
    omega
  · by_contra! h
    exact hk.2 (run.1 k hk.1 (by omega))

/-- The four numbers of the paper and the first missing number exist. -/
theorem readings {n : ℕ} (hn : 1 ≤ n) :
    (IsLeast (T₀ n) (n+1) ∧
      IsGreatest {t | ∀ y, n+1 ≤ y → y ≤ t → y ∈ T₀ n} (runEnd (T₀ n) (n+1)) ∧
      IsGreatest {b | ∀ y : ℕ, ∃ x ∈ T₀ n, x ≡ y [MOD 2^b]} (width (T₀ n))) ∧
    (IsLeast (T n) 2 ∧
      IsGreatest {t | ∀ y, 2 ≤ y → y ≤ t → y ∈ T n} (runEnd (T n) 2) ∧
      IsGreatest {b | ∀ y : ℕ, ∃ x ∈ T n, x ≡ y [MOD 2^b]} (width (T n))) ∧
    IsLeast {k | 2 ≤ k ∧ k ∉ T n} (firstMissing n) ∧ firstMissing n = runEnd (T n) 2 + 1 :=
  ⟨⟨T₀_least n, run_greatest (T₀_finite n) (T₀_least n).1, width_greatest (T₀_finite n) (T₀_least n).1⟩,
    ⟨T_least hn, run_greatest (T_finite n) (T_least hn).1, width_greatest (T_finite n) (T_least hn).1⟩,
    first_least n, first_eq hn⟩

end CliqueTopology
