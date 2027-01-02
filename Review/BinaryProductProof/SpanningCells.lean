module

public import Review.BinaryProductProof.SpanningRank
public import Review.BinaryProductProof.SpanningMargin

@[expose] public section

/-! # Symmetric tables on the occupied cells -/

noncomputable section
namespace SignProjection.Spanning.Tables

open Finset

/-- The symmetric rational tables that vanish outside the occupied cells of `T`. -/
def tables (T : List (ℕ × ℕ × ℕ)) : Submodule ℚ (ℕ → ℕ → ℚ) where
  carrier := {f | (∀ i j, f i j = f j i) ∧ ∀ i j, entry T i j = 0 → f i j = 0}
  add_mem' h k := ⟨fun i j => by simp only [Pi.add_apply]; rw [h.1, k.1],
    fun i j z => by simp only [Pi.add_apply]; rw [h.2 i j z, k.2 i j z, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' c f h := ⟨fun i j => by simp only [Pi.smul_apply]; rw [h.1],
    fun i j z => by simp only [Pi.smul_apply]; rw [h.2 i j z, smul_zero]⟩

theorem entry_mem {T : List (ℕ × ℕ × ℕ)} {i j : ℕ} (h : entry T i j ≠ 0) :
    ∃ t ∈ T, t.1 = min i j ∧ t.2.1 = max i j := by
  induction T with
  | nil => exact absurd rfl h
  | cons t T ih =>
    rw [entry] at h
    split at h
    · exact ⟨t, List.mem_cons_self, ‹_›⟩
    · obtain ⟨u, hu, e⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem _ hu, e⟩

/-- The values at the listed cells. -/
def values (T : List (ℕ × ℕ × ℕ)) : tables T →ₗ[ℚ] (Fin T.length → ℚ) where
  toFun f k := f.1 (T[k]).1 (T[k]).2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem values_injective (T : List (ℕ × ℕ × ℕ)) : Function.Injective (values T) := by
  refine (injective_iff_map_eq_zero _).mpr fun f h => Subtype.ext ?_
  funext i j
  change f.1 i j = 0
  by_cases z : entry T i j = 0
  · exact f.2.2 i j z
  · obtain ⟨t, ht, e1, e2⟩ := entry_mem z
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    have v : f.1 (T[k]).1 (T[k]).2.1 = 0 := congrFun h ⟨k, hk⟩
    rw [e1, e2] at v
    rcases le_total i j with l | l
    · rwa [min_eq_left l, max_eq_right l] at v
    · rw [min_eq_right l, max_eq_left l] at v
      rw [f.2.1, v]

instance (T : List (ℕ × ℕ × ℕ)) : FiniteDimensional ℚ (tables T) :=
  FiniteDimensional.of_injective _ (values_injective T)

theorem tables_dim (T : List (ℕ × ℕ × ℕ)) : Module.finrank ℚ (tables T) ≤ T.length := by
  simpa using LinearMap.finrank_le_finrank_of_injective (values_injective T)

/-- The occupied cells contain the staircase with row ends `W`, which contains the cells `B`. -/
def covers (d : ℕ) (T : List (ℕ × ℕ × ℕ)) (W : List ℕ) (B : List (ℕ × ℕ)) : Bool :=
  ((List.range W.length).all fun s => Nat.ble (W.getD (s+1) 0) (W.getD s 0) &&
    (List.range (W.getD s 0 + 1)).all fun x => Nat.blt x (d+s) || !Nat.beq (entry T (d+s) x) 0) &&
  B.all fun c => Nat.ble c.1 c.2 && Nat.blt c.1 W.length && Nat.ble (d+c.2) (W.getD c.1 0)

theorem entry_symm (T : List (ℕ × ℕ × ℕ)) (i j : ℕ) : entry T i j = entry T j i := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [entry, entry, ih, min_comm, max_comm]

theorem covers_sound {d : ℕ} {T : List (ℕ × ℕ × ℕ)} {W : List ℕ} {B : List (ℕ × ℕ)}
    (h : covers d T W B = true) {c : ℕ × ℕ} (hc : c ∈ B) {i j : ℕ} (hi : d ≤ i) (hi' : i ≤ d+c.1)
    (hj : d ≤ j) (hj' : j ≤ d+c.2) : entry T i j ≠ 0 := by
  rw [covers, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h2 := h2 c hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.ble_eq] at h2
  obtain ⟨⟨st, sl⟩, tw⟩ := h2
  have step : ∀ s < W.length, W.getD (s+1) 0 ≤ W.getD s 0 ∧
      ∀ x ≤ W.getD s 0, d+s ≤ x → entry T (d+s) x ≠ 0 := by
    intro s hs
    have h := h1 s (List.mem_range.mpr hs)
    rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
    refine ⟨h.1, fun x hx le => ?_⟩
    have h := h.2 x (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    rcases h with h | h
    · omega
    · exact fun e => by rw [e] at h; exact absurd h (by decide)
  have down : ∀ k s, s + k < W.length → W.getD (s+k) 0 ≤ W.getD s 0 := by
    intro k
    induction k with
    | zero => intro s _; exact le_rfl
    | succ k ih => intro s hs; exact ((step (s+k) (by omega)).1).trans (ih s (by omega))
  have main : ∀ x y, d ≤ x → x ≤ d+c.1 → x ≤ y → y ≤ d+c.2 → entry T x y ≠ 0 := by
    intro x y h1 h2 h3 h4
    have e := down (c.1-(x-d)) (x-d) (by omega)
    rw [show x-d+(c.1-(x-d)) = c.1 by omega] at e
    have := (step (x-d) (by omega)).2 y (by omega) (by omega)
    rwa [show d+(x-d) = x by omega] at this
  rcases le_total i j with l | l
  · exact main i j hi hi' l hj'
  · rw [entry_symm]
    exact main j i hj (by omega) l (by omega)

theorem bit_support {d s i : ℕ} (h : bit d s i ≠ 0) : d ≤ i ∧ i ≤ d+s := by
  rw [bit] at h
  split at h
  · refine ⟨‹_›, ?_⟩
    by_contra no
    rw [Nat.choose_eq_zero_of_lt (by omega)] at h
    simp at h
  · exact absurd rfl h

theorem shape_mem {d : ℕ} {T : List (ℕ × ℕ × ℕ)} {W : List ℕ} {B : List (ℕ × ℕ)}
    (h : covers d T W B = true) : ∀ c ∈ B, shape d c ∈ tables T := by
  intro c hc
  have away : ∀ i j, entry T i j = 0 → atom d c.1 c.2 i j = 0 := by
    intro i j z
    by_contra no
    obtain ⟨a, b⟩ := bit_support (left_ne_zero_of_mul no)
    obtain ⟨a', b'⟩ := bit_support (right_ne_zero_of_mul no)
    exact covers_sound h hc a b a' b' z
  have swap : ∀ s t i j, atom d s t i j = atom d t s j i := fun s t i j => mul_comm _ _
  rw [shape]
  split
  · next e =>
    refine ⟨fun i j => ?_, away⟩
    rw [swap c.1 c.2 i j, ← e]
  · refine ⟨fun i j => ?_, fun i j z => ?_⟩
    · simp only [Pi.add_apply]
      rw [swap c.1 c.2 i j, swap c.2 c.1 i j, add_comm]
    · simp only [Pi.add_apply]
      rw [away i j z, swap c.2 c.1 i j, away j i (by rwa [entry_symm]), add_zero]

end SignProjection.Spanning.Tables
