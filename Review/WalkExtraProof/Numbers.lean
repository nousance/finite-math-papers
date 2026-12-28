module

public import Review.WalkExtraProof.Recurrence

@[expose] public section

/-! # The two evaluations at p = 1/22 -/

noncomputable section
namespace FiniteMath.WalkExtra

open LazyWalk (signMass lazyMass)

def testEven (a B : ℕ) : Bool := Nat.ble (201*B) (121*a)
def lastEven (a B : ℕ) : Bool := Nat.blt (121*a) (201*B)
def lastLong (a B : ℕ) : Bool :=
  Nat.blt (100048*121*a) (100000*201*B) && Nat.blt (100000*201*B) (100049*121*a)

/-- One step to length two. Then 366 lengths are tested. -/
theorem run_even : loop (fun _ _ => true) (fun a B => a == 402 && B == 242) 1 0 1 20 1 = true ∧
    loop testEven lastEven 366 1 402 8120 242 = true := by
  decide +kernel

theorem run_long : loop (fun _ _ => true) lastLong 512 0 1 20 1 = true := by
  decide +kernel

theorem scaled {m T C : ℕ} (hT : Lazies (2*m) T) (hC : Fairs m C) :
    lazyMass (1/22) (ones (2*m)) = T/484^m ∧ signMass (ones (2*m)) 0 = C/484^m := by
  unfold Lazies at hT
  unfold Fairs at hC
  rw [pow_mul] at hT
  norm_num only at hT
  constructor
  · rw [hT]; norm_num
  · rw [hC]; field_simp

theorem violation_iff {m T C : ℕ} (hT : Lazies (2*m) T) (hC : Fairs m C) :
    lazyMass (1/22) (ones (2*m)) < 2 * pairMass (1/22) * signMass (ones (2*m)) 0 ↔
      121*T < 201*C := by
  obtain ⟨h1, h2⟩ := scaled hT hC
  have h3 : 2 * pairMass (1/22) = 201/121 := by unfold pairMass; norm_num
  rw [h1, h2, h3, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity),
    div_mul_eq_mul_div, lt_div_iff₀ (by norm_num), mul_comm (T:ℝ)]
  exact_mod_cast Iff.rfl

theorem first_violation {m : ℕ} (hm : 0 < m) (hm' : m ≤ 367) :
    lazyMass (1/22) (ones (2*m)) < 2 * pairMass (1/22) * signMass (ones (2*m)) 0 ↔ m = 367 := by
  obtain ⟨s0, s1, t0⟩ := start_values
  have hb : Lazies 3 8120 := lazies_step s1 (lazies_step s0 s1 (c := 402) (by norm_num))
    (by norm_num)
  obtain ⟨-, T, C, hT, hC, h⟩ := loop_sound _ _ 1 0 1 20 1 s0 s1 t0 run_even.1
  obtain ⟨rfl, rfl⟩ : T = 402 ∧ C = 242 := by simpa using h
  obtain ⟨tests, T, C, hT', hC', h⟩ := loop_sound _ _ 366 1 402 8120 242 hT hb hC run_even.2
  rcases hm'.lt_or_eq with hlt | rfl
  · refine iff_of_false ?_ hlt.ne
    obtain ⟨T, C, hT, hC, h⟩ := tests (m-1) (by omega)
    rw [show 1 + (m-1) = m by omega] at hT hC
    rw [violation_iff hT hC, not_lt]
    simpa [testEven] using h
  · refine iff_of_true ?_ rfl
    rw [violation_iff hT' hC']
    simpa [lastEven, Nat.blt_eq] using h

theorem long_value :
    1.00048 < 2 * pairMass (1/22) * signMass (ones 1024) 0 / lazyMass (1/22) (ones 1024) ∧
    2 * pairMass (1/22) * signMass (ones 1024) 0 / lazyMass (1/22) (ones 1024) < 1.00049 := by
  obtain ⟨s0, s1, t0⟩ := start_values
  obtain ⟨-, T, C, hT, hC, h⟩ := loop_sound _ _ 512 0 1 20 1 s0 s1 t0 run_long
  have h1 : lazyMass (1/22) (ones 1024) = T/484^512 := (scaled (m := 512) hT hC).1
  have h2 : signMass (ones 1024) 0 = C/484^512 := (scaled (m := 512) hT hC).2
  have hpos : 0 < lazyMass (1/22) (ones 1024) :=
    lazyMass_pos (by norm_num) (by norm_num) (ones_equal _)
  have h3 : 2 * pairMass (1/22) = 201/121 := by unfold pairMass; norm_num
  simp only [lastLong, Bool.and_eq_true, Nat.blt_eq] at h
  have h4 : (100048*121*T:ℝ) < 100000*201*C := by exact_mod_cast h.1
  have h5 : (100000*201*C:ℝ) < 100049*121*T := by exact_mod_cast h.2
  have hx : (0:ℝ) < 484^512 := by positivity
  generalize (484:ℝ)^512 = x at *
  rw [h1] at hpos
  have hT' : (0:ℝ) < T := (div_pos_iff_of_pos_right hx).mp hpos
  have he : 2 * pairMass (1/22) * signMass (ones 1024) 0 / lazyMass (1/22) (ones 1024) =
      201*C/(121*T) := by
    rw [h1, h2, h3]; field_simp
  rw [he, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

end FiniteMath.WalkExtra
