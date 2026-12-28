module

public import Review.CliqueCountProof.CliqueSwitch
public import Review.CliqueTopologyProof.OrderPlan

@[expose] public section

/-! # The number of antichains of a plan

It is a sum over the units. Each data bit sets one place, so every residue is reached. -/

noncomputable section
namespace CliqueTopology

open Finset
open scoped Classical

variable {ℓ t g : ℕ}

theorem all_congr (h : ℕ) {c c' : ℕ → ℕ → Bool}
    (same : ∀ i < t, ∀ r < 2^ℓ, c i r = c' i r) : blockAll h ℓ t g c = blockAll h ℓ t g c' := by
  unfold blockAll
  refine sum_congr rfl fun A _ => sum_congr rfl fun J _ => ?_
  have : inside t c A J = inside t c' A J := by
    unfold inside
    congr 1
    refine filter_congr fun r hr => and_congr_right fun _ => ?_
    have : selectors t c r = selectors t c' r :=
      image_congr fun i hi => by rw [same i (mem_range.mp hi) r (mem_range.mp hr)]
    rw [this]
  unfold seen
  rw [this]

/-- If each bit sets one place, then every residue is reached. -/
theorem reach {b : ℕ} (f : (ℕ → Bool) → ℕ) (toggle : ∀ c, ∀ j < b, c j = false →
    f (Function.update c j true) ≡ f c + 2^j [MOD 2^(j+1)]) (y : ℕ) : ∃ c, f c ≡ y [MOD 2^b] := by
  induction b with
  | zero => exact ⟨fun _ => false, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ b ih =>
    obtain ⟨c, hc⟩ := ih fun c j hj => toggle c j (by omega)
    rcases CliqueCounts.next_bit (Nat.two_pow_pos b) hc with h | h
    · exact ⟨c, by rwa [pow_succ]⟩
    · rw [← pow_succ] at h
      cases hb : c b with
      | false => exact ⟨_, (toggle c b (by omega) hb).trans h⟩
      | true =>
        have h1 := toggle (Function.update c b false) b (by omega) (by simp)
        rw [Function.update_idem, ← hb, Function.update_eq_self] at h1
        refine ⟨Function.update c b false, Nat.ModEq.symm (h.symm.trans ((h1.add_right _).trans ?_))⟩
        rw [add_assoc, ← mul_two, ← pow_succ]
        exact Nat.add_modEq_right

namespace Plan

variable {p : Plan} {m κ : ℕ} {c : ℕ → Bool}

/-- The data bits of the block `k + 1`. -/
def bits (p : Plan) (c : ℕ → Bool) (k i r : ℕ) : Bool := c (p.place (k+1) + p.t (k+1) * r + i)

/-- The points of the block `k + 1`. -/
def unit (p : Plan) (k : Fin p.K) :
    Block (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) ↪ p.Points :=
  ⟨fun x => .inr ⟨k, x⟩, fun x y h => by simpa using h⟩

theorem IsFrame.level_eq {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F) : F.level = p.level := by
  funext x
  rcases x with j | ⟨k, y⟩
  · exact (h.1 j).1
  · exact (h.2 k).1 y

/-- The antichains that meet the further points, unit by unit. -/
theorem IsFrame.meeting_sum {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F) :
    F.meeting = ∑ j, F.part {.inl j} + ∑ k, F.part (univ.map (p.unit k)) := by
  have hl := h.level_eq
  have mem (k : Fin p.K) (x : p.Points) :
      x ∈ univ.map (p.unit k) ↔ ∃ y, x = .inr ⟨k, y⟩ := by
    simp only [mem_map, mem_univ, true_and]
    exact exists_congr fun _ => eq_comm
  have parts := F.parts_sum (univ : Finset (Fin p.a₀ ⊕ Fin p.K))
    (Sum.elim (fun j => {.inl j}) fun k => univ.map (p.unit k)) ?_ ?_
  · rw [F.meeting_eq, ← parts, Fintype.sum_sum_type]
    rfl
  · rintro (i | k) - (j | k') - x hx hx' <;> simp only [Sum.elim_inl, Sum.elim_inr, mem_singleton] at hx hx'
    · rw [hx] at hx'
      rw [Sum.inl.inj hx']
    · obtain ⟨y, rfl⟩ := (mem k' x).mp hx'
      cases hx
    · obtain ⟨y, rfl⟩ := (mem k x).mp hx
      cases hx'
    · obtain ⟨y, rfl⟩ := (mem k x).mp hx
      obtain ⟨y', e⟩ := (mem k' _).mp hx'
      obtain rfl : k = k' := by simpa using congrArg (Sum.elim (fun _ => k) Sigma.fst) e
      rfl
  · rintro S ⟨x, hx⟩
    constructor
    · intro flat
      rcases x with j | ⟨k, y⟩
      · refine ⟨.inl j, mem_univ _, fun z hz => mem_singleton.mpr ?_⟩
        have hz := flat z hz _ hx
        rw [hl] at hz
        rcases z with i | ⟨k, y⟩
        · have hz : (p.K + p.a₀ - i.val : ℝ) = p.K + p.a₀ - j.val := hz
          have : (i.val : ℝ) = j.val := by linarith
          rw [Fin.ext (by exact_mod_cast this : i.val = j.val)]
        · obtain ⟨y', e⟩ := (level_unit k y _).mp hz.symm
          cases e
      · refine ⟨.inr k, mem_univ _, fun z hz => (mem k z).mpr ?_⟩
        have hz := flat z hz _ hx
        rw [hl] at hz
        exact (level_unit k y z).mp hz
    · rintro ⟨j | k, -, hS⟩ z hz w hw
      · rw [mem_singleton.mp (hS hz), mem_singleton.mp (hS hw)]
      · obtain ⟨y, rfl⟩ := (mem k z).mp (hS hz)
        obtain ⟨y', rfl⟩ := (mem k w).mp (hS hw)
        rw [hl]
        rfl

theorem IsFrame.single_part {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F) (hκ : p.a₀ ≤ κ)
    (j : Fin p.a₀) : F.part {.inl j} = 2^(j.val + (c j).toNat) := by
  rw [F.part_single]
  congr 1
  have : F.sees (.inl j) = univ.filter fun x => x.val < j.val + (c j).toNat := by
    ext x
    rw [(h.1 j).2 x]
    simp
  rw [this, Fin.card_filter_val_lt]
  have := Bool.toNat_le (c j)
  have := j.2
  omega

theorem IsFrame.block_sum {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F) (k : Fin p.K) :
    F.part (univ.map (p.unit k)) +
      emptyTerm (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) =
    blockAll (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) (p.bits c k) := by
  obtain ⟨-, group, -, -, block⟩ := h.2 k
  exact block_part block

/-- The contributions of the units, with the empty set of points counted once for each block. -/
def total (p : Plan) (c : ℕ → Bool) : ℕ :=
  ∑ j : Fin p.a₀, 2^(j.val + (c j).toNat) + ∑ k : Fin p.K,
    blockAll (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) (p.bits c k)

/-- The number of antichains depends only on the data. -/
theorem IsFrame.count_total {F : Frame (Fin κ) p.Points} (h : p.IsFrame c F) (hκ : p.a₀ ≤ κ) :
    F.count + ∑ k : Fin p.K, emptyTerm (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) =
      2^κ + p.total c := by
  unfold Frame.count total
  rw [h.meeting_sum, Fintype.card_fin, sum_congr rfl fun j _ => h.single_part hκ j,
    ← sum_congr rfl fun k _ => h.block_sum k, sum_add_distrib]
  omega

/-! ## One bit -/

theorem place_find (p : Plan) {j n : ℕ} (hj : j < p.place (n+1)) :
    j < p.a₀ ∨ ∃ k < n, p.place (k+1) ≤ j ∧ j < p.place (k+2) := by
  induction n with
  | zero => exact .inl hj
  | succ n ih =>
    rcases Nat.lt_or_ge j (p.place (n+1)) with h | h
    · rcases ih h with h | ⟨k, hk, h⟩
      · exact .inl h
      · exact .inr ⟨k, by omega, h⟩
    · exact .inr ⟨n, by omega, h, hj⟩

theorem place_inside (p : Plan) {k i r : ℕ} (hi : i < p.t (k+1)) (hr : r < 2^p.ℓ (k+1)) :
    p.place (k+1) + p.t (k+1) * r + i < p.place (k+2) := by
  rw [place_succ]
  have : p.t (k+1) * (r+1) ≤ p.t (k+1) * 2^p.ℓ (k+1) := Nat.mul_le_mul_left _ hr
  rw [mul_add] at this
  omega

theorem total_switch (adm : p.Admissible m) {j : ℕ} (hj : j < p.b) (zero : c j = false) :
    p.total (Function.update c j true) ≡ p.total c + 2^j [MOD 2^(j+1)] := by
  rcases p.place_find hj with h | ⟨k, hk, h1, h2⟩
  · have blocks (k : Fin p.K) : p.bits (Function.update c j true) k = p.bits c k := by
      funext i r
      have := p.place_mono (Nat.zero_le k.val)
      rw [zero_add, place_one] at this
      exact Function.update_of_ne (by omega) _ _
    have singles : ∑ i : Fin p.a₀, 2^(i.val + (Function.update c j true i).toNat) =
        ∑ i : Fin p.a₀, 2^(i.val + (c i).toNat) + 2^j := by
      have rest : ∑ i ∈ univ.erase (⟨j, h⟩ : Fin p.a₀),
          2^(i.val + (Function.update c j true i).toNat) =
          ∑ i ∈ univ.erase (⟨j, h⟩ : Fin p.a₀), 2^(i.val + (c i).toNat) := by
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne fun e => (mem_erase.mp hi).1 (Fin.ext e)]
      rw [← add_sum_erase _ _ (mem_univ (⟨j, h⟩ : Fin p.a₀)), rest,
        ← add_sum_erase _ (fun i : Fin p.a₀ => 2^(i.val + (c i).toNat)) (mem_univ ⟨j, h⟩)]
      simp only [Function.update_self, zero, Bool.toNat_true, Bool.toNat_false, pow_succ, add_zero]
      omega
    unfold total
    simp_rw [blocks]
    rw [singles, add_right_comm]
  · have singles : ∑ i : Fin p.a₀, 2^(i.val + (Function.update c j true i).toNat) =
        ∑ i : Fin p.a₀, 2^(i.val + (c i).toNat) := by
      refine sum_congr rfl fun i _ => ?_
      have := p.place_mono (Nat.zero_le k)
      rw [zero_add, place_one] at this
      have := i.2
      rw [Function.update_of_ne (by omega)]
    obtain ⟨hℓ, ht, room, -, hs⟩ := adm.2.1 (k+1) (by omega) hk
    let i₀ := (j - p.place (k+1)) % p.t (k+1)
    let r₀ := (j - p.place (k+1)) / p.t (k+1)
    have hi₀ : i₀ < p.t (k+1) := Nat.mod_lt _ ht
    have hj' : p.place (k+1) + p.t (k+1) * r₀ + i₀ = j := by
      have := Nat.div_add_mod (j - p.place (k+1)) (p.t (k+1))
      simp only [i₀, r₀]
      omega
    have hr₀ : r₀ < 2^p.ℓ (k+1) := by
      refine (Nat.div_lt_iff_lt_mul ht).mpr ?_
      rw [place_succ] at h2
      rw [mul_comm]
      omega
    let cut (c : ℕ → Bool) : ℕ → ℕ → Bool := fun i r => if i < p.t (k+1) then p.bits c k i r else false
    have cut_eq (c : ℕ → Bool) :
        blockAll (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) (p.bits c k) =
          blockAll (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) (cut c) :=
      all_congr _ fun i hi r _ => (ite_eq_left hi).symm
    have key := all_switch (p.shift (k+1)) hℓ ht room (c := cut c)
      (c' := cut (Function.update c j true)) hi₀ hr₀
      (by simp only [cut, hi₀, ite_true, bits, hj', zero])
      (by simp only [cut, hi₀, ite_true, bits, hj', Function.update_self])
      (by
        intro i r hne
        simp only [cut, bits]
        split
        · rename_i hi
          refine Function.update_of_ne (fun e => hne ?_) _ _
          have e' : p.t (k+1) * r + i = p.t (k+1) * r₀ + i₀ := by omega
          have e1 := congrArg (· / p.t (k+1)) e'
          have e2 := congrArg (· % p.t (k+1)) e'
          simp only [Nat.mul_add_div ht, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi₀, add_zero] at e1
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi₀] at e2
          rw [e1, e2]
        · rfl)
    have place : p.shift (k+1) + p.t (k+1) * (2*p.g (k+1)+3) - 1 + p.t (k+1) * r₀ + i₀ = j := by
      unfold shift
      omega
    rw [place, ← cut_eq, ← cut_eq] at key
    have rest : ∑ k' ∈ univ.erase (⟨k, hk⟩ : Fin p.K), blockAll (p.shift (k'+1)) (p.ℓ (k'+1))
          (p.t (k'+1)) (p.g (k'+1)) (p.bits (Function.update c j true) k') =
        ∑ k' ∈ univ.erase (⟨k, hk⟩ : Fin p.K), blockAll (p.shift (k'+1)) (p.ℓ (k'+1))
          (p.t (k'+1)) (p.g (k'+1)) (p.bits c k') := by
      refine sum_congr rfl fun k' hk' => all_congr _ fun i hi r hr => ?_
      have hne : k'.val ≠ k := fun e => (mem_erase.mp hk').1 (Fin.ext e)
      refine Function.update_of_ne ?_ _ _
      have h3 := p.place_inside hi hr
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have h4 : p.place (k'+2) ≤ p.place (k+1) := p.place_mono hlt
        omega
      · have h4 : p.place (k+2) ≤ p.place (k'+1) := p.place_mono hlt
        omega
    unfold total
    rw [singles, ← add_sum_erase _ _ (mem_univ (⟨k, hk⟩ : Fin p.K)), rest,
      ← add_sum_erase _ (fun k' : Fin p.K => blockAll (p.shift (k'+1)) (p.ℓ (k'+1))
          (p.t (k'+1)) (p.g (k'+1)) (p.bits c k')) (mem_univ (⟨k, hk⟩ : Fin p.K)),
      add_assoc (∑ i : Fin p.a₀, _) _ (2^j), add_right_comm _ _ (2^j)]
    exact Nat.ModEq.add_left _ (key.add_right _)

/-- The lemma on plans, as in the paper. -/
theorem plan_frame (p : Plan) {m κ : ℕ} (adm : p.Admissible m) (hκ : m ≤ κ) :
    ∃ F : (ℕ → Bool) → Frame (Fin κ) p.Points, (∀ c, p.IsFrame c (F c)) ∧
      (∀ c, ∀ j < p.b, c j = false →
        (F (Function.update c j true)).count ≡ (F c).count + 2^j [MOD 2^(j+1)]) ∧
      ∀ y, ∃ c, (F c).count ≡ y [MOD 2^p.b] := by
  have ha : p.a₀ ≤ κ := adm.1.trans hκ
  have toggle : ∀ c, ∀ j < p.b, c j = false →
      (frame adm (Function.update c j true) (κ := κ)).count ≡
        (frame adm c (κ := κ)).count + 2^j [MOD 2^(j+1)] := by
    intro c j hj zero
    have h1 := (frame_isFrame adm c hκ).count_total ha
    have h2 := (frame_isFrame adm (Function.update c j true) hκ).count_total ha
    have h3 := (total_switch adm hj zero).add_left (2^κ)
    refine Nat.ModEq.add_right_cancel' (∑ k : Fin p.K,
      emptyTerm (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1))) ?_
    rw [h2, add_right_comm, h1, add_assoc]
    exact h3
  exact ⟨fun c => frame adm c, fun c => frame_isFrame adm c hκ, toggle, reach _ toggle⟩

end Plan
end CliqueTopology
