module

public import Review.CliqueTopologyProof.OrderPlanTarget
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Fixed and variable parts of the contribution of a block -/

noncomputable section
namespace CliqueTopology
namespace Writing

open Finset
open scoped Classical

variable {C X : Type} {ℓ t g : ℕ}

/-- The data points that all points of `S` see. -/
def through (S : Finset (Names ℓ g)) : Finset ℕ := (range (2^ℓ)).filter fun r => S ⊆ address ℓ g r

/-- The missing weight. -/
def missing (t : ℕ) (S : Finset (Names ℓ g)) : ℕ := ∑ p ∈ Sᶜ, weight t p

/-- The contribution `D(I)` of the data points in `I`. -/
def gain (t : ℕ) (c : ℕ → ℕ → Bool) (I : Finset ℕ) : ℤ :=
  ∑ J ∈ (range (2*t)).powerset, 2^off t J * (2^#(I.filter fun r => J ⊆ selectors t c r) - 1)

/-- The starting value of a block. -/
def start (h ℓ t g : ℕ) : ℤ :=
  2^(h+2*t-1) * ((2*t+1) * ∏ p : Names ℓ g, (1 + 2^weight t p) -
    2^(missing t (∅ : Finset (Names ℓ g)) + 2^ℓ))

/-- What is added for `S`. -/
def term (h t : ℕ) (c : ℕ → ℕ → Bool) (S : Finset (Names ℓ g)) : ℤ :=
  2^(h + missing t S) * gain t c (through S)

theorem gain_empty (c : ℕ → ℕ → Bool) : gain t c ∅ = 0 := by
  unfold gain
  refine sum_eq_zero fun J _ => ?_
  simp

theorem all_split (h : ℕ) (ht : 1 ≤ t) (c : ℕ → ℕ → Bool) :
    (blockAll h ℓ t g c : ℤ) = start h ℓ t g + emptyTerm h ℓ t g +
      ∑ S : Finset (Names ℓ g), term h t c S := by
  have row (A : Finset (Names ℓ g)) : ((∑ J ∈ (range (2*t)).powerset, 2^seen h t c A J : ℕ) : ℤ) =
      2^h * ((2*t+1) * 2^(2*t-1)) * 2^missing t A + term h t c A := by
    have h1 := off_sum (t := t) ht
    have h1 : (∑ J ∈ (range (2*t)).powerset, (2:ℤ)^off t J) = (2*t+1) * 2^(2*t-1) := by
      exact_mod_cast h1
    rw [term, gain, ← h1, mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
    push_cast
    refine sum_congr rfl fun J _ => ?_
    have : inside t c A J = #((through A).filter fun r => J ⊆ selectors t c r) := by
      unfold inside through
      rw [filter_filter]
    unfold seen missing
    rw [this, pow_add, pow_add, pow_add, pow_add]
    ring
  unfold blockAll
  push_cast at row ⊢
  rw [sum_congr rfl fun A _ => row A, sum_add_distrib, ← mul_sum]
  congr 1
  have h2 := weight_choice (ℓ := ℓ) (g := g) (t := t)
  have h2 : (∑ A : Finset (Names ℓ g), (2:ℤ)^missing t A) = ∏ p : Names ℓ g, (1 + 2^weight t p) := by
    exact_mod_cast h2
  rw [h2, start, emptyTerm, missing, compl_empty, Nat.add_sub_assoc (by omega : 1 ≤ 2*t)]
  push_cast
  rw [pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

/-- The contribution of a block. -/
theorem block_value [Fintype C] [Fintype X] (ht : 1 ≤ t) {F : Frame C X} {h : ℕ}
    {group : C → Group ℓ t g} {at_ : Block ℓ t g → X} {c : ℕ → ℕ → Bool}
    (block : IsBlock F h group at_ c) (p : Block ℓ t g) :
    (F.part (F.same (at_ p)) : ℤ) = start h ℓ t g +
      ∑ S : Finset (Names ℓ g) with (through S).Nonempty, term h t c S := by
  have h1 := congrArg (Nat.cast (R := ℤ)) (block_part block)
  rw [all_split h ht] at h1
  push_cast at h1
  rw [same_eq block]
  have : ∑ S : Finset (Names ℓ g), term h t c S =
      ∑ S : Finset (Names ℓ g) with (through S).Nonempty, term h t c S := by
    symm
    refine sum_filter_of_ne fun S _ hne => ?_
    by_contra hS
    rw [not_nonempty_iff_eq_empty] at hS
    exact hne (by rw [term, hS, gain_empty, mul_zero])
  rw [← this]
  linarith

/-! ## One word -/

/-- The word `d_r` of the data bits at one address. -/
def word (t : ℕ) (c : ℕ → ℕ → Bool) (r : ℕ) : ℕ := ∑ i ∈ range t, 2^i * (c i r).toNat

theorem word_lt (c : ℕ → ℕ → Bool) (r : ℕ) : word t c r < 2^t := by
  unfold word
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, pow_succ]
    have : 2^t * (c t r).toNat ≤ 2^t := by
      have := Bool.toNat_le (c t r)
      calc _ ≤ 2^t * 1 := Nat.mul_le_mul_left _ this
        _ = _ := mul_one _
    omega

theorem gain_one (ht : 1 ≤ t) (c : ℕ → ℕ → Bool) (r : ℕ) :
    gain t c {r} = 2^(t-1) * (2^(t+1) - 1 + word t c r) := by
  have h1 : gain t c {r} = ∑ J ∈ (selectors t c r).powerset, 2^off t J := by
    unfold gain
    have same : (range (2*t)).powerset.filter (· ⊆ selectors t c r) = (selectors t c r).powerset := by
      ext J
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (selectors_sub c r), h⟩⟩
    rw [← same, sum_filter]
    refine sum_congr rfl fun J _ => ?_
    by_cases hJ : J ⊆ selectors t c r
    · simp [filter_singleton, hJ]
    · simp [filter_singleton, hJ]
  have h2 := congrArg (Nat.cast (R := ℤ)) (written (t := t) c r)
  push_cast at h2
  rw [h1, h2]
  have h3 : ∑ i ∈ range t, (2:ℤ)^(2*i + (c i r).toNat) * 2^(t-1-i) =
      2^(t-1) * (2^t - 1 + word t c r) := by
    have geometric : ∀ n, ∑ i ∈ range n, (2:ℤ)^i = 2^n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
    rw [← geometric, word]
    push_cast
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [← pow_add, show 2*i + (c i r).toNat + (t-1-i) = t-1+i + (c i r).toNat by omega, pow_add, pow_add]
    cases c i r <;> simp
    ring
  obtain ⟨t, rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
  rw [h3, show 2*(t+1)-1 = t+(t+1) by omega, Nat.add_sub_cancel, pow_add, pow_succ 2 (t+1)]
  ring

theorem through_address (hℓ : 1 ≤ ℓ) (room : ℓ ≤ 2^g) {r : ℕ} (hr : r < 2^ℓ) :
    through (address ℓ g r) = {r} := by
  ext r'
  simp only [through, mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hr', h⟩
    exact (address_apart hℓ room hr hr' h).symm
  · rintro rfl
    exact ⟨hr, Subset.refl _⟩

/-- The contribution of a full address. -/
def addressValue (h g t : ℕ) (c : ℕ → ℕ → Bool) (r : ℕ) : ℤ :=
  2^(h + t*(2*g+3) - 1 + t*r) * (2^(t+1) - 1 + word t c r)

theorem address_value (h : ℕ) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (room : ℓ ≤ 2^g) (c : ℕ → ℕ → Bool) {r : ℕ}
    (hr : r < 2^ℓ) : term h t c (address ℓ g r) = addressValue h g t c r := by
  rw [term, through_address hℓ room hr, gain_one ht, missing, missing_weight hℓ hr, addressValue,
    ← mul_assoc, ← pow_add]
  congr 2
  have e : t*(2*g+3) + t*r = t*(r+2*g+2) + t := by ring
  have : t ≤ t*(2*g+3) := Nat.le_mul_of_pos_right t (by omega)
  omega

/-! ## Groups of proper subsets -/

/-- A set that some data point sees, and that is not a full address. -/
def Part (S : Finset (Names ℓ g)) : Prop := (through S).Nonempty ∧ ∀ r < 2^ℓ, S ≠ address ℓ g r

theorem part_low (hℓ : 1 ≤ ℓ) {S : Finset (Names ℓ g)} (hS : Part S) {r : ℕ} (hr : r ∈ through S) :
    t*(r+2+2*g+2) ≤ missing t S := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hr
  have h1 := mem_range.mp h1
  have := missing_proper (t := t) hℓ h1 (h2.ssubset_of_ne (hS.2 r h1))
  calc _ = t*(r+2*g+2) + 2*t := by ring
    _ ≤ _ := this

theorem weight_dvd (p : Names ℓ g) : t ∣ weight t p := by
  rcases p with b | i | x
  · cases b <;> simp [weight]
  · exact Dvd.intro _ rfl
  · exact Dvd.intro_left 2 rfl

/-- The missing weight of such a set is `t(j+2g+2)` with `j ≥ r + 2` for every data point `r` that sees it. -/
theorem group_index (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) {S : Finset (Names ℓ g)} (hS : Part S) :
    ∃ j, missing t S = t*(j+2*g+2) ∧ ∀ r ∈ through S, r+2 ≤ j := by
  obtain ⟨w, hw⟩ : t ∣ missing t S := dvd_sum fun p _ => weight_dvd p
  have low (r) (hr : r ∈ through S) : r+2+2*g+2 ≤ w :=
    Nat.le_of_mul_le_mul_left ((part_low hℓ hS hr).trans hw.le) ht
  obtain ⟨r, hr⟩ := hS.1
  have := low r hr
  refine ⟨w-(2*g+2), by rw [hw]; congr 1; omega, fun r hr => ?_⟩
  have := low r hr
  omega

/-- The groups through `j`: the sets with missing weight at most `t(j+2g+2)`. -/
def groups (ℓ : ℕ) (h g t : ℕ) (c : ℕ → ℕ → Bool) (j : ℕ) : ℤ :=
  ∑ S : Finset (Names ℓ g) with Part S ∧ missing t S ≤ t*(j+2*g+2), term h t c S

/-- All groups. -/
def allGroups (ℓ : ℕ) (h g t : ℕ) (c : ℕ → ℕ → Bool) : ℤ :=
  ∑ S : Finset (Names ℓ g) with Part S, term h t c S

/-- The sum over all sets, split into full addresses and groups. -/
theorem terms_split (h : ℕ) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (room : ℓ ≤ 2^g) (c : ℕ → ℕ → Bool) :
    ∑ S : Finset (Names ℓ g) with (through S).Nonempty, term h t c S =
      allGroups ℓ h g t c + ∑ r ∈ range (2^ℓ), addressValue h g t c r := by
  rw [← sum_filter_add_sum_filter_not _ (fun S => ∀ r < 2^ℓ, S ≠ address ℓ g r), filter_filter]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold allGroups
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩
  symm
  refine sum_bij (fun r _ => address ℓ g r) ?_ ?_ ?_ ?_
  · intro r hr
    have hr := mem_range.mp hr
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, fun h => h r hr rfl⟩
    rw [through_address hℓ room hr]
    exact singleton_nonempty r
  · intro r hr r' hr' h
    exact address_apart hℓ room (mem_range.mp hr) (mem_range.mp hr') h.subset
  · intro S hS
    have := (mem_filter.mp hS).2
    push Not at this
    obtain ⟨r, hr, rfl⟩ := this
    exact ⟨r, mem_range.mpr hr, rfl⟩
  · intro r hr
    exact (address_value h hℓ ht room c (mem_range.mp hr)).symm

theorem groups_none (h : ℕ) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (c : ℕ → ℕ → Bool) : groups ℓ h g t c 1 = 0 := by
  unfold groups
  rw [filter_eq_empty_iff.mpr, sum_empty]
  rintro S - ⟨hS, h1⟩
  obtain ⟨r, hr⟩ := hS.1
  have h2 := Nat.le_of_mul_le_mul_left ((part_low (t := t) hℓ hS hr).trans h1) ht
  omega

theorem term_dvd {h e : ℕ} (c : ℕ → ℕ → Bool) {S : Finset (Names ℓ g)} (he : e ≤ h + missing t S) :
    (2:ℤ)^e ∣ term h t c S := (pow_dvd_pow 2 he).mul_right _

/-- Later groups vanish modulo a power of two. -/
theorem groups_step (h : ℕ) (c : ℕ → ℕ → Bool) (j : ℕ) :
    (2:ℤ)^(h+t*(j+2*g+3)) ∣ groups ℓ h g t c (j+1) - groups ℓ h g t c j := by
  unfold groups
  rw [← sum_filter_add_sum_filter_not (univ.filter fun S : Finset (Names ℓ g) =>
      Part S ∧ missing t S ≤ t*(j+1+2*g+2)) (fun S => missing t S ≤ t*(j+2*g+2)), filter_filter]
  have e : (univ.filter fun S : Finset (Names ℓ g) => (Part S ∧ missing t S ≤ t*(j+1+2*g+2)) ∧
      missing t S ≤ t*(j+2*g+2)) = univ.filter fun S => Part S ∧ missing t S ≤ t*(j+2*g+2) := by
    refine filter_congr fun S _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ?_⟩, h.2⟩⟩
    exact Nat.mul_le_mul_left _ (by omega)
  rw [e, add_sub_cancel_left]
  refine dvd_sum fun S hS => term_dvd c ?_
  obtain ⟨hS, h1⟩ := mem_filter.mp hS
  obtain ⟨w, hw⟩ : t ∣ missing t S := dvd_sum fun p _ => weight_dvd p
  have : j+2*g+2 < w := by
    by_contra hlt
    exact h1 (hw.le.trans (Nat.mul_le_mul_left _ (by omega)))
  have : t*(j+2*g+3) ≤ missing t S := by
    rw [hw]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem groups_rest (h : ℕ) (c : ℕ → ℕ → Bool) (j : ℕ) :
    (2:ℤ)^(h+t*(j+2*g+2)) ∣ allGroups ℓ h g t c - groups ℓ h g t c j := by
  unfold groups allGroups
  rw [← sum_filter_add_sum_filter_not (univ.filter fun S : Finset (Names ℓ g) => Part S)
    (fun S => missing t S ≤ t*(j+2*g+2)), filter_filter, add_sub_cancel_left]
  refine dvd_sum fun S hS => term_dvd c ?_
  have := (mem_filter.mp hS).2
  omega

/-- The gain depends only on the words of its data points. -/
theorem gain_congr {c c' : ℕ → ℕ → Bool} {I : Finset ℕ} (h : ∀ r ∈ I, ∀ i < t, c i r = c' i r) :
    gain t c I = gain t c' I := by
  unfold gain
  refine sum_congr rfl fun J _ => ?_
  congr 4
  refine filter_congr fun r hr => ?_
  have : selectors t c r = selectors t c' r :=
    image_congr fun i hi => by rw [h r hr i (mem_range.mp hi)]
  rw [this]

theorem word_congr {c c' : ℕ → ℕ → Bool} {r : ℕ} (h : ∀ i < t, c i r = c' i r) :
    word t c r = word t c' r :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

/-- The groups through `j` depend only on the words before `j - 1`. -/
theorem groups_congr (h : ℕ) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) {c c' : ℕ → ℕ → Bool} {j : ℕ}
    (same : ∀ r, r+2 ≤ j → r < 2^ℓ → ∀ i < t, c i r = c' i r) :
    groups ℓ h g t c j = groups ℓ h g t c' j := by
  unfold groups
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨-, hS, h1⟩ := mem_filter.mp hS
  unfold term
  rw [gain_congr (I := through S) fun r hr => same r ?_ (mem_range.mp (mem_filter.mp hr).1)]
  have := Nat.le_of_mul_le_mul_left ((part_low (t := t) hℓ hS hr).trans h1) ht
  omega

theorem allGroups_congr (h : ℕ) {c c' : ℕ → ℕ → Bool} (same : ∀ r < 2^ℓ, ∀ i < t, c i r = c' i r) :
    allGroups ℓ h g t c = allGroups ℓ h g t c' := by
  unfold allGroups term
  refine sum_congr rfl fun S _ => ?_
  rw [gain_congr (I := through S) fun r hr => same r (mem_range.mp (mem_filter.mp hr).1)]

end Writing
end CliqueTopology
