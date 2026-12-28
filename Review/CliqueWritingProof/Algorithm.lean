module

public import Review.CliqueWritingProof.Values

@[expose] public section

/-! # One word at a time

The words are chosen one after another, each from the current count. -/

noncomputable section
namespace CliqueTopology
namespace Writing

open Finset
open scoped Classical

variable {ℓ t g : ℕ}

/-! ## One block -/

/-- The value before the word `r` of a block is chosen. Here `B` is the value before the block. -/
def before (ℓ h g t : ℕ) (c : ℕ → ℕ → Bool) (B : ℤ) (r : ℕ) : ℤ :=
  B + groups ℓ h g t c (r+1) + ∑ r' ∈ range r, addressValue h g t c r'

/-- The rule for the word `r`. -/
def Rule (ℓ h g t : ℕ) (c : ℕ → ℕ → Bool) (y B : ℤ) (r : ℕ) : Prop :=
  (word t c r : ℤ) = ((y - before ℓ h g t c B r) / 2^(h+t*(2*g+3)-1+t*r) + 1) % 2^t

/-- The new word fixes `t` more places. -/
theorem word_fixes {e t : ℕ} {z d : ℤ} (hz : (2:ℤ)^e ∣ z) (hd : d = (z / 2^e + 1) % 2^t) :
    (2:ℤ)^(e+t) ∣ z - 2^e * (2^(t+1) - 1 + d) := by
  obtain ⟨f, rfl⟩ := hz
  have pos : (0:ℤ) < 2^e := by positivity
  rw [Int.mul_ediv_cancel_left _ pos.ne'] at hd
  have h1 := Int.emod_add_mul_ediv (f+1) (2^t)
  refine ⟨(f+1)/2^t - 2, ?_⟩
  rw [pow_add, pow_add, pow_one, hd, show (f+1)%2^t = f+1 - 2^t*((f+1)/2^t) by linarith]
  ring

theorem block_fixes (h : ℕ) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) {c : ℕ → ℕ → Bool} {y B : ℤ}
    (start : (2:ℤ)^(h+t*(2*g+3)-1) ∣ y - B) (rule : ∀ r < 2^ℓ, Rule ℓ h g t c y B r) :
    (2:ℤ)^(h+t*(2*g+3)-1+t*2^ℓ) ∣
      y - (B + (allGroups ℓ h g t c + ∑ r ∈ range (2^ℓ), addressValue h g t c r)) := by
  have low : t ≤ t*(2*g+3) := Nat.le_mul_of_pos_right t (by omega)
  have step : ∀ r ≤ 2^ℓ, (2:ℤ)^(h+t*(2*g+3)-1+t*r) ∣ y - before ℓ h g t c B r := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [before, zero_add, groups_none h hℓ ht, range_zero, sum_empty, add_zero, add_zero, mul_zero,
        add_zero]
      exact start
    | succ r ih =>
      intro hr
      have h1 := word_fixes (ih (by omega)) (rule r (by omega))
      have h2 : (2:ℤ)^(h+t*(2*g+3)-1+t*r+t) ∣ groups ℓ h g t c (r+1+1) - groups ℓ h g t c (r+1) := by
        refine (pow_dvd_pow 2 ?_).trans (groups_step h c (r+1))
        have : t*(r+1+2*g+3) = t*(2*g+3) + t*r + t := by ring
        omega
      have h3 := h1.sub h2
      rw [show h+t*(2*g+3)-1+t*(r+1) = h+t*(2*g+3)-1+t*r+t by ring]
      convert h3 using 1
      unfold before
      rw [sum_range_succ, addressValue]
      ring
  have h1 := step (2^ℓ) le_rfl
  have h2 : (2:ℤ)^(h+t*(2*g+3)-1+t*2^ℓ) ∣ allGroups ℓ h g t c - groups ℓ h g t c (2^ℓ+1) := by
    refine (pow_dvd_pow 2 ?_).trans (groups_rest h c (2^ℓ+1))
    have : t*(2^ℓ+1+2*g+2) = t*(2*g+3) + t*2^ℓ := by ring
    omega
  convert h1.sub h2 using 1
  unfold before
  ring

/-! ## A plan -/

section
variable (p : Plan) (κ : ℕ) (c : ℕ → Bool)

/-- What the block `k + 1` adds to its starting value. -/
def added (k : ℕ) : ℤ :=
  allGroups (p.ℓ (k+1)) (p.shift (k+1)) (p.g (k+1)) (p.t (k+1)) (p.bits c k) +
    ∑ r ∈ range (2^p.ℓ (k+1)), addressValue (p.shift (k+1)) (p.g (k+1)) (p.t (k+1)) (p.bits c k) r

/-- The core and the starting values of all blocks. -/
def initial : ℤ := 2^κ + ∑ k ∈ range p.K, start (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1))

/-- The count before the block `k + 1`. -/
def count (k : ℕ) : ℤ :=
  initial p κ + ∑ j ∈ range p.a₀, 2^(j + (c j).toNat) + ∑ k' ∈ range k, added p c k'

/-- The current count before the word `r` of the block `k + 1`. -/
def current (k r : ℕ) : ℤ :=
  before (p.ℓ (k+1)) (p.shift (k+1)) (p.g (k+1)) (p.t (k+1)) (p.bits c k) (count p κ c k) r

/-- The rules of the algorithm for the target `y`. -/
def Follows (y : ℤ) : Prop :=
  (∑ j ∈ range p.a₀, 2^j * ((c j).toNat : ℤ)) =
      (y - (initial p κ + ∑ j ∈ range p.a₀, 2^j)) % 2^p.a₀ ∧
  ∀ k < p.K, ∀ r < 2^p.ℓ (k+1), (word (p.t (k+1)) (p.bits c k) r : ℤ) =
    ((y - current p κ c k r) / 2^(p.place (k+1) + p.t (k+1)*r) + 1) % 2^p.t (k+1)

end

variable {p : Plan} {m κ : ℕ} {c c' : ℕ → Bool} {y : ℤ}

/-- After all words the count agrees with the target at all places of the plan. -/
theorem follows_count (adm : p.Admissible m) (h : Follows p κ c y) :
    ∀ k ≤ p.K, (2:ℤ)^p.place (k+1) ∣ y - count p κ c k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Plan.place_one, count, range_zero, sum_empty, add_zero]
    have e : ∑ j ∈ range p.a₀, (2:ℤ)^(j + (c j).toNat) =
        ∑ j ∈ range p.a₀, 2^j + ∑ j ∈ range p.a₀, 2^j * ((c j).toNat : ℤ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      cases c j <;> simp [pow_succ]
      ring
    rw [e, h.1, ← add_assoc, ← sub_sub]
    exact Int.dvd_self_sub_emod
  | succ k ih =>
    intro hk
    obtain ⟨hℓ, ht, room, -, hs⟩ := adm.2.1 (k+1) (by omega) hk
    have e : p.shift (k+1) + p.t (k+1)*(2*p.g (k+1)+3) - 1 = p.place (k+1) := by
      unfold Plan.shift
      omega
    have h1 := block_fixes (ℓ := p.ℓ (k+1)) (g := p.g (k+1)) (p.shift (k+1)) hℓ ht (c := p.bits c k)
      (y := y) (B := count p κ c k) (by rw [e]; exact ih (by omega)) (fun r hr => by
        unfold Rule
        rw [e]
        exact h.2 k hk r hr)
    rw [e] at h1
    rw [Plan.place_succ]
    convert h1 using 2
    rw [count, sum_range_succ, ← add_assoc]
    rfl

theorem sum_fin_range (K : ℕ) (f : ℕ → ℤ) : ∑ k : Fin K, f k = ∑ k ∈ range K, f k :=
  Fin.sum_univ_eq_sum_range f K

/-- The value after all words is the number of antichains. -/
theorem count_final (adm : p.Admissible m) (hκ : m ≤ κ) {F : Frame (Fin κ) p.Points}
    (h : p.IsFrame c F) : (F.count : ℤ) = count p κ c p.K := by
  have h1 := congrArg (Nat.cast (R := ℤ)) (h.count_total (adm.1.trans hκ))
  unfold Plan.total at h1
  push_cast at h1
  rw [sum_fin_range p.a₀ fun j => 2^(j + (c j).toNat)] at h1
  have h2 : ∑ k : Fin p.K, (blockAll (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) (p.bits c k) : ℤ) =
      ∑ k : Fin p.K, (emptyTerm (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) : ℤ) +
      (∑ k ∈ range p.K, start (p.shift (k+1)) (p.ℓ (k+1)) (p.t (k+1)) (p.g (k+1)) +
        ∑ k ∈ range p.K, added p c k) := by
    rw [← sum_fin_range, ← sum_fin_range, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    obtain ⟨hℓ, ht, room, -, -⟩ := adm.2.1 (k+1) (by omega) k.2
    rw [all_split _ ht]
    have : ∑ S : Finset (Names (p.ℓ (k+1)) (p.g (k+1))),
        term (p.shift (k+1)) (p.t (k+1)) (p.bits c k) S = added p c k := by
      rw [added, ← terms_split _ hℓ ht room]
      symm
      refine sum_filter_of_ne fun S _ hne => ?_
      by_contra hS
      rw [not_nonempty_iff_eq_empty] at hS
      exact hne (by rw [term, hS, gain_empty, mul_zero])
    rw [this]
    ring
  rw [h2] at h1
  unfold count initial
  linarith

/-- The count before a block depends only on the bits of the earlier blocks. -/
theorem count_congr {k : ℕ} (same : ∀ j < p.place (k+1), c j = c' j) :
    count p κ c k = count p κ c' k := by
  have first := p.place_mono (Nat.zero_le k)
  rw [zero_add, Plan.place_one] at first
  have h1 : ∑ j ∈ range p.a₀, (2:ℤ)^(j + (c j).toNat) = ∑ j ∈ range p.a₀, 2^(j + (c' j).toNat) := by
    refine sum_congr rfl fun j hj => ?_
    rw [same j ((mem_range.mp hj).trans_le first)]
  have h2 : ∑ k' ∈ range k, added p c k' = ∑ k' ∈ range k, added p c' k' := by
    refine sum_congr rfl fun k' hk' => ?_
    have hk' := mem_range.mp hk'
    have old : ∀ r < 2^p.ℓ (k'+1), ∀ i < p.t (k'+1), p.bits c k' i r = p.bits c' k' i r := by
      intro r hr i hi
      exact same _ ((p.place_inside hi hr).trans_le (p.place_mono hk'))
    have h3 : ∑ r ∈ range (2^p.ℓ (k'+1)),
          addressValue (p.shift (k'+1)) (p.g (k'+1)) (p.t (k'+1)) (p.bits c k') r =
        ∑ r ∈ range (2^p.ℓ (k'+1)),
          addressValue (p.shift (k'+1)) (p.g (k'+1)) (p.t (k'+1)) (p.bits c' k') r := by
      refine sum_congr rfl fun r hr => ?_
      rw [addressValue, addressValue, word_congr (old r (mem_range.mp hr))]
    rw [added, added, allGroups_congr _ old, h3]
  rw [count, count, h1, h2]

/-- The current count depends only on the bits that are already chosen. -/
theorem current_congr (adm : p.Admissible m) {k r : ℕ} (hk : k < p.K)
    (same : ∀ j < p.place (k+1) + p.t (k+1)*r, c j = c' j) :
    current p κ c k r = current p κ c' k r := by
  obtain ⟨hℓ, ht, room, -, -⟩ := adm.2.1 (k+1) (by omega) hk
  have block : ∀ r' < r, ∀ i < p.t (k+1), p.bits c k i r' = p.bits c' k i r' := by
    intro r' hr' i hi
    refine same _ ?_
    have : p.t (k+1)*(r'+1) ≤ p.t (k+1)*r := Nat.mul_le_mul_left _ hr'
    rw [mul_add] at this
    omega
  have h3 : ∑ r' ∈ range r, addressValue (p.shift (k+1)) (p.g (k+1)) (p.t (k+1)) (p.bits c k) r' =
      ∑ r' ∈ range r, addressValue (p.shift (k+1)) (p.g (k+1)) (p.t (k+1)) (p.bits c' k) r' := by
    refine sum_congr rfl fun r' hr' => ?_
    rw [addressValue, addressValue, word_congr (block r' (mem_range.mp hr'))]
  rw [current, current, before, before, count_congr fun j hj => same j (hj.trans_le (Nat.le_add_right _ _)),
    groups_congr (p.shift (k+1)) hℓ ht fun r' h1 _ => block r' (by omega), h3]

theorem testBit_sum {n v : ℕ} (hv : v < 2^n) : ∑ i ∈ range n, 2^i * (v.testBit i).toNat = v := by
  induction n generalizing v with
  | zero => simp at hv; simp [hv]
  | succ n ih =>
    rw [pow_succ] at hv
    have h := ih (v := v/2) (by omega)
    rw [sum_range_succ']
    have e : ∑ i ∈ range n, 2^(i+1) * (v.testBit (i+1)).toNat = 2*(v/2) := by
      conv_rhs => rw [← h, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_succ, pow_succ]
      ring
    rw [e, Nat.testBit_zero, pow_zero, one_mul]
    rcases Nat.mod_two_eq_zero_or_one v with h' | h' <;> simp [h'] <;> omega

/-- The bit at the place `j` that the rules ask for, given the earlier bits. -/
def wanted (p : Plan) (κ : ℕ) (y : ℤ) (c : ℕ → Bool) (j : ℕ) : Bool :=
  if j < p.a₀ then ((y - (initial p κ + ∑ j ∈ range p.a₀, 2^j)) % 2^p.a₀).toNat.testBit j
  else if h : ∃ k < p.K, p.place (k+1) ≤ j ∧ j < p.place (k+2) then
    let k := h.choose
    let r := (j - p.place (k+1)) / p.t (k+1)
    (((y - current p κ c k r) / 2^(p.place (k+1) + p.t (k+1)*r) + 1) % 2^p.t (k+1)).toNat.testBit
      ((j - p.place (k+1)) % p.t (k+1))
  else false

/-- The bits chosen one after another. -/
def run (p : Plan) (κ : ℕ) (y : ℤ) : ℕ → Bool :=
  fun j => Nat.strongRec (motive := fun _ => Bool)
    (fun j earlier => wanted p κ y (fun i => if h : i < j then earlier i h else false) j) j

theorem run_eq (p : Plan) (κ : ℕ) (y : ℤ) (j : ℕ) :
    run p κ y j = wanted p κ y (fun i => if i < j then run p κ y i else false) j := by
  conv_lhs => rw [run, Nat.strongRec_eq]
  rfl

theorem to_small {x : ℤ} {n : ℕ} : (x % 2^n).toNat < 2^n ∧ ((x % 2^n).toNat : ℤ) = x % 2^n := by
  have pos : (0:ℤ) < 2^n := by positivity
  have h1 := Int.emod_nonneg x pos.ne'
  have h2 := Int.emod_lt_of_pos x pos
  have h3 := Int.toNat_of_nonneg h1
  refine ⟨?_, h3⟩
  have : ((x % 2^n).toNat : ℤ) < ((2^n : ℕ) : ℤ) := by
    rw [h3]
    push_cast
    exact h2
  exact_mod_cast this

/-- The rules can be followed. -/
theorem run_follows (adm : p.Admissible m) (y : ℤ) : Follows p κ (run p κ y) y := by
  constructor
  · obtain ⟨h1, h2⟩ := to_small (x := y - (initial p κ + ∑ j ∈ range p.a₀, 2^j)) (n := p.a₀)
    rw [← h2, ← testBit_sum h1]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [run_eq, wanted, ite_eq_left (mem_range.mp hj)]
  · intro k hk r hr
    obtain ⟨hℓ, ht, room, -, -⟩ := adm.2.1 (k+1) (by omega) hk
    obtain ⟨h1, h2⟩ := to_small (x := (y - current p κ (run p κ y) k r) /
      2^(p.place (k+1) + p.t (k+1)*r) + 1) (n := p.t (k+1))
    rw [← h2, ← testBit_sum h1, word]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    congr 2
    have inside := p.place_inside hi hr
    have first := p.place_mono (Nat.zero_le k)
    rw [zero_add, Plan.place_one] at first
    have ex : ∃ k' < p.K, p.place (k'+1) ≤ p.place (k+1) + p.t (k+1)*r + i ∧
        p.place (k+1) + p.t (k+1)*r + i < p.place (k'+2) := ⟨k, hk, by omega, inside⟩
    have ek : ex.choose = k := by
      obtain ⟨-, a1, a2⟩ := ex.choose_spec
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : p.place (ex.choose+2) ≤ p.place (k+1) := p.place_mono hlt
        omega
      · have : p.place (k+2) ≤ p.place (ex.choose+1) := p.place_mono hlt
        omega
    rw [Plan.bits, run_eq, wanted, ite_eq_right (by omega), dite_eq_left ex]
    simp only [ek]
    have e1 : (p.place (k+1) + p.t (k+1)*r + i - p.place (k+1)) / p.t (k+1) = r := by
      rw [show p.place (k+1) + p.t (k+1)*r + i - p.place (k+1) = p.t (k+1)*r + i by omega,
        Nat.mul_add_div ht, Nat.div_eq_of_lt hi, add_zero]
    have e2 : (p.place (k+1) + p.t (k+1)*r + i - p.place (k+1)) % p.t (k+1) = i := by
      rw [show p.place (k+1) + p.t (k+1)*r + i - p.place (k+1) = p.t (k+1)*r + i by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    rw [e1, e2, current_congr (κ := κ) (c' := run p κ y) adm hk fun j hj => by
      rw [ite_eq_left (by omega)]]

/-! ## The number of candidate sets -/

/-- At most one point of each pair of checks and of the pair of parity points. -/
def Candidate (S : Finset (Names ℓ g)) : Prop :=
  ¬(.inl false ∈ S ∧ .inl true ∈ S) ∧
    ∀ j, ¬(.inr (.inr (j, false)) ∈ S ∧ .inr (.inr (j, true)) ∈ S)

theorem through_candidate {S : Finset (Names ℓ g)} (h : (through S).Nonempty) : Candidate S := by
  obtain ⟨r, hr⟩ := h
  have hr := (mem_filter.mp hr).2
  constructor
  · rintro ⟨h1, h2⟩
    have h1 := mem_parity.mp (hr h1)
    have h2 := mem_parity.mp (hr h2)
    rw [← h2] at h1
    cases h1
  · rintro j ⟨h1, h2⟩
    have h1 := mem_check.mp (hr h1)
    have h2 := mem_check.mp (hr h2)
    rw [h1] at h2
    cases h2

/-- At most one of two points. -/
abbrev Half := {A : Bool → Bool // ¬(A false = true ∧ A true = true)}

theorem half_card : Fintype.card Half = 3 := by decide +kernel

def candidateEquiv : {S : Finset (Names ℓ g) // Candidate S} ≃
    Half × (Fin (ℓ-1) → Bool) × (Fin g → Half) where
  toFun S := (⟨fun b => decide (.inl b ∈ S.1), by simpa using S.2.1⟩,
    fun i => decide (.inr (.inl i) ∈ S.1),
    fun j => ⟨fun b => decide (.inr (.inr (j, b)) ∈ S.1), by simpa using S.2.2 j⟩)
  invFun x := ⟨univ.filter fun p => match p with
      | .inl b => x.1.1 b = true
      | .inr (.inl i) => x.2.1 i = true
      | .inr (.inr (j, b)) => (x.2.2 j).1 b = true, by
    constructor
    · simpa using x.1.2
    · intro j
      simpa using (x.2.2 j).2⟩
  left_inv S := by
    refine Subtype.ext ?_
    ext p
    rcases p with b | i | ⟨j, b⟩ <;> simp
  right_inv x := by
    obtain ⟨⟨a, ha⟩, b, d⟩ := x
    simp only [mem_filter, mem_univ, true_and, Bool.decide_eq_true]

theorem candidate_card : #{S : Finset (Names ℓ g) | Candidate S} = 2^(ℓ-1) * 3^(g+1) := by
  rw [← Fintype.card_subtype, Fintype.card_congr candidateEquiv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, half_card, Fintype.card_bool]
  ring

/-! ## The recount -/

variable {C X : Type}

/-- Exclude or include each point, and keep the core points that all included points see. -/
def tally (F : Frame C X) : List X → Finset C → ℕ
  | [], A => 2^#A
  | x :: l, A => tally F l A + tally F l (A ∩ F.sees x)

theorem tally_sum (F : Frame C X) (l : List X) (hl : l.Nodup) : ∀ A,
    ∑ S ∈ l.toFinset.powerset, 2^#(A.filter fun c => ∀ x ∈ S, c ∈ F.sees x) = tally F l A := by
  induction l with
  | nil =>
    intro A
    simp [tally]
  | cons x l ih =>
    intro A
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    have h1 : x ∉ l.toFinset := by simpa using h1
    have e : (x :: l).toFinset = insert x l.toFinset := by
      ext z
      simp
    rw [e, sum_powerset_insert h1, tally, ← ih h2 A, ← ih h2 (A ∩ F.sees x)]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    congr 2
    ext c
    simp only [mem_filter, forall_mem_insert, mem_inter]
    tauto

/-- The recount of one level. -/
theorem recount [Fintype C] (F : Frame C X) {l : List X} (hl : l.Nodup) :
    F.part l.toFinset + 2^Fintype.card C = tally F l univ := by
  rw [← tally_sum F l hl, ← add_sum_erase _ _ (empty_mem_powerset _), add_comm]
  congr 1
  · simp
  · unfold Frame.part
    refine sum_congr ?_ fun S _ => rfl
    ext S
    rw [mem_filter, mem_erase, ← ne_empty_iff_nonempty, and_comm]

end Writing
end CliqueTopology
