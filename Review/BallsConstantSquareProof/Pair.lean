module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Two rows of a table with fixed margins: reallocating the discordant positions. -/

noncomputable section
namespace BallsSq
open Finset
open scoped Classical

abbrev Table (m n : ℕ) := Fin m → Fin n → Bool

def tables {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) : Finset (Table m n) :=
  univ.filter fun X => (∀ i, #{j | X i j = true} = r i) ∧ ∀ j, #{i | X i j = true} = c j

variable {m n : ℕ}

lemma desc_le (q : ℕ) : ∀ x w Δ : ℕ, x ≤ w → 2 * x ≤ w + Δ → x.descFactorial q * 2 ^ q ≤ 2 ^ Δ * w.descFactorial q := by
  induction q with
  | zero => intro x w Δ _ _; simp [Nat.one_le_two_pow]
  | succ q ih =>
    intro x w Δ h1 h2
    rcases x with _ | x
    · simp
    obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    rcases Δ with _ | Δ
    · have := ih x w 0 (by omega) (by omega)
      calc (x + 1) * x.descFactorial q * 2 ^ (q + 1) = (2 * (x + 1)) * (x.descFactorial q * 2 ^ q) := by ring
        _ ≤ (w + 1) * (2 ^ 0 * w.descFactorial q) := Nat.mul_le_mul (by omega) this
        _ = _ := by ring
    · have := ih x w Δ (by omega) (by omega)
      calc (x + 1) * x.descFactorial q * 2 ^ (q + 1) = (2 * (x + 1)) * (x.descFactorial q * 2 ^ q) := by ring
        _ ≤ (2 * (w + 1)) * (2 ^ Δ * w.descFactorial q) := Nat.mul_le_mul (by omega) this
        _ = _ := by ring

lemma choose_le (q x w Δ : ℕ) (h1 : x ≤ w) (h2 : 2 * x ≤ w + Δ) (hq : q ≤ x) :
    (w - q).choose (x - q) * 2 ^ q ≤ 2 ^ Δ * w.choose x := by
  have e := Nat.choose_mul (n := w) (k := x) (s := q) hq
  have d := desc_le q x w Δ h1 h2
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at d
  have d2 : x.choose q * 2 ^ q ≤ 2 ^ Δ * w.choose q := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos q)
    calc _ = q.factorial * x.choose q * 2 ^ q := by ring
      _ ≤ _ := d
      _ = _ := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos (hq.trans h1))
  calc w.choose q * ((w - q).choose (x - q) * 2 ^ q) = w.choose x * (x.choose q * 2 ^ q) := by rw [← mul_assoc, ← e]; ring
    _ ≤ w.choose x * (2 ^ Δ * w.choose q) := Nat.mul_le_mul_left _ d2
    _ = _ := by ring

lemma card_above {α : Type*} {D K : Finset α} (hK : K ⊆ D) (x Δ : ℕ) (h1 : x ≤ #D) (h2 : 2 * x ≤ #D + Δ) :
    #((powersetCard x D).filter fun S => K ⊆ S) * 2 ^ #K ≤ 2 ^ Δ * #(powersetCard x D) := by
  by_cases hq : #K ≤ x
  · have : #((powersetCard x D).filter fun S => K ⊆ S) ≤ #(powersetCard (x - #K) (D \ K)) := by
      refine card_le_card_of_injOn (fun S => S \ K) ?_ ?_
      · intro S hS
        have hS := mem_filter.1 hS
        have h3 := mem_powersetCard.1 hS.1
        refine mem_powersetCard.2 ⟨sdiff_subset_sdiff h3.1 le_rfl, ?_⟩
        rw [card_sdiff_of_subset hS.2, h3.2]
      · intro S hS S' hS' h
        have hS := (mem_filter.1 hS).2
        have hS' := (mem_filter.1 hS').2
        simp only at h
        rw [← sdiff_union_of_subset hS, h, sdiff_union_of_subset hS']
    refine (Nat.mul_le_mul_right _ this).trans ?_
    rw [card_powersetCard, card_powersetCard, card_sdiff_of_subset hK]
    exact choose_le _ _ _ _ h1 h2 hq
  · have : #((powersetCard x D).filter fun S => K ⊆ S) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro S hS h
      exact hq ((card_le_card h).trans (mem_powersetCard.1 hS).2.le)
    rw [this]; simp

/-- Rows I are constant equal to b on the columns J. -/
def On (I : Finset (Fin m)) (J : Finset (Fin n)) (b : Bool) (X : Table m n) : Prop := ∀ i ∈ I, ∀ j ∈ J, X i j = b

def good (r : Fin m → ℕ) (c : Fin n → ℕ) (I : Finset (Fin m)) (J : Finset (Fin n)) (b : Bool) : Finset (Table m n) :=
  (tables r c).filter (On I J b)

/-- The data that remain when the discordant positions of rows i, j are reallocated. -/
def key (i j : Fin m) (X : Table m n) : Table m n × (Fin n → Bool × Bool) :=
  (fun k => if k = i ∨ k = j then fun _ => false else X k, fun c => (X i c && X j c, X i c || X j c))

def disc (i j : Fin m) (X : Table m n) : Finset (Fin n) := univ.filter fun c => X i c ≠ X j c

def side (b : Bool) (i j : Fin m) (X : Table m n) : Finset (Fin n) := (disc i j X).filter fun c => X i c = b

/-- Reallocation: row i gets b on S and the other bit on the rest of the discordant positions. -/
def put (b : Bool) (i j : Fin m) (X : Table m n) (S : Finset (Fin n)) : Table m n := fun k c =>
  if c ∈ disc i j X ∧ k = i then (if c ∈ S then b else !b) else
  if c ∈ disc i j X ∧ k = j then (if c ∈ S then !b else b) else X k c

lemma key_other {i j : Fin m} {X Y : Table m n} (h : key i j X = key i j Y) {k : Fin m} (hi : k ≠ i) (hj : k ≠ j) : X k = Y k := by
  have := congrFun (congrArg Prod.fst h) k
  simpa [key, hi, hj] using this

lemma key_pair {i j : Fin m} {X Y : Table m n} (h : key i j X = key i j Y) (c : Fin n) :
    (X i c && X j c) = (Y i c && Y j c) ∧ (X i c || X j c) = (Y i c || Y j c) := by
  have := congrFun (congrArg Prod.snd h) c
  simpa [key] using this

lemma key_disc {i j : Fin m} {X Y : Table m n} (h : key i j X = key i j Y) : disc i j X = disc i j Y := by
  ext c
  have := key_pair h c
  simp only [disc, mem_filter, mem_univ, true_and]
  revert this; cases X i c <;> cases X j c <;> cases Y i c <;> cases Y j c <;> simp

lemma card_bits (b : Bool) (x : Fin n → Bool) (y : Fin n → Bool) :
    (#{c | x c = true} : ℤ) - #{c | y c = true} =
      (if b then 1 else -1) * ((#{c | x c ≠ y c ∧ x c = b} : ℤ) - #{c | x c ≠ y c ∧ ¬ x c = b}) := by
  simp only [card_filter, Nat.cast_sum]
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  cases x c <;> cases y c <;> cases b <;> simp

lemma side_card {r : Fin m → ℕ} {c : Fin n → ℕ} {i j : Fin m} {X : Table m n} (hX : X ∈ tables r c) (b : Bool) :
    (2 * #(side b i j X) : ℤ) = #(disc i j X) + (if b then 1 else -1) * ((r i : ℤ) - r j) := by
  have h := (mem_filter.1 hX).2.1
  have e := card_bits b (X i) (X j)
  rw [h i, h j] at e
  have e2 : #(side b i j X) + #{c | X i c ≠ X j c ∧ ¬ X i c = b} = #(disc i j X) := by
    rw [← card_filter_add_card_filter_not (s := disc i j X) (fun c => X i c = b)]
    unfold side disc; simp only [filter_filter]
  have e3 : #(side b i j X) = #{c | X i c ≠ X j c ∧ X i c = b} := by unfold side disc; rw [filter_filter]
  rw [← e3] at e
  have e4 : (#(side b i j X) : ℤ) + #{c | X i c ≠ X j c ∧ ¬ X i c = b} = #(disc i j X) := by exact_mod_cast e2
  generalize (#{c | X i c ≠ X j c ∧ ¬ X i c = b}) = y at e e4
  cases b <;> simp at e ⊢ <;> linarith

set_option maxHeartbeats 800000 in
lemma refill {r : Fin m → ℕ} {c : Fin n → ℕ} {i j : Fin m} (hij : i ≠ j)
    {I : Finset (Fin m)} (hi : i ∉ I) (hj : j ∉ I) (J : Finset (Fin n)) (b : Bool) {X₀ : Table m n} (hX₀ : X₀ ∈ good r c I J b)
    {D : Finset (Fin n)} (hD : D = disc i j X₀) {x : ℕ} (hx : x = #(side b i j X₀)) :
    #(powersetCard x D) ≤ #((good r c I J b).filter fun X => key i j X = key i j X₀) := by
  have hT₀ := (mem_filter.1 hX₀).1
  have hji := hij.symm
  have pi : ∀ S c, put b i j X₀ S i c = if c ∈ D then (if c ∈ S then b else !b) else X₀ i c := by
    intro S c; unfold put; rw [← hD]; by_cases h : c ∈ D <;> simp [h]
  have pj : ∀ S c, put b i j X₀ S j c = if c ∈ D then (if c ∈ S then !b else b) else X₀ j c := by
    intro S c; unfold put; rw [← hD]; by_cases h : c ∈ D <;> simp [h, hji]
  have pk : ∀ S k, k ≠ i → k ≠ j → put b i j X₀ S k = X₀ k := by
    intro S k h1 h2; funext c; unfold put; simp [h1, h2]
  have hd : ∀ S, disc i j (put b i j X₀ S) = D := by
    intro S; ext c
    simp only [disc, mem_filter, mem_univ, true_and, pi, pj]
    by_cases h : c ∈ D
    · by_cases h2 : c ∈ S <;> cases b <;> simp [h, h2]
    · simp only [h, ite_false, iff_false, not_not]
      rw [hD] at h; simpa [disc] using h
  have hs : ∀ S, S ⊆ D → side b i j (put b i j X₀ S) = S := by
    intro S hS; ext c
    simp only [side, hd, mem_filter, pi]
    by_cases h : c ∈ D
    · by_cases h2 : c ∈ S <;> cases b <;> simp [h, h2]
    · simp only [h, false_and, false_iff]; exact fun h3 => h (hS h3)
  have hkey : ∀ S, key i j (put b i j X₀ S) = key i j X₀ := by
    intro S
    refine Prod.ext ?_ ?_
    · funext k; unfold key; dsimp only
      by_cases h : k = i ∨ k = j
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right h]; push Not at h; exact pk S k h.1 h.2
    · funext c; unfold key; dsimp only; rw [pi, pj]
      by_cases h : c ∈ D
      · have h3 := h
        rw [hD] at h3; simp only [disc, mem_filter, mem_univ, true_and] at h3
        rw [ite_eq_left h, ite_eq_left h]
        revert h3
        by_cases h2 : c ∈ S <;> cases b <;> cases X₀ i c <;> cases X₀ j c <;> simp [h2]
      · simp [h]
  refine card_le_card_of_injOn (put b i j X₀) ?_ ?_
  · intro S hS
    have hS := mem_powersetCard.1 hS
    have hrow := (mem_filter.1 hT₀).2.1
    have hcol := (mem_filter.1 hT₀).2.2
    have a1 := side_card (i := i) (j := j) hT₀ b
    have key1 : ((#{c | put b i j X₀ S i c = true} : ℤ) - #{c | put b i j X₀ S j c = true}) = (r i : ℤ) - r j := by
      have e := card_bits b (put b i j X₀ S i) (put b i j X₀ S j)
      have e3 : #{c | put b i j X₀ S i c ≠ put b i j X₀ S j c ∧ put b i j X₀ S i c = b} = x := by
        rw [← hS.2]; conv_rhs => rw [← hs S hS.1]
        unfold side disc; rw [filter_filter]
      have e2 : #(side b i j (put b i j X₀ S)) + #{c | put b i j X₀ S i c ≠ put b i j X₀ S j c ∧ ¬ put b i j X₀ S i c = b} = #D := by
        rw [← hd S, ← card_filter_add_card_filter_not (s := disc i j (put b i j X₀ S)) (fun c => put b i j X₀ S i c = b)]
        unfold side disc; simp only [filter_filter]
      rw [hs S hS.1, hS.2] at e2
      rw [e3] at e
      rw [← hx, ← hD] at a1
      have e4 : (x : ℤ) + #{c | put b i j X₀ S i c ≠ put b i j X₀ S j c ∧ ¬ put b i j X₀ S i c = b} = #D := by exact_mod_cast e2
      generalize (#{c | put b i j X₀ S i c ≠ put b i j X₀ S j c ∧ ¬ put b i j X₀ S i c = b}) = y at e e4
      generalize ((#{c | put b i j X₀ S i c = true} : ℕ) : ℤ) = y1 at e ⊢
      generalize ((#{c | put b i j X₀ S j c = true} : ℕ) : ℤ) = y2 at e ⊢
      cases b <;> simp at a1 e ⊢ <;> linarith
    have hcolsum : ∀ c, (put b i j X₀ S i c).toNat + (put b i j X₀ S j c).toNat = (X₀ i c).toNat + (X₀ j c).toNat := by
      intro c
      have := key_pair (hkey S) c
      revert this
      cases put b i j X₀ S i c <;> cases put b i j X₀ S j c <;> cases X₀ i c <;> cases X₀ j c <;> simp
    have key2 : (#{c | put b i j X₀ S i c = true} : ℤ) + #{c | put b i j X₀ S j c = true} = (r i : ℤ) + r j := by
      have hb : ∀ x : Fin n → Bool, #{c | x c = true} = ∑ c, (x c).toNat := by
        intro x; rw [card_filter]; refine sum_congr rfl fun c _ => ?_; cases x c <;> simp
      have : #{c | put b i j X₀ S i c = true} + #{c | put b i j X₀ S j c = true} = r i + r j := by
        rw [← hrow i, ← hrow j, hb, hb, hb, hb, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun c _ => hcolsum c
      exact_mod_cast this
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩, hkey S⟩
    · intro k
      by_cases h1 : k = i
      · rw [h1]; omega
      by_cases h2 : k = j
      · rw [h2]; omega
      rw [pk S k h1 h2]; exact hrow k
    · intro c
      rw [← hcol c, card_filter, card_filter]
      have hb : ∀ x : Bool, (if x = true then 1 else 0) = x.toNat := by intro x; cases x <;> rfl
      simp only [hb]
      have hs1 : ∀ g : Fin m → ℕ, ∑ k, g k = g i + g j + ∑ k ∈ (univ.erase i).erase j, g k := by
        intro g
        rw [add_assoc, add_sum_erase _ _ (mem_erase.2 ⟨hji, mem_univ j⟩), add_sum_erase _ _ (mem_univ i)]
      rw [hs1, hs1 fun k => (X₀ k c).toNat, hcolsum c]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_erase.1 hk
      rw [pk S k (mem_erase.1 hk.2).1 hk.1]
    · intro k hk c hc
      rw [pk S k (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk))]
      exact (mem_filter.1 hX₀).2 k hk c hc
  · intro S hS S' hS' h
    rw [← hs S (mem_powersetCard.1 hS).1, h, hs S' (mem_powersetCard.1 hS').1]

set_option maxHeartbeats 1000000 in
lemma pair {r : Fin m → ℕ} {c : Fin n → ℕ} {Δ : ℕ} (hΔ : ∀ i j, r i ≤ r j + Δ) {i j : Fin m} (hij : i ≠ j)
    {I : Finset (Fin m)} (hi : i ∉ I) (hj : j ∉ I) (J : Finset (Fin n)) (b : Bool) :
    ∑ X ∈ good r c (insert i I) J b, 2 ^ #{c ∈ J | X i c ≠ X j c} ≤ 2 ^ Δ * #(good r c I J b) := by
  have hsub : good r c (insert i I) J b ⊆ good r c I J b := by
    intro X hX
    have := mem_filter.1 hX
    exact mem_filter.2 ⟨this.1, fun k hk => this.2 k (mem_insert_of_mem hk)⟩
  have hm : ∀ X ∈ good r c (insert i I) J b, key i j X ∈ (good r c I J b).image (key i j) :=
    fun X hX => mem_image_of_mem _ (hsub hX)
  rw [← sum_fiberwise_of_maps_to hm, card_eq_sum_card_image (key i j) (good r c I J b), mul_sum]
  refine sum_le_sum fun κ hκ => ?_
  obtain ⟨X₀, hX₀, rfl⟩ := mem_image.1 hκ
  have hT₀ := (mem_filter.1 hX₀).1
  obtain ⟨D, hD⟩ : ∃ D, D = disc i j X₀ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = J ∩ D := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = #(side b i j X₀) := ⟨_, rfl⟩
  have hx1 : x ≤ #D := by rw [hx, hD]; exact card_filter_le _ _
  have hx2 : 2 * x ≤ #D + Δ := by
    have := side_card (i := i) (j := j) hT₀ b
    have a1 := hΔ i j
    have a2 := hΔ j i
    rw [hx, hD]
    cases b <;> simp at this <;> omega
  -- every table of the fiber is determined by its side
  have hside : ∀ X, X ∈ tables r c → key i j X = key i j X₀ → side b i j X ∈ powersetCard x D := by
    intro X hX hk
    refine mem_powersetCard.2 ⟨by rw [hD, ← key_disc hk]; exact filter_subset _ _, ?_⟩
    have a1 := side_card (i := i) (j := j) hT₀ b
    have a2 := side_card (i := i) (j := j) hX b
    rw [key_disc hk] at a2
    omega
  have hinj : ∀ X Y, key i j X = key i j X₀ → key i j Y = key i j X₀ → side b i j X = side b i j Y → X = Y := by
    intro X Y hX hY h
    have hXY := hX.trans hY.symm
    have : ∀ c, X i c = Y i c ∧ X j c = Y j c := by
      intro c
      have h1 := key_pair hXY c
      have h2 : c ∈ side b i j X ↔ c ∈ side b i j Y := by rw [h]
      simp only [side, disc, mem_filter, mem_univ, true_and] at h2
      revert h1 h2
      cases X i c <;> cases X j c <;> cases Y i c <;> cases Y j c <;> cases b <;> simp
    funext k c
    by_cases h1 : k = i
    · rw [h1]; exact (this c).1
    by_cases h2 : k = j
    · rw [h2]; exact (this c).2
    exact congrFun (key_other hXY h1 h2) c
  -- the left side
  have hleft : ∑ X ∈ good r c (insert i I) J b with key i j X = key i j X₀, 2 ^ #{c ∈ J | X i c ≠ X j c} ≤
      #((powersetCard x D).filter fun S => K ⊆ S) * 2 ^ #K := by
    have : ∀ X ∈ (good r c (insert i I) J b).filter (fun X => key i j X = key i j X₀), 2 ^ #{c ∈ J | X i c ≠ X j c} = 2 ^ #K := by
      intro X hX
      have : ({c ∈ J | X i c ≠ X j c} : Finset (Fin n)) = K := by
        rw [hK, hD, ← key_disc (mem_filter.1 hX).2]
        ext c; simp [disc]
      rw [this]
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (card_le_card_of_injOn (side b i j) ?_ ?_)
    · intro X hX
      have h1 := mem_filter.1 hX
      have h2 := mem_filter.1 h1.1
      refine mem_filter.2 ⟨hside X h2.1 h1.2, ?_⟩
      intro c hc
      rw [hK, hD, ← key_disc h1.2] at hc
      have hc := mem_inter.1 hc
      exact mem_filter.2 ⟨hc.2, h2.2 i (mem_insert_self _ _) c hc.1⟩
    · intro X hX Y hY h
      exact hinj X Y (mem_filter.1 hX).2 (mem_filter.1 hY).2 h
  have hright := refill hij hi hj J b hX₀ hD hx
  have hKD : K ⊆ D := by rw [hK]; exact inter_subset_right
  have habove := card_above hKD x Δ hx1 hx2
  refine le_trans ?_ (Nat.mul_le_mul_left (2 ^ Δ) hright)
  refine le_trans ?_ habove
  convert hleft

end BallsSq
