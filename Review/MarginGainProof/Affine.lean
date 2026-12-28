module

public import Review.MarginGainProof.Rest

@[expose] public section

/-! # An affine function of two inputs is seldom binary -/

noncomputable section
namespace MarginGain
open Finset MarginCost MarginLowRank MarginGood
open scoped Classical

variable {J : Type} [Fintype J]

/-- The weight of the other entries. -/
def others (p : ℝ) (i : J) (x : J → Bool) : ℝ := ∏ i' ∈ univ.erase i, if x i' then p else 1 - p

lemma bt_split (p : ℝ) (i : J) (x : J → Bool) : bt p x = (if x i then p else 1 - p) * others p i x :=
  (mul_prod_erase univ (fun i => if x i then p else 1 - p) (mem_univ i)).symm

lemma others_update (p : ℝ) (i : J) (x : J → Bool) (b : Bool) : others p i (Function.update x i b) = others p i x :=
  prod_congr rfl fun i' h => by rw [Function.update_of_ne (ne_of_mem_erase h)]

/-- One entry is drawn again. -/
def again (p : ℝ) (i : J) (f : (J → Bool) → ℝ) (x : J → Bool) : ℝ :=
  p * f (Function.update x i true) + (1 - p) * f (Function.update x i false)

lemma resample (p : ℝ) (i : J) (f : (J → Bool) → ℝ) : ∑ x, bt p x * f x = ∑ x, bt p x * again p i f x := by
  let fl : (J → Bool) → (J → Bool) := fun x => Function.update x i (!x i)
  have inv : Function.Involutive fl := by
    intro x; funext i'
    by_cases h : i' = i
    · subst h; simp [fl]
    · simp [fl, Function.update_of_ne h]
  have fold : ∀ g : (J → Bool) → ℝ, 2 * ∑ x, g x = ∑ x, (g x + g (fl x)) := by
    intro g
    rw [sum_add_distrib, two_mul]
    congr 1
    exact (Equiv.sum_comp inv.toPerm g).symm
  have : 2 * ∑ x, bt p x * f x = 2 * ∑ x, bt p x * again p i f x := by
    rw [fold, fold]
    apply sum_congr rfl
    intro x _
    have e1 : ∀ b, x i = b → x = Function.update x i b := fun b h => by rw [← h, Function.update_eq_self]
    have e2 : ∀ b, again p i f (Function.update x i b) = again p i f x := by
      intro b; unfold again; rw [Function.update_idem, Function.update_idem]
    have e3 : ∀ b, bt p (Function.update x i b) = (if b then p else 1 - p) * others p i x := by
      intro b; rw [bt_split p i, others_update, Function.update_self]
    simp only [fl]
    rw [e2, e3, bt_split p i x]
    cases h : x i
    · have := e1 _ h
      simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      unfold again
      rw [← this]; ring
    · have := e1 _ h
      simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      unfold again
      rw [← this]; ring
  linarith

/-- The value of the affine function. -/
def val (μ : J → ℚ) (q : ℚ) (x : J → Bool) : ℚ := q - ∑ i, if x i then μ i else 0

def Binary (y : ℚ) : Prop := y = 0 ∨ y = 1

lemma val_two (μ : J → ℚ) (q : ℚ) {i₁ i₂ : J} (h : i₁ ≠ i₂) (x : J → Bool) :
    ∃ s₁ s₂, ¬ Binary (val μ q (Function.update (Function.update x i₂ s₂) i₁ s₁)) ∨ μ i₁ = 0 ∨ μ i₂ = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℚ, ∀ s₁ s₂, val μ q (Function.update (Function.update x i₂ s₂) i₁ s₁) =
      c - (if s₁ then μ i₁ else 0) - (if s₂ then μ i₂ else 0) := by
    refine ⟨q - ∑ i ∈ (univ.erase i₁).erase i₂, if x i then μ i else 0, fun s₁ s₂ => ?_⟩
    unfold val
    rw [← add_sum_erase _ _ (mem_univ i₁), ← add_sum_erase _ _ (mem_erase.2 ⟨h.symm, mem_univ i₂⟩)]
    rw [Function.update_self, Function.update_of_ne h.symm, Function.update_self]
    have : ∑ i ∈ (univ.erase i₁).erase i₂, (if Function.update (Function.update x i₂ s₂) i₁ s₁ i then μ i else 0) =
        ∑ i ∈ (univ.erase i₁).erase i₂, if x i then μ i else 0 := by
      apply sum_congr rfl; intro i hi
      obtain ⟨h1, h2⟩ := mem_erase.1 hi
      rw [Function.update_of_ne (ne_of_mem_erase h2), Function.update_of_ne h1]
    rw [this]; ring
  by_contra hn
  push Not at hn
  have a := (hn false false)
  have b := (hn true false).1
  have d := (hn false true).1
  have e := (hn true true).1
  have a1 := a.1
  obtain ⟨-, m1, m2⟩ := a
  rw [hc] at a1 b d e
  unfold Binary at a1 b d e
  simp only [ite_true, Bool.false_eq_true, ite_false, sub_zero] at a1 b d e
  rcases a1 with a1 | a1 <;> rcases b with b | b <;> rcases d with d | d <;> rcases e with e | e <;>
    first
      | exact m1 (by linarith)
      | exact m2 (by linarith)
      | linarith

theorem two_inputs {η p : ℝ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (μ : J → ℚ) (q : ℚ) {i₁ i₂ : J} (h : i₁ ≠ i₂)
    (h1 : μ i₁ ≠ 0) (h2 : μ i₂ ≠ 0) : ∑ x, (if Binary (val μ q x) then bt p x else 0) ≤ 1 - η ^ 2 := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  let F : (J → Bool) → ℝ := fun x => if Binary (val μ q x) then 0 else 1
  have F0 : ∀ x, 0 ≤ F x := fun x => by simp only [F]; split_ifs <;> norm_num
  have low : ∀ x, η ^ 2 ≤ again p i₂ (again p i₁ F) x := by
    intro x
    obtain ⟨s₁, s₂, hs⟩ := val_two μ q h x
    have hs := hs.resolve_right (by tauto)
    have Fs : F (Function.update (Function.update x i₂ s₂) i₁ s₁) = 1 := ite_eq_right hs
    have in1 : η ≤ again p i₁ F (Function.update x i₂ s₂) := by
      unfold again
      have a := F0 (Function.update (Function.update x i₂ s₂) i₁ true)
      have b := F0 (Function.update (Function.update x i₂ s₂) i₁ false)
      cases s₁
      · rw [Fs]; have := mul_nonneg p0.le a; linarith
      · rw [Fs]; have := mul_nonneg q0.le b; linarith
    have nn : ∀ y, 0 ≤ again p i₁ F y := fun y => by
      unfold again; have := mul_nonneg p0.le (F0 (Function.update y i₁ true)); have := mul_nonneg q0.le (F0 (Function.update y i₁ false)); linarith
    have a := nn (Function.update x i₂ true)
    have b := nn (Function.update x i₂ false)
    show η ^ 2 ≤ p * again p i₁ F (Function.update x i₂ true) + (1 - p) * again p i₁ F (Function.update x i₂ false)
    cases s₂
    · have x1 : η * η ≤ (1 - p) * again p i₁ F (Function.update x i₂ false) := mul_le_mul (by linarith) in1 hη.le q0.le
      have := mul_nonneg p0.le a; nlinarith
    · have x1 : η * η ≤ p * again p i₁ F (Function.update x i₂ true) := mul_le_mul p1 in1 hη.le p0.le
      have := mul_nonneg q0.le b; nlinarith
  have tot : η ^ 2 ≤ ∑ x, bt p x * F x := by
    rw [resample p i₁, resample p i₂]
    calc η ^ 2 = ∑ x : J → Bool, bt p x * η ^ 2 := by rw [← sum_mul, bt_sum, one_mul]
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (low x) (bt_nonneg p0.le (by linarith) x)
  have sp : ∑ x, (if Binary (val μ q x) then bt p x else 0) = 1 - ∑ x, bt p x * F x := by
    rw [← bt_sum (J := J) p, ← sum_sub_distrib]
    apply sum_congr rfl; intro x _
    simp only [F]; split_ifs <;> ring
  linarith

/-- Free rows for which the affine function is binary in every column. -/
theorem affine_count {η p : ℝ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (n a : ℕ) (μ : J → ℚ) (q : ℚ) {i₁ i₂ : J} (h : i₁ ≠ i₂)
    (h1 : μ i₁ ≠ 0) (h2 : μ i₂ ≠ 0) :
    (#{C : J → Fin n → Bool | (∀ i, ∑ j, (C i j).toNat = a) ∧ ∀ j, Binary (val μ q fun i => C i j)} : ℝ) *
      MarginLower.rowWeight p n a ^ Fintype.card J ≤ (1 - η ^ 2) ^ n := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  let g : (J → Bool) → ℝ := fun x => if Binary (val μ q x) then bt p x else 0
  have g0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; split_ifs
    · exact bt_nonneg p0.le (by linarith) x
    · exact le_rfl
  have pw : (∑ x, g x) ^ n = ∑ Z : Fin n → J → Bool, ∏ j, g (Z j) := by
    have := sum_pow' (univ : Finset (J → Bool)) g n
    rw [this]
    apply sum_congr (by ext; simp) fun _ _ => rfl
  calc _ = ∑ C ∈ ({C : J → Fin n → Bool | (∀ i, ∑ j, (C i j).toNat = a) ∧ ∀ j, Binary (val μ q fun i => C i j)} : Finset _),
          ∏ j, g fun i => C i j := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro C hC
        obtain ⟨-, r, b⟩ := mem_filter.1 hC
        have : ∀ j, g (fun i => C i j) = ∏ i, if C i j then p else 1 - p := fun j => ite_eq_left (b j)
        simp only [this]
        rw [prod_comm]
        simp only [row_bits p fun j => C _ j, r, prod_const, card_univ]
    _ ≤ ∑ C : J → Fin n → Bool, ∏ j, g fun i => C i j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => g0 _
    _ = ∑ Z : Fin n → J → Bool, ∏ j, g (Z j) :=
        Fintype.sum_equiv (Equiv.piComm fun (_ : J) (_ : Fin n) => Bool) _ _ fun C => rfl
    _ = (∑ x, g x) ^ n := pw.symm
    _ ≤ _ := by
        have := two_inputs hη p1 p2 μ q h h1 h2
        exact pow_le_pow_left₀ (sum_nonneg fun x _ => g0 x) this n

/-- An injection into a set given by a predicate, for any instances. -/
lemma card_le_filter {α β : Type} {i : Fintype β} (s : Finset α) (Q : β → Prop) {inst : DecidablePred Q} (f : α → β)
    (maps : ∀ x ∈ s, Q (f x)) (inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    #s ≤ #(@filter β Q inst (@univ β i)) :=
  card_le_card_of_injOn f (fun x hx => mem_coe.2 (mem_filter.2 ⟨mem_univ _, maps x hx⟩)) inj

/-- The rows of U satisfying k given relations, one of them with two free inputs. -/
theorem relation_count {η p : ℝ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (n a k : ℕ) (P : Fin k ↪ J) (l : Fin k → J → ℚ)
    (hl : ∀ b b', l b (P b') = if b = b' then 1 else 0) (q : Fin k → ℚ) (b₀ : Fin k) {i₁ i₂ : J} (h : i₁ ≠ i₂)
    (f1 : ∀ b, i₁ ≠ P b) (f2 : ∀ b, i₂ ≠ P b) (h1 : l b₀ i₁ ≠ 0) (h2 : l b₀ i₂ ≠ 0) :
    (#{A : J → Fin n → Bool | (∀ i, ∑ j, (A i j).toNat = a) ∧ ∀ b j, ∑ i, (if A i j then l b i else 0) = q b} : ℝ) *
      MarginLower.rowWeight p n a ^ Fintype.card J ≤ (1 - η ^ 2) ^ n * MarginLower.rowWeight p n a ^ k := by
  have ω0 : 0 ≤ MarginLower.rowWeight p n a := by
    have : 0 ≤ p := by linarith
    have : 0 ≤ 1 - p := by linarith
    unfold MarginLower.rowWeight; positivity
  let E := {i : J // ∀ b, i ≠ P b}
  have cE : Fintype.card J = Fintype.card E + k := by
    have h1 : Fintype.card E = #(univ \ univ.map P) := by
      rw [Fintype.card_subtype]; congr 1
      ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_map, not_exists, ne_eq, eq_comm]
    have h2 := card_sdiff_add_card_eq_card (subset_univ (univ.map P))
    rw [card_map, card_univ, card_univ, Fintype.card_fin] at h2
    omega
  -- the value in a pivot row
  have pivot : ∀ A : J → Fin n → Bool, (∀ b j, ∑ i, (if A i j then l b i else 0) = q b) → ∀ b j,
      (if A (P b) j then (1 : ℚ) else 0) = val (fun i : E => l b i) (q b) fun i => A i j := by
    intro A hA b j
    unfold val
    rw [← hA b j, ← Fintype.sum_subtype_add_sum_subtype (fun i => ∀ b, i ≠ P b) (fun i => if A i j then l b i else 0)]
    have e1 : ∑ i : {i // ¬ ∀ b, i ≠ P b}, (if A i j then l b i else 0) = if A (P b) j then 1 else 0 := by
      rw [sum_eq_single ⟨P b, fun h => h b rfl⟩]
      · show (if A (P b) j then l b (P b) else 0) = _
        rw [hl, ite_eq_left rfl]
      · rintro ⟨i, hi⟩ - ne
        push Not at hi
        obtain ⟨b', rfl⟩ := hi
        show (if A (P b') j then l b (P b') else 0) = 0
        have z : l b (P b') = 0 := by rw [hl]; exact ite_eq_right (by rintro rfl; exact ne rfl)
        rw [z, ite_self]
      · intro h; exact absurd (mem_univ _) h
    rw [e1]; ring
  have cnt := affine_count hη p1 p2 n a (fun i : E => l b₀ i) (q b₀) (i₁ := ⟨i₁, f1⟩) (i₂ := ⟨i₂, f2⟩)
    (fun e => h (congrArg Subtype.val e)) h1 h2
  rw [cE, pow_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)) cnt) (by positivity)
  refine card_le_filter _ _ (fun A (i : E) => A i) ?_ ?_
  · intro A hA
    obtain ⟨-, r, hq⟩ := mem_filter.1 hA
    refine ⟨fun i => r i, fun j => ?_⟩
    rw [← pivot A hq b₀ j]
    unfold Binary; split_ifs <;> simp
  · intro A hA A' hA' e
    obtain ⟨-, r, hq⟩ := mem_filter.1 hA
    obtain ⟨-, r', hq'⟩ := mem_filter.1 hA'
    funext i j
    by_cases hi : ∀ b, i ≠ P b
    · exact congrFun (congrFun e ⟨i, hi⟩) j
    · push Not at hi
      obtain ⟨b, rfl⟩ := hi
      have e1 := pivot A hq b j
      have e2 := pivot A' hq' b j
      have e3 : (fun i : E => A i j) = fun i : E => A' i j := funext fun i => congrFun (congrFun e i) j
      rw [e3, ← e2] at e1
      cases h : A (P b) j <;> cases h' : A' (P b) j <;> simp [h, h'] at e1 ⊢

end MarginGain
