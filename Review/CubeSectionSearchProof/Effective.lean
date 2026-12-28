module

public import Review.CubeSectionSearchProof.Numbers

@[expose] public section
/-! # Finding the words of the circuits -/

noncomputable section
namespace CubeSearch
open Finset FiniteMath.Verification
open CubeSectionThresholds (Circuit twos coeff Encodes)
open scoped Classical

/-! ## Correctness of the numbers -/

lemma zb_inj {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) (h : zb n x = zb n y) : x = y := by
  refine bits_ext hx hy fun i hi => ?_
  have := congrFun h ⟨i, hi⟩
  simpa [zb] using this

lemma zb_surj {n : ℕ} (v : Fin n → Bool) : ∃ x < 2^n, zb n x = v := by
  obtain ⟨x, hx, h⟩ := exists_bits n fun i => ∃ h : i < n, v ⟨i, h⟩ = true
  refine ⟨x, hx, ?_⟩
  funext i
  have := h i i.2
  rw [Bool.eq_iff_iff]
  simp only [zb, decide_eq_true_eq, this]
  simp

lemma count_zb {n : ℕ} (Q : ℕ → Prop) (F : Finset (Fin n → Bool)) (h : ∀ x < 2^n, (Q x ↔ zb n x ∈ F)) :
    (∑ x ∈ range (2^n), if Q x then 1 else 0) = #F := by
  rw [← card_filter]
  refine card_bij (fun x _ => zb n x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, h2⟩ := mem_filter.mp hx
    exact (h x (mem_range.mp hx)).mp h2
  · intro x hx y hy hxy
    exact zb_inj (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1) hxy
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := zb_surj v
    exact ⟨x, mem_filter.mpr ⟨mem_range.mpr hx, (h x hx).mpr hv⟩, rfl⟩

lemma zb_toNat {n x : ℕ} (i : Fin n) : (zb n x i).toNat = bit x i := by
  rcases bit_le x i with h | h <;> simp [zb, h]

lemma coeff_zb {k m L z : ℕ} (hL : 1 ≤ L) (j : Fin m) (l : Fin (k+2)) :
    coeff (zb (m*(k+2)*L) z) j l = posN k L z j l - negN k L z j l := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hL
  unfold coeff twos posN negN
  rw [Fin.sum_univ_castSucc, sub_eq_add_neg]
  have hv : ∀ i : Fin (L+1), ((finProdFinEquiv (finProdFinEquiv (j, l), i) : Fin (m*(k+2)*(L+1))) : ℕ) =
      i + (L+1)*(l + (k+2)*j) := by intro i; rfl
  simp only [zb, hv, Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, decide_eq_true_eq]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun i => bit z (i + (L+1)*(l + (k+2)*j)) * 2^i)]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    have h1 : ¬ (i:ℕ) = L := by have := i.2; omega
    rw [ite_eq_right h1]
    rcases bit_le z (i + (L+1)*(l + (k+2)*j)) with h | h <;> simp [h]
  · rcases bit_le z (L + (L+1)*(l + (k+2)*j)) with h | h <;> simp [h]

lemma encodes_zb {k m L z : ℕ} (hL : 1 ≤ L) : Encodes (zb (m*(k+2)*L) z) ↔ encN k m L z := by
  unfold Encodes encN
  constructor
  · intro h j hj h1
    apply h ⟨j, hj⟩
    rw [coeff_zb hL, Fin.val_last, sub_eq_zero]; exact_mod_cast h1
  · intro h j h1
    rw [coeff_zb hL, Fin.val_last, sub_eq_zero] at h1
    exact h j j.2 (by exact_mod_cast h1)

lemma solCount_zb {k m L z : ℕ} (hL : 1 ≤ L) :
    CubeSectionThresholds.Thr.solCount (zb (m*(k+2)*L) z) = cntN k m L z := by
  symm
  unfold CubeSectionThresholds.Thr.solCount cntN
  rw [← count_zb (fun x => ∀ j < m, passN k L z j x)]
  · exact sum_congr rfl fun x _ => by congr
  intro x hx
  rw [mem_filter, and_iff_right (mem_univ _)]
  have key : ∀ j : Fin m, passN k L z j x ↔
      (coeff (zb (m*(k+2)*L) z) j 0 + ∑ i : Fin k, coeff (zb (m*(k+2)*L) z) j ⟨i + 1, by omega⟩ * ((zb k x i).toNat : ℤ) = 0 ∨
       coeff (zb (m*(k+2)*L) z) j 0 + ∑ i : Fin k, coeff (zb (m*(k+2)*L) z) j ⟨i + 1, by omega⟩ * ((zb k x i).toNat : ℤ) =
        coeff (zb (m*(k+2)*L) z) j (Fin.last (k+1))) := by
    intro j
    simp only [coeff_zb hL, zb_toNat, Fin.val_last, Fin.val_zero, sub_mul, sum_sub_distrib]
    unfold passN
    rw [← Fin.sum_univ_eq_sum_range (fun i => posN k L z j (i+1) * bit x i),
      ← Fin.sum_univ_eq_sum_range (fun i => negN k L z j (i+1) * bit x i)]
    zify
    constructor <;> rintro (h | h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  exact ⟨fun h j => (key j).mp (h j j.2), fun h j hj => (key ⟨j, hj⟩).mpr (h ⟨j, hj⟩)⟩

/-! ## The search -/

def depthN (b : ℕ) : ℕ := CubeStrict.depthBound (4*b*b)
def expN (b : ℕ) : ℕ :=
  CubeStrict.sizeBound (4*b*b) (CubeStrict.subBound (4*b*b) ((2^(4*b*b) + 1) * b))

lemma prim_depth : Primrec depthN := by
  have : Primrec fun b : ℕ => 8 * (4*b*b+1) + 24 := by prim
  exact this
lemma prim_exp : Primrec expN := by
  have h0 : Primrec fun p : ℕ × ℕ => CubeStrict.sizeBound p.1 p.2 := by
    unfold CubeStrict.sizeBound CubeSectionThresholds.Thr.eT; prim
  have h1 : Primrec fun p : ℕ × ℕ => CubeStrict.subBound p.1 p.2 := by
    unfold CubeStrict.subBound; prim
  exact h0.comp (g := fun b : ℕ => (4*b*b, CubeStrict.subBound (4*b*b) ((2^(4*b*b) + 1) * b)))
    (ppair (by prim) (h1.comp (g := fun b : ℕ => (4*b*b, (2^(4*b*b) + 1) * b)) (by prim)))

/-- For valid input a good word exists. -/
lemma exists_word {r a b k m L : ℕ} (hr : r < 3) (ha : 0 < a) (hab : a ≤ b) (hk : 1 ≤ k) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    ∃ w, Good (m*(k+2)*L) (depthN b) ((m*(k+2)*L)^expN b) (semN r a b k m L) w := by
  have hb : 0 < b := by omega
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨⟨C0, d0, s0, h0⟩, ⟨C1, d1, s1, h1⟩, ⟨C2, d2, s2, h2⟩⟩ :=
    CubeStrict.compare_decides (α := (a:ℝ)/b) (by positivity)
      (by rw [div_le_one hbR]; exact_mod_cast hab) (big_controls ha hb) (big_cut ha hb) hk hm hL
  have c0 : ∀ q : ℕ, (q:ℝ) < a/b * 2^k ↔ q * b < a * 2^k := fun q => by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hbR]; exact_mod_cast Iff.rfl
  have c1 : ∀ q : ℕ, (q:ℝ) = a/b * 2^k ↔ q * b = a * 2^k := fun q => by
    rw [div_mul_eq_mul_div, eq_div_iff hbR.ne']; exact_mod_cast Iff.rfl
  have c2 : ∀ q : ℕ, (a:ℝ)/b * 2^k < q ↔ a * 2^k < q * b := fun q => by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hbR]; exact_mod_cast Iff.rfl
  interval_cases r
  · refine ⟨word C0, good_iff.mpr ⟨C0, rfl, d0, s0, fun z _ => ?_⟩⟩
    rw [h0]; beta_reduce
    rw [encodes_zb hL, solCount_zb hL, c0]; simp [semN]
  · refine ⟨word C1, good_iff.mpr ⟨C1, rfl, d1, s1, fun z _ => ?_⟩⟩
    rw [h1]; beta_reduce
    rw [encodes_zb hL, solCount_zb hL, c1]; simp [semN]
  · refine ⟨word C2, good_iff.mpr ⟨C2, rfl, d2, s2, fun z _ => ?_⟩⟩
    rw [h2]; beta_reduce
    rw [encodes_zb hL, solCount_zb hL, c2]; simp [semN]

abbrev Inp := ℕ × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))

def wordOf (s : ℕ) : List (ℕ × ℕ) := (Encodable.decode s : Option (List (ℕ × ℕ))).getD default
lemma wordOf_encode (w : List (ℕ × ℕ)) : wordOf (Encodable.encode w) = w := by
  unfold wordOf; rw [Encodable.encodek]; rfl
lemma prim_wordOf : Primrec wordOf := pdec (β := List (ℕ × ℕ)) pid

/-- The search condition. -/
def Found (x : Inp) (s : ℕ) : Prop :=
  (x.1 < 3 ∧ 0 < x.2.1.1 ∧ x.2.1.1 ≤ x.2.1.2 ∧ 1 ≤ x.2.2.1 ∧ 1 ≤ x.2.2.2.1 ∧ 1 ≤ x.2.2.2.2) →
    Good (x.2.2.2.1*(x.2.2.1+2)*x.2.2.2.2) (depthN x.2.1.2)
      ((x.2.2.2.1*(x.2.2.1+2)*x.2.2.2.2)^expN x.2.1.2)
      (semN x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (wordOf s)

lemma pdepth {α : Type} [Primcodable α] {f : α → ℕ} (h : Primrec f) : Primrec fun a => depthN (f a) := prim_depth.comp h
lemma pexp {α : Type} [Primcodable α] {f : α → ℕ} (h : Primrec f) : Primrec fun a => expN (f a) := prim_exp.comp h
lemma pword {α : Type} [Primcodable α] {f : α → ℕ} (h : Primrec f) : Primrec fun a => wordOf (f a) := prim_wordOf.comp h
lemma psem {α : Type} [Primcodable α] {r a b k m L z : α → ℕ} (hr : Primrec r) (ha : Primrec a) (hb : Primrec b)
    (hk : Primrec k) (hm : Primrec m) (hL : Primrec L) (hz : Primrec z) :
    PrimrecPred fun x => semN (r x) (a x) (b x) (k x) (m x) (L x) (z x) :=
  have h2 := prim_sem.comp (hr.pair (ha.pair (hb.pair (hk.pair (hm.pair (hL.pair hz))))))
  h2
macro_rules | `(tactic| prim_step) => `(tactic| with_reducible first
  | refine pdepth ?_ | refine pexp ?_ | refine pword ?_ | refine psem ?_ ?_ ?_ ?_ ?_ ?_ ?_)

lemma prim_found : PrimrecPred fun p : Inp × ℕ => Found p.1 p.2 := by
  unfold Found Good; prim

/-- Computable functions give the words of circuits for the three comparisons. -/
theorem words_computable : ∃ F : Inp → List (ℕ × ℕ), Computable F ∧
    ∀ r a b k m L : ℕ, r < 3 → 0 < a → a ≤ b → 1 ≤ k → 1 ≤ m → 1 ≤ L →
      ∃ C : Circuit (Fin (m*(k+2)*L)), word C = F (r, ((a, b), (k, m, L))) ∧ C.depth ≤ depthN b ∧
        C.size ≤ (m*(k+2)*L)^expN b ∧
        ∀ z, C.eval z = true ↔ Encodes z ∧
          ((r = 0 ∧ (CubeSectionThresholds.Thr.solCount z : ℝ) / 2^k < (a:ℝ)/b) ∨
           (r = 1 ∧ (CubeSectionThresholds.Thr.solCount z : ℝ) / 2^k = (a:ℝ)/b) ∨
           (r = 2 ∧ (a:ℝ)/b < (CubeSectionThresholds.Thr.solCount z : ℝ) / 2^k)) := by
  have hex : ∀ x : Inp, ∃ s, Found x s := by
    rintro ⟨r, ⟨a, b⟩, k, m, L⟩
    by_cases h : r < 3 ∧ 0 < a ∧ a ≤ b ∧ 1 ≤ k ∧ 1 ≤ m ∧ 1 ≤ L
    · obtain ⟨w, hw⟩ := exists_word h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
      exact ⟨Encodable.encode w, fun _ => by rw [wordOf_encode]; exact hw⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  refine ⟨fun x => wordOf (Nat.find (hex x)), prim_wordOf.to_comp.comp
    (Computable.find prim_found.computablePred hex), ?_⟩
  intro r a b k m L hr ha hab hk hm hL
  have hbR : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hp : (0:ℝ) < 2^k := by positivity
  obtain ⟨C, h1, h2, h3, h4⟩ := good_iff.mp (Nat.find_spec (hex (r, ((a, b), (k, m, L)))) ⟨hr, ha, hab, hk, hm, hL⟩)
  refine ⟨C, h1, h2, h3, fun z => ?_⟩
  obtain ⟨y, hy, rfl⟩ := zb_surj z
  dsimp only at h4
  rw [h4 y hy, encodes_zb hL, solCount_zb hL, semN]
  have c0 : (cntN k m L y : ℝ) / 2^k < (a:ℝ)/b ↔ cntN k m L y * b < a * 2^k := by
    rw [div_lt_div_iff₀ hp hbR]; exact_mod_cast Iff.rfl
  have c1 : (cntN k m L y : ℝ) / 2^k = (a:ℝ)/b ↔ cntN k m L y * b = a * 2^k := by
    rw [div_eq_div_iff hp.ne' hbR.ne']; exact_mod_cast Iff.rfl
  have c2 : (a:ℝ)/b < (cntN k m L y : ℝ) / 2^k ↔ a * 2^k < cntN k m L y * b := by
    rw [div_lt_div_iff₀ hbR hp]; exact_mod_cast Iff.rfl
  rw [c0, c1, c2]

end CubeSearch
