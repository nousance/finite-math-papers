module

public import Review.MarginSingleProof.Fixed
public import Review.MarginGoodProof.PieceBound
public import Review.MarginLowerProof.Upper

@[expose] public section

/-! # One relation with prescribed targets: the sum over layouts -/

noncomputable section
namespace MarginSingle
open Finset MarginCost MarginGood Filter
open scoped Real Classical Topology

def HasSums {M n : ℕ} (Y : Fin M → Fin n → Bool) (r : Fin M → ℕ) (t : Fin n → ℕ) : Prop :=
  (∀ i, #{j | Y i j = true} = r i) ∧ ∀ j, #{i | Y i j = true} = t j

def weight {M n : ℕ} (p : ℝ) (Y : Fin M → Fin n → Bool) : ℝ :=
  ∏ i, ∏ j, if Y i j then p else 1 - p

def prob {M n : ℕ} (p : ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) (E : (Fin M → Fin n → Bool) → Prop) : ℝ :=
  ∑ Y : Fin M → Fin n → Bool, if HasSums Y r t ∧ E Y then weight p Y else 0

def reduce (s : ℕ) (x : ℚ) : ZMod (2 ^ s) := (x.num : ZMod (2 ^ s)) * (x.den : ZMod (2 ^ s))⁻¹

abbrev Pair (M n s : ℕ) := (Fin M → ZMod (2 ^ s)) × (Fin n → ZMod (2 ^ s))

def Witness {M n : ℕ} (T : ℕ) (𝒞 : ∀ s, Finset (Pair M n s)) (Y : Fin M → Fin n → Bool) : Prop :=
  ∃ v : Fin M → ℚ, (∀ i, Odd (v i).den) ∧ (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧
    (∀ u : ZMod 2, ⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ < #{i | ((v i).num : ZMod 2) = u}) ∧
      ∀ s ≤ T, (fun i => reduce s (v i), fun j => reduce s (∑ i, if Y i j then v i else 0)) ∈ 𝒞 s

lemma ones {ι : Type*} [Fintype ι] (x : ι → Bool) : #{j | x j = true} = ∑ j, (x j).toNat := by
  rw [card_filter]
  exact sum_congr rfl fun j _ => by cases x j <;> simp

/-- The probability is a count, since all tables with these margins have the same weight. -/
lemma prob_count {M n a : ℕ} (p : ℝ) (t : Fin n → ℕ) (E : (Fin M → Fin n → Bool) → Prop) :
    prob p (fun _ : Fin M => a) t E =
      #{Z : Fin n → Fin M → Bool | margins a t Z ∧ E fun i j => Z j i} * MarginLower.rowWeight p n a ^ M := by
  unfold prob
  rw [← (Equiv.piComm (fun (_ : Fin n) (_ : Fin M) => Bool)).sum_comp, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro Z _
  have e : HasSums (Equiv.piComm (fun (_ : Fin n) (_ : Fin M) => Bool) Z) (fun _ => a) t ↔ margins a t Z := by
    unfold HasSums margins
    simp only [ones, Equiv.piComm_apply]
  by_cases h : margins a t Z ∧ E fun i j => Z j i
  · rw [ite_eq_left h, ite_eq_left ⟨e.2 h.1, h.2⟩]
    unfold weight
    calc _ = ∏ _i : Fin M, MarginLower.rowWeight p n a := by
          apply prod_congr rfl; intro i _
          rw [row_bits]
          congr 1; exact h.1.1 i
      _ = _ := by simp
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2⟩; exact h ⟨e.1 h1, h2⟩

/-- The growth needed for the first precision. -/
lemma quarter_growth {C ξ : ℝ} (hC : 0 < C) (hξ : 0 < ξ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    C * (1 + Real.log M) ≤ (⌊ξ * ((⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ - 1 : ℕ) : ℝ) / 8⌋₊ : ℝ) ∧
      1 ≤ ⌊ξ * ((⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ - 1 : ℕ) : ℝ) / 8⌋₊ := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨c, hc⟩ : ∃ c, c = ξ / (32 * C) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have h2 := h1.bound c0
  have h3 : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M₀, h⟩ := eventually_atTop.1 ((h2.and (h3.eventually_ge_atTop (16 * (C + 2) / ξ + 4))).and (eventually_ge_atTop 1))
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := h M hM
  obtain ⟨y, hy⟩ : ∃ y, y = (M : ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  simp only [Function.comp, Real.norm_eq_abs] at g1
  rw [← hy] at g1 g2 ⊢
  have p0 : 0 ≤ 16 * (C + 2) / ξ := by positivity
  have y0 : 0 < y := by linarith
  have lg : Real.log M ≤ c * y := by
    rw [abs_of_pos y0] at g1; exact (le_abs_self _).trans g1
  have lg' : C * Real.log M ≤ ξ * y / 32 := by
    calc _ ≤ C * (c * y) := by gcongr
      _ = _ := by rw [hc]; field_simp
  have y4 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have f1 : y - 2 ≤ ((⌊y⌋₊ - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub y4]; push_cast; linarith [Nat.lt_floor_add_one y]
  have big : 16 * (C + 2) ≤ ξ * (y - 4) := by
    have : 16 * (C + 2) / ξ ≤ y - 4 := by linarith
    rw [div_le_iff₀ hξ] at this; linarith
  have f2 : ξ * (y - 2) / 8 ≤ ξ * ((⌊y⌋₊ - 1 : ℕ) : ℝ) / 8 := by gcongr
  have f3 := Nat.lt_floor_add_one (ξ * ((⌊y⌋₊ - 1 : ℕ) : ℝ) / 8)
  constructor
  · nlinarith
  · apply Nat.le_floor; push_cast; nlinarith

lemma poly_small {κ : ℝ} (hκ : 0 < κ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 4 * (n : ℝ) ^ 2 ≤ Real.exp (κ * n) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hκ)
  obtain ⟨n₀, h0⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show 0 < κ ^ 2 / 4 by positivity)))
  refine ⟨n₀, fun n hn => ?_⟩
  have := h0 n hn
  simp only [Function.comp] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num), mul_pow] at this
  have k4 : 0 < κ ^ 2 := by positivity
  nlinarith

section
variable {M n : ℕ}

/-- The collections in the notation of arrays with one coordinate. -/
def pull (𝒞 : ∀ s, Finset (Pair M n s)) (t : Fin 1 → ℕ) : Finset ((Fin M → Grp t) × (Fin n → Grp t)) :=
  {q | ((fun i => q.1 i 0, fun j => q.2 j 0) : Pair M n (t 0)) ∈ 𝒞 (t 0)}

lemma gr_one (t : Fin 1 → ℕ) : gr t = 2 ^ t 0 := by rw [gr_pow, Fin.sum_univ_one]

lemma pull_lists (𝒞 : ∀ s, Finset (Pair M n s)) (t : Fin 1 → ℕ) (u : Fin M → Grp t) :
    #{ω | (u, ω) ∈ pull 𝒞 t} ≤ #{ω | (((fun i => u i 0), ω) : Pair M n (t 0)) ∈ 𝒞 (t 0)} := by
  apply card_le_card_of_injOn (fun ω j => ω j 0)
  · intro ω hω
    have := (mem_filter.1 (mem_coe.1 hω)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 this).2⟩)
  · intro ω _ ω' _ e
    funext j l
    rw [Subsingleton.elim l 0]; exact congrFun e j

lemma pull_card (𝒞 : ∀ s, Finset (Pair M n s)) (t : Fin 1 → ℕ) : #(pull 𝒞 t) ≤ #(𝒞 (t 0)) := by
  apply card_le_card_of_injOn (fun q => (fun i => q.1 i 0, fun j => q.2 j 0))
  · intro q hq
    exact mem_coe.2 (mem_filter.1 (mem_coe.1 hq)).2
  · intro q _ q' _ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    apply Prod.ext
    · funext j l; rw [Subsingleton.elim l 0]; exact congrFun e1 j
    · funext j l; rw [Subsingleton.elim l 0]; exact congrFun e2 j

/-- The entries at the two places. -/
def pat (i₀ : Fin M) (i : Fin M) (_ : Fin 1) : ℕ := if i = i₀ then 0 else 1

/-- Every table of the event belongs to one suitable layout. -/
lemma find_layout {ξ : ℝ} {h f W T a : ℕ} {t : Fin n → ℕ} (hf : f + 1 = ⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊) (hM : 2 < M)
    (hh : h ≤ M - 2) (hw : 4 * W * M ≤ h * f) (few : (2 : ℝ) * Real.exp (-((h * f / M : ℝ) / 4)) < 1)
    (𝒞 : ∀ s, Finset (Pair M n s)) {Z : Fin n → Fin M → Bool} (hm : margins a t Z)
    (hZ : Witness T 𝒞 fun i j => Z j i) :
    ∃ i₀ i₁ : Fin M, i₀ ≠ i₁ ∧ ∃ I : Finset (Fin M), Disjoint {i₀, i₁} I ∧ #I = h ∧
      Z ∈ one {i₀, i₁} I (pat i₀) a t W T (pull 𝒞) := by
  obtain ⟨v, odd, ⟨i₀, h0⟩, ⟨i₁, h1⟩, par', hD⟩ := hZ
  have ne : i₀ ≠ i₁ := by rintro rfl; rw [h0] at h1; norm_num at h1
  let V : Fin M → Fin 1 → OddQ := fun i _ => ⟨v i, odd i⟩
  have cR : #({i₀, i₁} : Finset (Fin M)) = 2 := card_pair ne
  let F : ZMod 2 → Finset (Fin M) := fun u => {i | ((v i).num : ZMod 2) = u}
  obtain ⟨I, d, c, s⟩ := exists_block (h := h) (f := f) (w := W) {i₀, i₁} (by omega) (by omega) F (by
      intro u
      have e1 := le_card_sdiff {i₀, i₁} (F u)
      have := par' u
      change _ < #(F u) at this
      omega) hw (by rw [ZMod.card]; exact_mod_cast few)
  refine ⟨i₀, i₁, ne, I, d, c, mem_filter.2 ⟨mem_univ _, hm, V, ?_, ?_, ?_⟩⟩
  · intro i hi l
    apply Subtype.ext
    rcases mem_insert.1 hi with h | h
    · simp [V, pat, h, h0]
    · rw [mem_singleton] at h
      simp [V, pat, h, h1, ne.symm]
  · intro z hz u
    have z1 : z 0 = 1 := by
      have : z 0 ≠ 0 := fun h => hz (funext fun l => by rw [Subsingleton.elim l 0]; exact h)
      revert this; generalize z 0 = x; revert x; decide
    refine (s u).trans (card_le_card fun i hi => ?_)
    obtain ⟨h1, h2⟩ := mem_inter.1 hi
    refine mem_filter.2 ⟨h1, ?_⟩
    rw [Fin.sum_univ_one, z1, mul_one, par_eq]
    exact (mem_filter.1 h2).2
  · intro t ht
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have e : ∀ j, pick (arr t V) (Z j) 0 = reduce (t 0) (∑ i, if Z j i then v i else 0) := by
      intro j
      have e1 : reduce (t 0) (∑ i, if Z j i then v i else 0) = red (t 0) (∑ i, if Z j i then V i 0 else 0) := by
        change _ = reduce (t 0) ((∑ i, if Z j i then V i 0 else 0 : OddQ) : ℚ)
        congr 1
        rw [AddSubmonoidClass.coe_finsetSum]
        apply sum_congr rfl; intro i _
        split_ifs <;> simp [V]
      unfold pick
      rw [Finset.sum_apply, e1, map_sum]
      apply sum_congr rfl; intro i _
      split_ifs <;> simp [arr]
    have e2 : ((fun i => arr t V i 0, fun j => pick (arr t V) (Z j) 0) : Pair M n (t 0)) =
        (fun i => reduce (t 0) (v i), fun j => reduce (t 0) (∑ i, if Z j i then v i else 0)) :=
      Prod.ext rfl (funext e)
    change ((fun i => arr t V i 0, fun j => pick (arr t V) (Z j) 0) : Pair M n (t 0)) ∈ 𝒞 (t 0)
    rw [e2]
    exact hD (t 0) ht

/-- The column sums keep the first block near its mean. -/
lemma window_ok {p θ ξ : ℝ} {a : ℕ} {t : Fin n → ℕ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (ht : ∀ j, |(t j : ℝ) - p * M| ≤ θ * M) (I : Finset (Fin M)) (hI : (M : ℝ) - #I ≤ (4 * ξ - θ) * M)
    (Z : Fin n → Fin M → Bool) (hZ : margins a t Z) (j : Fin n) : window p (4 * ξ * M) I (Z j) := by
  unfold window
  have tot : ∑ i, (if Z j i then (1 : ℝ) else 0) = t j := by
    rw [← hZ.2 j]; push_cast
    apply sum_congr rfl; intro i _; cases Z j i <;> simp
  have split := sum_add_sum_compl I fun i => if Z j i then (1 : ℝ) else 0
  have cc : (#Iᶜ : ℝ) = M - #I := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ I)]
  have lo : 0 ≤ ∑ i ∈ Iᶜ, (if Z j i then (1 : ℝ) else 0) := sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hi : ∑ i ∈ Iᶜ, (if Z j i then (1 : ℝ) else 0) ≤ #Iᶜ := by
    calc _ ≤ ∑ _i ∈ Iᶜ, (1 : ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = _ := by simp
  have cn : (0 : ℝ) ≤ #Iᶜ := Nat.cast_nonneg _
  rw [cc] at hi cn
  obtain ⟨h1, h2⟩ := abs_le.1 (ht j)
  have q1 : p * (M - #I) ≤ M - #I := by nlinarith
  have q2 : 0 ≤ p * (M - #I : ℝ) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end

set_option maxHeartbeats 1600000 in
theorem single_count {η K δ ε D : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hK : 0 < K) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (hε : 0 < ε) (hD : 0 < D) :
    ∃ θ > (0 : ℝ), ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → (n : ℝ) ≤ K * M →
      ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
        ∀ t : Fin n → ℕ, (∀ j, |(t j : ℝ) - p * M| ≤ θ * M) →
          ∀ 𝒞 : ∀ s, Finset (Pair M n s),
            (∀ s ≤ top δ p M, ∀ u, #{ω | (u, ω) ∈ 𝒞 s} ≤ n * (2 ^ s) ^ (n - M + 1)) →
              ∀ N : ℕ, #(𝒞 (top δ p M)) ≤ N →
                prob p (fun _ => a) t (Witness (top δ p M) 𝒞) ≤
                  norma p M n * Real.exp (ε * n) *
                    (N * ((2 : ℝ) ^ top δ p M) ^ (1 - n : ℤ) + Real.exp (-(D * n))) := by
  obtain ⟨e, he⟩ : ∃ e, e = ε / 4 := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  obtain ⟨ξ₀, x0, H⟩ := fixed_layout hη hη1 hδ hδ1
  -- few blocks
  obtain ⟨x, hx⟩ : ∃ x, x = min (1 / 2) (e / 2) := ⟨_, rfl⟩
  have xx0 : 0 < x := by rw [hx]; positivity
  have xx1 : x ≤ 1 / 2 := by rw [hx]; exact min_le_left _ _
  have xx2 : x ≤ e / 2 := by rw [hx]; exact min_le_right _ _
  have l0 : 0 < Real.log (1 / x) := Real.log_pos (by rw [lt_div_iff₀ xx0]; linarith)
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = min ξ₀ (min (1 / 16) (e / 2 / Real.log (1 / x))) := ⟨_, rfl⟩
  have ξ0 : 0 < ξ := by rw [hξ]; positivity
  have ξ1 : ξ ≤ ξ₀ := by rw [hξ]; exact min_le_left _ _
  have ξ2 : ξ ≤ 1 / 16 := by rw [hξ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ξ3 : ξ * Real.log (1 / x) ≤ e / 2 := by
    rw [← le_div_iff₀ l0, hξ]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Cw, Cw0, m₁, H⟩ := H ξ ξ0 ξ1 (K * D) (by positivity) e e0
  obtain ⟨m₂, G⟩ := quarter_growth (C := Cw) Cw0 ξ0
  obtain ⟨m₃, P⟩ := poly_small e0
  refine ⟨ξ, ξ0, max (max m₁ m₂) (max m₃ (max ⌈16 / ξ⌉₊ 4)), ?_⟩
  intro M n hM Mn nK p p1 p2 a ha t ht 𝒞 lists N hN
  have M4 : (4 : ℝ) ≤ M := by exact_mod_cast (by omega : 4 ≤ M)
  have M0 : (0 : ℝ) < M := by linarith
  have mn : (M : ℝ) ≤ n := by exact_mod_cast Mn
  have n0 : (0 : ℝ) < n := by linarith
  have a2 : 16 ≤ ξ * M := by
    have : (⌈16 / ξ⌉₊ : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈16 / ξ⌉₊ ≤ M)
    have := (Nat.le_ceil (16 / ξ)).trans this
    rw [div_le_iff₀ ξ0] at this; linarith
  obtain ⟨W1, W2⟩ := G M (by omega)
  obtain ⟨f, hf⟩ : ∃ f, f = ⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ - 1 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ⌊ξ * ((⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ - 1 : ℕ) : ℝ) / 8⌋₊ := ⟨_, rfl⟩
  rw [← hW] at W1 W2
  rw [← hf] at hW
  have Wf : (W : ℝ) ≤ ξ * f / 8 := by rw [hW]; exact Nat.floor_le (by positivity)
  have W2r : (1 : ℝ) ≤ W := by exact_mod_cast W2
  have f1 : f + 1 = ⌊(M : ℝ) ^ (1 / 4 : ℝ)⌋₊ := by
    have : 1 ≤ f := by
      by_contra h
      have : f = 0 := by omega
      rw [this] at Wf; push_cast at Wf; linarith
    omega
  obtain ⟨h, hh⟩ : ∃ h, h = ⌊ξ * M⌋₊ := ⟨_, rfl⟩
  have h1 : (h : ℝ) ≤ ξ * M := by rw [hh]; exact Nat.floor_le (by positivity)
  have h2 : ξ * M / 2 ≤ (h : ℝ) := by rw [hh]; linarith [Nat.lt_floor_add_one (ξ * M)]
  have xM : ξ * M ≤ 1 / 16 * M := by gcongr
  have h3 : 2 * h + 2 ≤ M := by
    have : ((2 * h + 2 : ℕ) : ℝ) ≤ M := by push_cast; linarith
    exact_mod_cast this
  have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have hw : 4 * W * M ≤ h * f := by
    have : (4 * W * M : ℝ) ≤ h * f := by
      calc (4 * W * M : ℝ) ≤ 4 * (ξ * f / 8) * M := by gcongr
        _ = ξ * M / 2 * f := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have few : (2 : ℝ) * Real.exp (-((h * f / M : ℝ) / 4)) < 1 := by
    have : (1 : ℝ) ≤ (h * f / M : ℝ) / 4 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have : (4 * W * M : ℝ) ≤ h * f := by exact_mod_cast hw
      nlinarith
    calc (2 : ℝ) * Real.exp (-((h * f / M : ℝ) / 4)) ≤ 2 * Real.exp (-1) := by gcongr
      _ < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
        linarith [Real.exp_one_gt_d9]
  obtain ⟨T, hT⟩ : ∃ T, T = top δ p M := ⟨_, rfl⟩
  obtain ⟨w, hwt⟩ : ∃ w, w = MarginLower.rowWeight p n a ^ M := ⟨_, rfl⟩
  have wt0 : 0 ≤ w := by
    rw [hwt]; unfold MarginLower.rowWeight
    have : 0 ≤ p := by linarith
    have : 0 ≤ 1 - p := by linarith
    positivity
  obtain ⟨BB, hBB⟩ : ∃ B, B = Real.exp (e * n) * norma p M n *
      (4 * M * n * Real.exp (-(K * D * M)) + N / ((2 : ℝ) ^ T) ^ (n - 1)) := ⟨_, rfl⟩
  have nn := norma_nonneg p M n
  have BB0 : 0 ≤ BB := by rw [hBB]; positivity
  -- each layout
  have each : ∀ i₀ i₁ : Fin M, i₀ ≠ i₁ → ∀ I : Finset (Fin M), Disjoint {i₀, i₁} I → #I = h →
      #(one {i₀, i₁} I (pat i₀) a t W T (pull 𝒞)) * w ≤ BB := by
    intro i₀ i₁ ne I d c
    have cR : #({i₀, i₁} : Finset (Fin M)) = 2 := card_pair ne
    have cU : #({i₀, i₁} ∪ I) = 2 + h := by rw [card_union_of_disjoint d, cR, c]
    obtain ⟨I₃, s3, c3⟩ := exists_subset_card_eq (s := ({i₀, i₁} ∪ I)ᶜ) (n := h) (by
      rw [card_compl, Fintype.card_fin, cU]; omega)
    let I₁ := ({i₀, i₁} ∪ I ∪ I₃)ᶜ
    have d3 : Disjoint ({i₀, i₁} ∪ I) I₃ := by
      rw [disjoint_right]; intro i hi; exact Finset.mem_compl.1 (s3 hi)
    have c1 : #I₁ = M - (2 + h + h) := by
      rw [card_compl, Fintype.card_fin, card_union_of_disjoint d3, cU, c3]
    have eR : (I₁ ∪ I ∪ I₃)ᶜ = {i₀, i₁} := by
      ext i
      have q1 : i ∈ ({i₀, i₁} : Finset (Fin M)) → i ∉ I := fun h => disjoint_left.1 d h
      have q2 : i ∈ {i₀, i₁} ∪ I → i ∉ I₃ := fun h => disjoint_left.1 d3 h
      simp only [I₁, mem_compl, mem_union, not_or, not_and, not_not] at q1 q2 ⊢
      tauto
    have R := H M n (by omega) Mn p p1 p2 I₁ I I₃ (by
        rw [disjoint_left]; intro i hi h; exact Finset.mem_compl.1 hi (by simp [h])) (by
        rw [disjoint_left]; intro i hi h; exact Finset.mem_compl.1 hi (by simp [h])) (by
        rw [disjoint_left]; intro i hi h; exact disjoint_left.1 d3 (mem_union_right _ hi) h)
      (c.trans hh) (c3.trans hh) (by omega) W W1 a t
      (fun Z hZ j => window_ok (by linarith) (by linarith) ht I₁ (by
        have : (#I₁ : ℝ) = M - (2 + h + h) := by
          rw [c1, Nat.cast_sub (by omega)]; push_cast; ring
        rw [this]; linarith) Z hZ j)
      (pat i₀) (pull 𝒞) (fun s hs u => by
        have := (pull_lists 𝒞 s u).trans (lists (s 0) hs _)
        rw [gr_one]; exact_mod_cast this) N (by exact_mod_cast (pull_card 𝒞 _).trans hN)
    rw [eR, ← hT, ← hwt, ← hBB] at R
    exact R
  -- the union
  rw [prob_count, ← hwt, ← hT]
  let J := ((univ : Finset (Fin M)) ×ˢ (univ : Finset (Fin M))) ×ˢ ({s : Finset (Fin M) | #s ≤ h} : Finset _)
  let O : (Fin M × Fin M) × Finset (Fin M) → Finset (Fin n → Fin M → Bool) := fun q =>
    if q.1.1 ≠ q.1.2 ∧ Disjoint {q.1.1, q.1.2} q.2 ∧ #q.2 = h then
      one {q.1.1, q.1.2} q.2 (pat q.1.1) a t W T (pull 𝒞) else ∅
  have sub : ({Z : Fin n → Fin M → Bool | margins a t Z ∧ Witness T 𝒞 fun i j => Z j i} : Finset _) ⊆ J.biUnion O := by
    intro Z hZ
    obtain ⟨-, hm, hE⟩ := mem_filter.1 hZ
    obtain ⟨i₀, i₁, ne, I, d, c, h⟩ := find_layout (ξ := ξ) f1 (by omega) (by omega) hw few 𝒞 hm hE
    refine mem_biUnion.2 ⟨((i₀, i₁), I), mem_product.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩,
      mem_filter.2 ⟨mem_univ _, c.le⟩⟩, ?_⟩
    simp only [O]
    rw [ite_eq_left ⟨ne, d, c⟩]; exact h
  have eachO : ∀ q ∈ J, #(O q) * w ≤ BB := by
    intro q _
    simp only [O]
    split_ifs with h
    · exact each _ _ h.1 _ h.2.1 h.2.2
    · simpa using BB0
  have cJ : (#J : ℝ) ≤ (M : ℝ) ^ 2 * Real.exp (e * M) := by
    have h5 := few_sets M h xx0 (by linarith : x ≤ 1)
    have : (#J : ℝ) = (M : ℝ) ^ 2 * #({s : Finset (Fin M) | #s ≤ h} : Finset _) := by
      rw [card_product, card_product, card_univ, Fintype.card_fin]; push_cast; ring
    rw [this]
    gcongr
    refine h5.trans (Real.exp_le_exp.2 ?_)
    have q1 : (h : ℝ) * Real.log (1 / x) ≤ ξ * M * Real.log (1 / x) := by gcongr
    have q2 : ξ * Real.log (1 / x) * M ≤ e / 2 * M := by gcongr
    have q3 : x * M ≤ e / 2 * M := by gcongr
    linarith
  have total : #{Z : Fin n → Fin M → Bool | margins a t Z ∧ Witness T 𝒞 fun i j => Z j i} * w ≤ #J * BB := by
    calc _ ≤ (∑ q ∈ J, (#(O q) : ℝ)) * w := by
          gcongr; exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ = ∑ q ∈ J, #(O q) * w := sum_mul _ _ _
      _ ≤ ∑ _q ∈ J, BB := sum_le_sum eachO
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine total.trans ?_
  have P1 := P n (by omega)
  have n1 : (1 : ℝ) ≤ n := by linarith
  have P2 : (M : ℝ) ^ 2 ≤ Real.exp (e * n) := by
    calc (M : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
      _ ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      _ ≤ _ := P1
  have P3 : 4 * (M : ℝ) * n ≤ Real.exp (e * n) := by
    calc 4 * (M : ℝ) * n ≤ 4 * n * n := by gcongr
      _ = 4 * (n : ℝ) ^ 2 := by ring
      _ ≤ _ := P1
  have P4 : Real.exp (-(K * D * M)) ≤ Real.exp (-(D * n)) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left nK hD.le
    linarith
  have P5 : Real.exp (e * M) ≤ Real.exp (e * n) := Real.exp_le_exp.2 (by gcongr)
  have en1 : 1 ≤ Real.exp (e * n) := Real.one_le_exp (by positivity)
  have pw : (N : ℝ) / ((2 : ℝ) ^ T) ^ (n - 1) = N * ((2 : ℝ) ^ T) ^ (1 - n : ℤ) := by
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
    congr 2
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  calc #J * BB ≤ (Real.exp (e * n) * Real.exp (e * n)) * BB := by
        gcongr; exact cJ.trans (by gcongr)
    _ ≤ (Real.exp (e * n) * Real.exp (e * n)) * (Real.exp (e * n) * norma p M n *
        (Real.exp (e * n) * Real.exp (-(D * n)) + Real.exp (e * n) * (N / ((2 : ℝ) ^ T) ^ (n - 1)))) := by
        rw [hBB]
        gcongr
        exact le_mul_of_one_le_left (by positivity) en1
    _ = norma p M n * (Real.exp (e * n) * Real.exp (e * n) * Real.exp (e * n) * Real.exp (e * n)) *
        (N / ((2 : ℝ) ^ T) ^ (n - 1) + Real.exp (-(D * n))) := by ring
    _ = _ := by
        rw [pw, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 3; rw [he]; ring

end MarginSingle
