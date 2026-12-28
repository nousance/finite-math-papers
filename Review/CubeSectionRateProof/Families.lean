module

public import Review.CubeSectionRateProof.Inverse
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
/-! # Few lists of coordinates describe the distinct weights -/

noncomputable section
namespace CubeRate
open Finset Module
open scoped Classical

/-- `C(m,j) ≤ exp (3 p w)` when `m ≤ p³/w` and `j ≤ w²`. -/
lemma choose_exp {m j : ℕ} {p w : ℝ} (hp : 0 < p) (hw : 0 < w) (hm : (m:ℝ) ≤ p^3/w)
    (hj : (j:ℝ) ≤ w^2) : (m.choose j : ℝ) ≤ Real.exp (3 * (p*w)) := by
  have hpw : 0 < p*w := mul_pos hp hw
  have h1 : (m.choose j : ℝ) ≤ (m:ℝ)^j / j.factorial := Nat.choose_le_pow_div j m
  have h2 : (m:ℝ)^j / j.factorial ≤ (p^2/w^2)^j * ((p*w)^j / j.factorial) := by
    rw [← mul_div_assoc, ← mul_pow]
    gcongr
    refine hm.trans (le_of_eq ?_)
    field_simp
  have h3 : (p*w)^j / (j.factorial:ℝ) ≤ Real.exp (p*w) := Real.pow_div_factorial_le_exp _ hpw.le j
  have h4 : (p^2/w^2)^j ≤ Real.exp (2*(p*w)) := by
    have h5 : p/w ≤ Real.exp (p/w) := by linarith [Real.add_one_le_exp (p/w)]
    calc (p^2/w^2)^j = (p/w)^(2*j) := by rw [← div_pow, ← pow_mul]
      _ ≤ (Real.exp (p/w))^(2*j) := pow_le_pow_left₀ (by positivity) h5 _
      _ = Real.exp ((2*j:ℕ) * (p/w)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2*(p*w)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        calc 2*(j:ℝ)*(p/w) ≤ 2*w^2*(p/w) := by gcongr
          _ = _ := by field_simp
  calc _ ≤ Real.exp (2*(p*w)) * Real.exp (p*w) :=
        (h1.trans h2).trans (mul_le_mul h4 h3 (by positivity) (by positivity))
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Numbers of generators. -/
def gg (G₀ R : ℕ) : ℕ → ℕ
  | 0 => G₀
  | t+1 => gg G₀ R t + R

lemma gg_eq (G₀ R t : ℕ) : gg G₀ R t = G₀ + R*t := by
  induction t with
  | zero => simp [gg]
  | succ t ih => simp only [gg, ih]; ring

/-- `S` lists the set `W` through generators. -/
def Lists {G : Type} [AddCommGroup G] {g : ℕ} (S : Finset (Fin g → ℤ)) (W : Finset G) : Prop :=
  ∃ γ : Fin g → G, W = S.image (lin γ)

/-- A family of coordinate lists for the sets of `v` weights. -/
def Family (g v E : ℕ) (P : ℝ) (B : ℝ) : Prop :=
  ∃ ℱ : Finset (Finset (Fin g → ℤ)), (#ℱ : ℝ) ≤ B ∧
    (∀ S ∈ ℱ, #S ≤ v ∧ ∀ c ∈ S, ∀ l, |c l| ≤ E) ∧
    ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (W : Finset G), #W = v →
      2^v ≤ P * setHits W → ∃ S ∈ ℱ, Lists S W

lemma family_small {G₀ R E v : ℕ} (t : ℕ) (hE : 1 ≤ E) (hv : v < G₀) (P : ℝ) :
    Family (gg G₀ R t) v E P 1 := by
  have hg : v ≤ gg G₀ R t := by rw [gg_eq]; omega
  let S : Finset (Fin (gg G₀ R t) → ℤ) := univ.image fun i : Fin v => Pi.single (Fin.castLE hg i) 1
  refine ⟨{S}, by simp, ?_, ?_⟩
  · intro S' hS'
    rw [mem_singleton.mp hS']
    refine ⟨card_image_le.trans (by simp), ?_⟩
    intro c hc l
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    by_cases h : l = Fin.castLE hg i
    · subst h; simp [hE]
    · simp [Pi.single_eq_of_ne h]
  · intro G _ _ W hW _
    let eW : Fin v ≃ W := (finCongr hW.symm).trans W.equivFin.symm
    let γ : Fin (gg G₀ R t) → G := fun l => if h : (l:ℕ) < v then (eW ⟨l, h⟩ : G) else 0
    refine ⟨S, mem_singleton_self _, γ, ?_⟩
    have hl : ∀ i : Fin v, lin γ (Pi.single (Fin.castLE hg i) 1) = eW i := by
      intro i
      unfold lin
      rw [Finset.sum_eq_single (Fin.castLE hg i)]
      · simp [γ]
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · simp
    ext w
    simp only [S, image_image, mem_image, mem_univ, true_and, Function.comp, hl]
    constructor
    · intro hw; exact ⟨eW.symm ⟨w, hw⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact (eW i).2

lemma lin_append {G : Type} [AddCommGroup G] {g R : ℕ} (γ : Fin g → G) (γ' : Fin R → G) (c : Fin g → ℤ)
    (c' : Fin R → ℤ) : lin (Fin.append γ γ') (Fin.append c c') = lin γ c + lin γ' c' := by
  simp [lin, Fin.sum_univ_add]

/-- One step of the recursion. -/
lemma family_step {R n₁ g v E : ℕ} {C₁ P B : ℝ} (hS : Step R n₁ C₁) (hv : n₁ ≤ v) (hv1 : 1 ≤ v)
    (hP : 0 < P) (hP9 : P ≤ (v:ℝ)^9) (hC₁ : 1 ≤ C₁) (hE : C₁*P ≤ E)
    (hB : Family g (v - (v+1)/2) E P B) (hB0 : 0 ≤ B) {p : ℝ} (hp : 0 < p) (hp3 : p^3 = C₁*P) :
    Family (g+R) v E P (((E:ℝ)+1)^R * Real.exp (3*(p*√v)) * B) := by
  obtain ⟨ℱ, hℱ1, hℱ2, hℱ3⟩ := hB
  set j := (v+1)/2 with hj
  have hv0 : (0:ℝ) < v := by exact_mod_cast hv1
  have hsq1 : (1:ℝ) ≤ √v := by rw [Real.one_le_sqrt]; exact_mod_cast hv1
  let box : (Fin R → ℕ) → Finset (Fin R → ℤ) := fun N => Fintype.piFinset fun l => Icc (-(N l:ℤ)) (N l)
  have hbox : ∀ N, #(box N) = ∏ l, (2 * N l + 1) := by
    intro N
    simp only [box, Fintype.card_piFinset, Int.card_Icc]
    refine prod_congr rfl fun l _ => ?_
    omega
  let good : Finset (Fin R → ℕ) := (Fintype.piFinset fun _ => range (E+1)).filter fun N =>
    ((#(box N) : ℕ) : ℝ) ≤ C₁*P/√v
  let up : Finset (Fin g → ℤ) → Finset (Fin R → ℤ) → Finset (Fin (g+R) → ℤ) := fun S T =>
    S.image (fun c => Fin.append c 0) ∪ T.image (fun c => Fin.append 0 c)
  refine ⟨good.biUnion fun N => (powersetCard j (box N) ×ˢ ℱ).image fun q => up q.2 q.1, ?_, ?_, ?_⟩
  · have h1 : ∀ N ∈ good, ((#((powersetCard j (box N) ×ˢ ℱ).image fun q => up q.2 q.1) : ℕ) : ℝ) ≤
        Real.exp (3*(p*√v)) * B := by
      intro N hN
      calc _ ≤ ((#(powersetCard j (box N) ×ˢ ℱ) : ℕ) : ℝ) := by exact_mod_cast card_image_le
        _ = ((#(box N)).choose j : ℝ) * #ℱ := by rw [card_product, card_powersetCard]; push_cast; ring
        _ ≤ _ := by
          refine mul_le_mul ?_ hℱ1 (by positivity) (by positivity)
          refine choose_exp hp (by positivity) ?_ ?_
          · rw [hp3]; exact (mem_filter.mp hN).2
          · rw [Real.sq_sqrt hv0.le]; exact_mod_cast (by omega : j ≤ v)
    have h2 : #good ≤ (E+1)^R := by
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      simp
    calc _ ≤ ∑ N ∈ good, ((#((powersetCard j (box N) ×ˢ ℱ).image fun q => up q.2 q.1) : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ #good • (Real.exp (3*(p*√v)) * B) := sum_le_card_nsmul _ _ _ h1
      _ ≤ _ := by
          rw [nsmul_eq_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast h2
  · intro S hS'
    obtain ⟨N, hN, hS'⟩ := mem_biUnion.mp hS'
    obtain ⟨⟨T, S₀⟩, hq, rfl⟩ := mem_image.mp hS'
    obtain ⟨hT, hS₀⟩ := mem_product.mp hq
    dsimp only at hT hS₀ ⊢
    obtain ⟨hT1, hT2⟩ := mem_powersetCard.mp hT
    obtain ⟨h1, h2⟩ := hℱ2 S₀ hS₀
    constructor
    · refine (card_union_le _ _).trans ?_
      have h3 := card_image_le (s := S₀) (f := fun c : Fin g → ℤ => (Fin.append c 0 : Fin (g+R) → ℤ))
      have h4 := card_image_le (s := T) (f := fun c : Fin R → ℤ => (Fin.append 0 c : Fin (g+R) → ℤ))
      omega
    · intro c hc l
      rcases mem_union.mp hc with hc | hc
      · obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · simpa using h2 d hd l
        · simp
      · obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · simp
        · rw [Fin.append_right]
          have h5 := mem_Icc.mp (Fintype.mem_piFinset.mp (hT1 hd) l)
          have h6 := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hN).1 l)
          rw [abs_le]; constructor <;> omega
  · intro G _ _ W hW hPW
    obtain ⟨N, γ', T, hT1, hT2, hT3, hT4, hT5⟩ := hS G W P (hW ▸ hv) hP (hW ▸ hP9) (hW ▸ hPW)
    rw [hW] at hT1 hT5
    let W' := W \ T.image (lin γ')
    have hW'c : #W' = v - j := by
      rw [card_sdiff_of_subset hT3, card_image_of_injOn hT4, hW, hT1]
    have h1 := setHits_sub (sdiff_subset : W' ⊆ W)
    obtain ⟨S₀, hS₀, γ, hγ⟩ := hℱ3 G W' hW'c (by
      have h2 : (setHits W : ℝ) ≤ setHits W' * 2^(v - (v - j)) := by
        rw [hW, hW'c] at h1; exact_mod_cast h1
      have h3 : (2:ℝ)^v = 2^(v-j) * 2^(v - (v-j)) := by rw [← pow_add]; congr 1; omega
      have h4 : (2:ℝ)^(v-j) * 2^(v - (v-j)) ≤ P * setHits W' * 2^(v - (v-j)) := by
        rw [← h3, mul_assoc]
        exact hPW.trans (mul_le_mul_of_nonneg_left h2 hP.le)
      exact le_of_mul_le_mul_right h4 (by positivity))
    have hNb : ((#(box N) : ℕ) : ℝ) ≤ C₁*P/√v := by
      rw [hbox]; push_cast; exact hT5
    have hNE : ∀ l, N l ≤ E := by
      intro l
      have h2 : 2 * N l + 1 ≤ #(box N) := by
        rw [hbox]
        exact Nat.le_of_dvd (prod_pos fun _ _ => by omega) (dvd_prod_of_mem (fun l => 2 * N l + 1) (mem_univ l))
      have h3 : ((#(box N) : ℕ) : ℝ) ≤ E := by
        refine hNb.trans ((div_le_self (by positivity) hsq1).trans hE)
      have h4 : #(box N) ≤ E := by exact_mod_cast h3
      omega
    refine ⟨up S₀ T, mem_biUnion.mpr ⟨N, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun l =>
      mem_range.mpr (by have := hNE l; omega), hNb⟩, mem_image.mpr ⟨(T, S₀), mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨fun c hc => Fintype.mem_piFinset.mpr fun l =>
          mem_Icc.mpr (abs_le.mp (hT2 c hc l)), hT1⟩, hS₀⟩, rfl⟩⟩, Fin.append γ γ', ?_⟩
    have h5 : W = W' ∪ T.image (lin γ') := by
      simp only [W']; rw [sdiff_union_of_subset hT3]
    rw [h5, hγ]
    simp only [up]
    rw [image_union, image_image, image_image]
    congr 1
    · refine image_congr fun c _ => ?_
      simp only [Function.comp, lin_append]
      simp [lin]
    · refine image_congr fun c _ => ?_
      simp only [Function.comp, lin_append]
      simp [lin]

/-- The recursion. -/
lemma families {R n₁ G₀ E : ℕ} {C₁ P p : ℝ} (hS : Step R n₁ C₁) (hG : n₁ ≤ G₀) (hG1 : 1 ≤ G₀)
    (hP : 0 < P) (hP9 : P ≤ (G₀:ℝ)^9) (hC₁ : 1 ≤ C₁) (hE : C₁*P ≤ E) (hE1 : 1 ≤ E)
    (hp : 0 < p) (hp3 : p^3 = C₁*P) (t : ℕ) : ∀ v < 2^t*G₀,
      Family (gg G₀ R t) v E P ((((E:ℝ)+1)^R)^t * Real.exp (12*(p*√v))) := by
  have hmono : ∀ {g v : ℕ} {B B' : ℝ}, Family g v E P B → B ≤ B' → Family g v E P B' := by
    rintro g v B B' ⟨ℱ, h1, h2, h3⟩ h
    exact ⟨ℱ, h1.trans h, h2, h3⟩
  have hsmall : ∀ t v, v < G₀ → Family (gg G₀ R t) v E P ((((E:ℝ)+1)^R)^t * Real.exp (12*(p*√v))) := by
    intro t v hv
    refine hmono (family_small t hE1 hv P) ?_
    have h1 : (1:ℝ) ≤ (((E:ℝ)+1)^R)^t := one_le_pow₀ (one_le_pow₀ (by linarith [(Nat.cast_nonneg E : (0:ℝ) ≤ E)]))
    have h2 : (1:ℝ) ≤ Real.exp (12*(p*√v)) := Real.one_le_exp (by positivity)
    nlinarith
  induction t with
  | zero => intro v hv; exact hsmall 0 v (by simpa using hv)
  | succ t ih =>
    intro v hv
    by_cases hvG : v < G₀
    · exact hsmall _ v hvG
    push Not at hvG
    have hv0 : (0:ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have h1 := ih (v - (v+1)/2) (by
      have h9 : 2^(t+1)*G₀ = 2*(2^t*G₀) := by ring
      rw [h9] at hv; omega)
    refine hmono (family_step hS (hG.trans hvG) (hG1.trans hvG) hP
      (hP9.trans (by gcongr)) hC₁ hE h1 (by positivity) hp hp3) ?_
    have h2 : √((v - (v+1)/2 : ℕ):ℝ) ≤ 3/4 * √v := by
      rw [show (3/4:ℝ) = √(9/16) by rw [show (9/16:ℝ) = (3/4)^2 by norm_num]; rw [Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      have h3 : 2 * (v - (v+1)/2) ≤ v := by omega
      have h4 : (2:ℝ) * ((v - (v+1)/2 : ℕ):ℝ) ≤ v := by exact_mod_cast h3
      linarith
    calc _ = (((E:ℝ)+1)^R)^(t+1) * (Real.exp (3*(p*√v)) *
          Real.exp (12*(p*√((v - (v+1)/2 : ℕ):ℝ)))) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h5 : p*√((v - (v+1)/2 : ℕ):ℝ) ≤ p*(3/4 * √v) := mul_le_mul_of_nonneg_left h2 hp.le
        linarith

/-- The number of distinct weights is bounded. -/
lemma distinct_le {R n₁ : ℕ} {C₁ P : ℝ} (hS : Step R n₁ C₁) (hP : 0 < P) {G : Type} [AddCommGroup G]
    [IsAddTorsionFree G] (W : Finset G) (hn : n₁ ≤ #W) (hW1 : 1 ≤ #W) (hP9 : P ≤ (#W:ℝ)^9)
    (hW : 2^#W ≤ P * setHits W) : (#W:ℝ) * √(#W) ≤ 2*(C₁*P) := by
  obtain ⟨N, γ, T, h1, h2, _, _, h5⟩ := hS G W P hn hP hP9 hW
  have h6 : #T ≤ ∏ l, (2 * N l + 1) := by
    have h7 : T ⊆ Fintype.piFinset fun l => Icc (-(N l:ℤ)) (N l) := fun c hc =>
      Fintype.mem_piFinset.mpr fun l => mem_Icc.mpr (abs_le.mp (h2 c hc l))
    refine (card_le_card h7).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    refine prod_congr rfl fun l _ => ?_
    rw [Int.card_Icc]; omega
  have h8 : ((#T : ℕ) : ℝ) ≤ C₁*P/√(#W) := by
    refine le_trans ?_ h5
    exact_mod_cast h6
  have hsq : (0:ℝ) < √(#W) := Real.sqrt_pos.mpr (by exact_mod_cast hW1)
  rw [le_div_iff₀ hsq] at h8
  have h9 : (#W:ℝ) ≤ 2 * #T := by exact_mod_cast (by omega : #W ≤ 2 * #T)
  nlinarith

end CubeRate
