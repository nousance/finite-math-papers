module

public import Review.SymmTypesProof.Params
public import Review.SymmTypesProof.Ground
public import Review.SymmTypesProof.Entropy
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # The lower bound -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset Matrix Module
open scoped Classical

variable {L : Finset ℂ}

/-- Tables of the model with prescribed counts and rank `T`. -/
def exactly (k : Kind) (n : ℕ) (m : ↥L → ℕ) (T : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ (ω : ℕ → ℕ → ↥L) (δ : ℕ → ℂ), (∀ i < n, k.diag L (δ i)) ∧ (∀ l, cnt n ω l = m l) ∧ A = tab k n ω δ ∧ A.rank = T}

theorem exactly_finite (k : Kind) (n : ℕ) (m : ↥L → ℕ) (T : ℕ) : (exactly k n m T).Finite := by
  let P : Finset ℂ := insert 0 (L ∪ L.image fun x => k.sign * x)
  refine (Set.Finite.pi' (t := fun _ : Fin n => {f : Fin n → ℂ | ∀ j, f j ∈ (P : Set ℂ)}) fun _ => Set.Finite.pi' fun _ => P.finite_toSet).subset ?_
  rintro A ⟨ω, δ, h1, -, rfl, -⟩ i j
  simp only [mat, of_apply, SetLike.mem_coe, P, mem_insert, mem_union, mem_image]
  split
  · exact Or.inr (Or.inl (ω i j).2)
  · split
    · exact Or.inr (Or.inr ⟨_, (ω j i).2, rfl⟩)
    · have := h1 i i.2
      cases k
      · exact Or.inr (Or.inl this)
      · exact Or.inl this
      · exact Or.inl this

theorem tab_letters (k : Kind) {n : ℕ} {ω ω' : ℕ → ℕ → ↥L} {δ δ' : ℕ → ℂ} (h : tab k n ω δ = tab k n ω' δ') {i j : ℕ} (hij : i < j) (hj : j < n) :
    ω i j = ω' i j := by
  have := congrFun (congrFun h ⟨i, by omega⟩) ⟨j, hj⟩
  simp only [mat, of_apply, Fin.lt_def, hij, ite_true] at this
  exact Subtype.ext this

theorem inject {A X : Type} {S : Set X} (hS : S.Finite) (F : Finset A) (R : A → X → Prop) (h1 : ∀ α ∈ F, ∃ M ∈ S, R α M)
    (h2 : ∀ α β M, R α M → R β M → α = β) : F.card ≤ S.ncard := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨α₀, h₀⟩
  · simp
  obtain ⟨M₀, -, -⟩ := h1 α₀ h₀
  have ex : ∀ α, ∃ M, α ∈ F → M ∈ S ∧ R α M := fun α => by
    by_cases h : α ∈ F
    · obtain ⟨M, a, b⟩ := h1 α h; exact ⟨M, fun _ => ⟨a, b⟩⟩
    · exact ⟨M₀, fun h' => absurd h' h⟩
  choose Φ hΦ using ex
  rw [← card_image_of_injOn (f := Φ) (s := F), ← Set.ncard_coe_finset]
  · refine Set.ncard_le_ncard (fun M hM => ?_) hS
    obtain ⟨α, hα, rfl⟩ := mem_image.1 (mem_coe.1 hM)
    exact (hΦ α hα).1
  · intro α hα β hβ h
    exact h2 α β _ (hΦ α hα).2 (h ▸ (hΦ β hβ).2)

set_option maxHeartbeats 400000 in
/-- All fillings of the chosen free positions lead to different tables. -/
theorem assemble (hL : 2 ≤ L.card) (k : Kind) (h0 : k = .alternating → (0:ℂ) ∈ L) {N B n a g b ρ σ p T : ℕ} (hN : N + B = n) (hb : 1 ≤ b)
    (bag : g = a ∨ (g = N ∧ 2*a ≤ N)) (hgN : g ≤ N) (γ : ℕ → ℕ → ↥L) (δ : ℕ → ℂ) (hδ : ∀ i < b, k.diag L (δ i)) (hγ' : (tab k b γ δ).rank ≤ ρ)
    (y m : ↥L → ℕ) (hy : ∑ l, y l + N ≤ (fr N a g).card)
    (hq : ∀ l, y l + (p*n + n + ((fr N a g).card - ∑ l, y l) + N*b) ≤ m l)
    (ht' : N.choose 2 + L.card * ((p*n + n + ((fr N a g).card - ∑ l, y l) + N*b) + b*b) ≤ ∑ l, m l)
    (σN : (N/b+2)*(ρ+1) ≤ σ) (hp : p = 2*σ+9) (h2B : 2*B ≤ T) (r1 : T+6+σ-2*B ≤ min g (2*a)) (r2 : min g (2*a) ≤ T+6+σ-2*B+1)
    (hpB : p ≤ B) (hTn : T ≤ n) (quad : L.card * (N+B) ≤ (B-p).choose 2) (hpar : k = .alternating → Even T) (hm : ∑ l, m l = n.choose 2) :
    Nat.multinomial univ y ≤ (exactly k n m T).ncard := by
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, k.diag L δ₀ := ⟨δ 0, hδ 0 (by omega)⟩
  obtain ⟨A, hA1, hA2, hA3⟩ := core_family hL k h0 (D := p*n + n) hb bag hgN δ₀ hδ₀ γ δ hδ hγ' y m hy hq ht'
  -- extend every core
  have main : ∀ α : ↥A → ↥L, (∀ l, occ α l = y l) → ∃ (ω : ℕ → ℕ → ↥L) (δ : ℕ → ℂ), (∀ e : ↥A, ω e.1.1 e.1.2 = α e) ∧
      tab k n ω δ ∈ exactly k n m T := by
    intro α hα
    obtain ⟨ω, δ', q1, q2, q3, q4, q5⟩ := hA3 α hα
    obtain ⟨ω', δ'', g1, g2, g3, g4⟩ := extend hL k h0 (B := B) (p := p) (T := T) ω δ' q2 (by omega) hpB (by omega) (by omega)
      (fun hk => ⟨hpar hk, by
        refine alternating_even _ ?_
        have := tab_transpose k N ω δ' q2
        rw [this, hk]; rfl⟩) m (by rw [hN]; exact hm) (fun l => by rw [hN]; have := q5 l; omega) quad
    rw [hN] at g2 g3 g4
    refine ⟨ω', δ'', fun e => ?_, ω', δ'', g2, g4, rfl, g3⟩
    have := mem_prs.1 (hA1 e.2)
    rw [g1 _ _ this.1 this.2, q1]
  obtain ⟨𝒜, card𝒜, mem𝒜⟩ := fill_set (P := ↥A) y (by rw [Fintype.card_coe, hA2])
  rw [← card𝒜]
  refine inject (exactly_finite k n m T) 𝒜 (fun α M => ∃ (ω : ℕ → ℕ → ↥L) (δ : ℕ → ℂ), M = tab k n ω δ ∧ ∀ e : ↥A, ω e.1.1 e.1.2 = α e)
    (fun α hα => ?_) fun α β M h1 h2 => ?_
  · obtain ⟨ω, δ, g1, g2⟩ := main α ((mem𝒜 α).1 hα)
    exact ⟨_, g2, ω, δ, rfl, g1⟩
  · obtain ⟨ω, δ, g1, g2⟩ := h1
    obtain ⟨ω', δ', g3, g4⟩ := h2
    funext e
    have := mem_prs.1 (hA1 e.2)
    rw [← g2, ← g4, tab_letters k (g1.symm.trans g3) this.1 (by omega)]


theorem aux_free {n B N F f η ε : ℝ} (hε : ε = η/1000) (n0 : 0 < n) (hNr : N = n - B) (B1 : 1 ≤ B) (Bn : B ≤ ε*n)
    (h3 : 1000 ≤ η*n) (F1 : f - F ≤ 4*(n*B)) (F3 : η/8*n^2 ≤ f) : N < F := by
  have h1 : n*B ≤ n*(ε*n) := by gcongr
  have h2 : ε*(n*n) = η/1000*(n*n) := by rw [hε]
  have h4 : 1000*n ≤ η*(n*n) := by nlinarith
  nlinarith

theorem aux_total {n B N q : ℝ} (n1000 : 1000 ≤ n) (hNr : N = n - B) (B1 : 1 ≤ B) (Bn : B ≤ n/1000) (h1 : q ≤ n*B/16) :
    N*(N-1)/2 + q ≤ n*(n-1)/2 := by
  subst hNr; nlinarith

theorem aux_quad {K n B p ε' : ℝ} (e : ε' ≤ 1/1000) (B1 : 1 ≤ B) (p9 : 9 ≤ p) (p3 : p ≤ ε'*B) (p4 : K*n ≤ ε'*(B*B)) :
    K*n ≤ (B-p)*(B-p-1)/2 := by
  have h2 : p ≤ B/1000 := p3.trans (by nlinarith)
  have h3 : K*n ≤ B*B/1000 := p4.trans (by nlinarith [mul_pos (by linarith : 0 < B) (by linarith : 0 < B)])
  have h6 : (B*(99/100))*(B*(9/10)) ≤ (B-p)*(B-p-1) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

theorem aux_log {n B : ℝ} (n1000 : 1000 ≤ n) (B1 : 1 ≤ B) : Real.log (n^2/2+1) ≤ 2*(n*B) := by
  have h1 : n^2/2 + 1 ≤ n^2 := by nlinarith
  refine (Real.log_le_log (by positivity) h1).trans ?_
  rw [Real.log_pow]
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < n)
  push_cast
  nlinarith

set_option maxHeartbeats 6400000 in
/-- The count, for orders satisfying the smallness conditions. -/
theorem count_lower (hL : 2 ≤ L.card) (k : Kind) (h0 : k = .alternating → (0:ℂ) ∈ L) {C : ℝ} (hC : 0 ≤ C) (hG : Ground L k C)
    {η ε c : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) (hε : ε = η/1000) {ε' : ℝ} (ε0 : 0 < ε') (e1 : ε' ≤ ε) (hc : c = min η (1/L.card)) (e2 : ε' ≤ c*(η/16))
    (e3 : ε' ≤ 1/(16*L.card)) {n b B t T : ℕ} (hb : 1 ≤ b) (hB : 1 ≤ B)
    (p1 : ((2 * sig C n b + 9 : ℕ):ℝ) * n + 4*n + n*b + b*b ≤ ε' * (n*B)) (p2 : (B:ℝ) ≤ ε' * n) (p3 : ((2 * sig C n b + 9 : ℕ):ℝ) ≤ ε' * B)
    (p4 : (L.card:ℝ) * n ≤ ε' * (B*B)) (p6 : 1/ε' ≤ n)
    (ht : η*n ≤ t) (htn : t ≤ n) (hT : T = t ∨ T + 1 = t) (hpar : k = .alternating → Even T) (m : ↥L → ℕ) (hm : ∑ l, m l = n.choose 2)
    (hmη : ∀ l, η * (n.choose 2 : ℕ) ≤ m l) {f lam : ℝ} (hf : f = min ((n.choose 2 : ℕ):ℝ) (max ((t:ℝ)^2/2) (n*t/2 - (t:ℝ)^2/8)))
    (hx : ∑ l, min (m l : ℝ) lam = f) :
    0 < (exactly k n m T).ncard ∧ ∑ l, min (m l : ℝ) lam * Real.log (f / min (m l : ℝ) lam) -
      (5*|Real.log c| + L.card * (|Real.log c| + 4)) * (n*B) ≤ Real.log (exactly k n m T).ncard := by
  have K2 : (2:ℝ) ≤ L.card := by exact_mod_cast hL
  have c0 : 0 < c := by rw [hc]; exact lt_min η0 (by positivity)
  have ε00 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1/1000 := by rw [hε]; linarith
  have B1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have n0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) p6
  have hBn : B ≤ n := by
    have : (B:ℝ) ≤ n := p2.trans (by nlinarith)
    exact_mod_cast this
  obtain ⟨N, hN⟩ : ∃ N, N + B = n := ⟨n - B, by omega⟩
  have hNr : (N:ℝ) = n - B := by rw [← hN]; push_cast; ring
  obtain ⟨h2B, a, g, bag, hgN, r1, r2, F1, F2, F3⟩ := branch (σ := sig C n b) η0 η1 hε hN hB (p2.trans (by gcongr)) (p3.trans (by gcongr))
    ((one_div_le_one_div_of_le ε0 e1).trans p6) ht htn hT
  rw [← hf] at F1 F2 F3
  set F := (fr N a g).card with hF
  set σ := sig C n b with hσ
  have n1000 : (1000:ℝ) ≤ n := by
    refine le_trans ?_ p6
    rw [le_div_iff₀ ε0]; linarith
  have Bn : (B:ℝ) ≤ ε*n := p2.trans (by gcongr)
  have fpos : 0 < f := lt_of_lt_of_le (by positivity) F3
  -- the allocation
  have x1 : ∀ l, c*f ≤ min (m l : ℝ) lam := by
    intro l
    have cη : c ≤ η := by rw [hc]; exact min_le_left _ _
    have ck : c ≤ 1/L.card := by rw [hc]; exact min_le_right _ _
    refine le_min ?_ ?_
    · refine le_trans ?_ (hmη l)
      have : f ≤ (n.choose 2 : ℕ) := by rw [hf]; exact min_le_left _ _
      exact mul_le_mul cη this fpos.le η0.le
    · have : f ≤ L.card * lam := by
        rw [← hx]
        refine (sum_le_sum fun l _ => min_le_right _ _).trans (le_of_eq ?_)
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      calc c*f ≤ 1/L.card * f := by gcongr
        _ ≤ 1/L.card * (L.card*lam) := by gcongr
        _ = lam := by field_simp
  set x : ↥L → ℝ := fun l => min (m l : ℝ) lam with hxdef
  have x0 : ∀ l, 0 < x l := fun l => lt_of_lt_of_le (by positivity) (x1 l)
  have xm : ∀ l, x l ≤ m l := fun l => min_le_left _ _
  have nB0 : 0 ≤ (n:ℝ)*B := by positivity
  have FN : (N:ℝ) < F := aux_free hε n0 hNr B1 Bn (by
      have h4 : 1/ε ≤ n := (one_div_le_one_div_of_le ε0 e1).trans p6
      rw [div_le_iff₀ ε00, hε] at h4; linarith) F1 F3
  set s : ℝ := (F - N)/f with hs
  have s0 : 0 < s := div_pos (by linarith) fpos
  have sf : s*f = F - N := by rw [hs]; field_simp
  let y : ↥L → ℕ := fun l => ⌊s * x l⌋₊
  have y1 : ∀ l, (y l:ℝ) ≤ s * x l := fun l => Nat.floor_le (mul_pos s0 (x0 l)).le
  have y2 : ∀ l, s * x l - 1 ≤ y l := fun l => by have := Nat.lt_floor_add_one (s * x l); simp only [y]; linarith
  have Y1 : ((∑ l, y l : ℕ):ℝ) ≤ F - N := by
    rw [← sf, Nat.cast_sum, ← hx, mul_sum]; exact sum_le_sum fun l _ => y1 l
  have Y2 : (F:ℝ) - N - L.card ≤ ((∑ l, y l : ℕ):ℝ) := by
    have := sum_le_sum fun l (_ : l ∈ (univ : Finset ↥L)) => y2 l
    rw [sum_sub_distrib, ← mul_sum, hx, sf, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_coe] at this
    rw [Nat.cast_sum]; exact this
  have hy : ∑ l, y l + N ≤ F := by
    have : ((∑ l, y l : ℕ):ℝ) + N ≤ F := by linarith
    exact_mod_cast this
  have kn : (L.card:ℝ) ≤ n := by
    have h1 : 16*(L.card:ℝ) ≤ 1/ε' := by
      rw [le_div_iff₀ ε0]
      rw [le_div_iff₀ (by positivity)] at e3; linarith
    linarith
  set p := 2*σ+9 with hp
  -- the uncontrolled positions
  have V : ((p*n + n + (F - ∑ l, y l) + N*b : ℕ):ℝ) + b*b ≤ ε'*(n*B) := by
    push_cast [Nat.cast_sub (show ∑ l, y l ≤ F by omega)]
    have h1 : (N:ℝ)*b ≤ n*b := by gcongr; omega
    have h2 : (F:ℝ) - ∑ l, (y l:ℝ) ≤ 2*n := by rw [← Nat.cast_sum]; rw [hNr] at Y2; linarith
    push_cast at p1
    linarith
  have hq : ∀ l, y l + (p*n + n + (F - ∑ l, y l) + N*b) ≤ m l := by
    intro l
    have h1 : c*(η/16*(n*B)) ≤ x l - s * x l := by
      have h2 : (1-s)*f = f - F + N := by rw [sub_mul, sf]; ring
      have h3 : 0 ≤ 1 - s := by
        by_contra h; push Not at h
        have : (1-s)*f < 0 := mul_neg_of_neg_of_pos h fpos
        have : 0 ≤ η/16*(n*B) := by positivity
        have : (0:ℝ) ≤ N := Nat.cast_nonneg _
        linarith
      have h4 : (1-s)*(c*f) ≤ (1-s)*x l := by gcongr; exact x1 l
      have h5 : c*(η/16*(n*B)) ≤ c*((1-s)*f) := by
        refine mul_le_mul_of_nonneg_left ?_ c0.le
        rw [h2]; have : (0:ℝ) ≤ N := Nat.cast_nonneg _
        linarith
      linarith
    have h2 : ε'*(n*B) ≤ c*(η/16*(n*B)) := by
      calc _ ≤ (c*(η/16))*(n*B) := by gcongr
        _ = _ := by ring
    have : ((y l + (p*n + n + (F - ∑ l, y l) + N*b) : ℕ):ℝ) ≤ m l := by
      rw [Nat.cast_add]
      have := y1 l; have := xm l
      have : (0:ℝ) ≤ b*b := by positivity
      linarith
    exact_mod_cast this
  have ht' : N.choose 2 + L.card * ((p*n + n + (F - ∑ l, y l) + N*b) + b*b) ≤ ∑ l, m l := by
    have h1 : (L.card:ℝ) * (((p*n + n + (F - ∑ l, y l) + N*b : ℕ):ℝ) + b*b) ≤ n*B/16 := by
      calc _ ≤ (L.card:ℝ) * (ε'*(n*B)) := by gcongr
        _ ≤ L.card * (1/(16*L.card)*(n*B)) := by gcongr
        _ = _ := by field_simp
    have : ((N.choose 2 + L.card * ((p*n + n + (F - ∑ l, y l) + N*b) + b*b) : ℕ):ℝ) ≤ ((n.choose 2 : ℕ):ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add (p*n + n + (F - ∑ l, y l) + N*b), Nat.cast_mul b b, choose_real, choose_real]
      exact aux_total n1000 hNr B1 (Bn.trans (by nlinarith)) h1
    rw [hm]; exact_mod_cast this
  obtain ⟨γ, δ, hδ, hγ⟩ := hG b hb
  have hγ' : (tab k b γ δ).rank ≤ ⌊C * (b:ℝ)^((2:ℝ)/3)⌋₊ := Nat.le_floor hγ
  have σN : (N/b+2)*(⌊C * (b:ℝ)^((2:ℝ)/3)⌋₊+1) ≤ σ := by
    rw [hσ, sig]; gcongr; omega
  have hpB : p ≤ B := by
    have : (p:ℝ) ≤ B := p3.trans (by nlinarith)
    exact_mod_cast this
  have hTn : T ≤ n := by omega
  have quad : L.card * (N+B) ≤ (B-p).choose 2 := by
    have h1 : ((L.card * (N+B) : ℕ):ℝ) ≤ ((B-p).choose 2 : ℕ) := by
      rw [choose_real, Nat.cast_sub hpB, hN, Nat.cast_mul]
      have p9 : (9:ℝ) ≤ p := by rw [hp]; push_cast; linarith [(Nat.cast_nonneg σ : (0:ℝ) ≤ σ)]
      exact aux_quad (e1.trans ε1) B1 p9 p3 p4
    exact_mod_cast h1
  have big : Nat.multinomial univ y ≤ (exactly k n m T).ncard :=
    assemble hL k h0 hN hb bag hgN γ δ hδ hγ' y m hy hq ht' σN hp h2B r1 r2 hpB hTn quad hpar hm
  have pos : 0 < Nat.multinomial univ y := Nat.multinomial_pos _ _
  refine ⟨pos.trans_le big, ?_⟩
  have l1 : Real.log (Nat.multinomial univ y) ≤ Real.log (exactly k n m T).ncard :=
    Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast big)
  refine le_trans ?_ l1
  have fn : f ≤ (n:ℝ)^2/2 := by
    have : f ≤ (n.choose 2 : ℕ) := by rw [hf]; exact min_le_left _ _
    rw [choose_real] at this; nlinarith
  have s1 : s ≤ 1 := by
    rw [hs, div_le_one fpos]
    have : 0 ≤ η/16*(n*B) := by positivity
    have : (0:ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have sc := scaled (x := x) (H := (n:ℝ)^2/2) x0 hx s0 c0 x1 (fun l => by
    have h1 : x l ≤ f := by rw [← hx]; exact single_le_sum (fun j _ => (x0 j).le) (mem_univ l)
    calc s * x l ≤ 1 * x l := by gcongr; exact (x0 l).le
      _ ≤ _ := by linarith) fpos
  rw [Fintype.card_coe] at sc
  refine le_trans ?_ sc
  -- compare the losses
  set Λ := |Real.log c| with hΛ
  have Λ0 : 0 ≤ Λ := abs_nonneg _
  have ent0 : ∑ l, x l * Real.log (f / x l) ≤ f*Λ := by
    rw [← hx, sum_mul]
    refine sum_le_sum fun l _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (x0 l).le
    rw [hx]
    refine le_trans (Real.log_le_log (div_pos fpos (x0 l)) (show f / x l ≤ 1/c from ?_)) ?_
    · rw [div_le_div_iff₀ (x0 l) c0]; linarith [x1 l]
    · rw [one_div, Real.log_inv]; exact neg_le_abs _
  have loss : (1-s)*∑ l, x l * Real.log (f / x l) ≤ 5*Λ*(n*B) := by
    have h1 : (1-s)*f ≤ 5*(n*B) := by
      have : (1-s)*f = f - F + N := by rw [sub_mul, sf]; ring
      rw [this, hNr]; nlinarith
    calc _ ≤ (1-s)*(f*Λ) := mul_le_mul_of_nonneg_left ent0 (by linarith)
      _ = ((1-s)*f)*Λ := by ring
      _ ≤ (5*(n*B))*Λ := by gcongr
      _ = _ := by ring
  have lg1 : Real.log ((n:ℝ)^2/2+1) ≤ 2*(n*B) := aux_log n1000 B1
  have nB1 : 1 ≤ (n:ℝ)*B := by nlinarith
  have rest : (L.card:ℝ) * (Λ + 2 + Real.log ((n:ℝ)^2/2+1)) ≤ L.card*(Λ+4)*(n*B) := by
    have : Λ + 2 + Real.log ((n:ℝ)^2/2+1) ≤ (Λ+4)*(n*B) := by nlinarith
    calc _ ≤ (L.card:ℝ) * ((Λ+4)*(n*B)) := by gcongr
      _ = _ := by ring
  linarith

/-- The lower bound with error `n^(19/10)`. -/
theorem lower (hL : 2 ≤ L.card) (k : Kind) (h0 : k = .alternating → (0:ℂ) ∈ L) {C : ℝ} (hC : 0 ≤ C) (hG : Ground L k C)
    {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) : ∃ (n₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (n t T : ℕ) (m : ↥L → ℕ) (f lam : ℝ), n₀ ≤ n → η*n ≤ t → t ≤ n →
      (T = t ∨ T + 1 = t) → (k = .alternating → Even T) → ∑ l, m l = n.choose 2 → (∀ l, η * (n.choose 2 : ℕ) ≤ m l) →
      f = min ((n.choose 2 : ℕ):ℝ) (max ((t:ℝ)^2/2) (n*t/2 - (t:ℝ)^2/8)) → ∑ l, min (m l : ℝ) lam = f →
      0 < (exactly k n m T).ncard ∧ ∑ l, min (m l : ℝ) lam * Real.log (f / min (m l : ℝ) lam) - K * (n:ℝ)^((19:ℝ)/10) ≤
        Real.log (exactly k n m T).ncard := by
  have K2 : (2:ℝ) ≤ L.card := by exact_mod_cast hL
  set c := min η (1/L.card) with hc
  have c0 : 0 < c := lt_min η0 (by positivity)
  set ε' := min (η/1000) (min (c*(η/16)) (1/(16*L.card)))
  have ε0 : 0 < ε' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨n₀, hn⟩ := orders C hC L.card ε' ε0
  have K0 : 0 ≤ 5*|Real.log c| + L.card * (|Real.log c| + 4) := by positivity
  refine ⟨n₀, _, K0, fun n t T m f lam h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  obtain ⟨b, B, hb, hB, p1, p2, p3, p4, p5, p6⟩ := hn n h1
  obtain ⟨q1, q2⟩ := count_lower hL k h0 hC hG η0 η1 rfl ε0 (min_le_left _ _) hc ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hb hB p1 p2 p3 p4 p6 h2 h3 h4 h5 m h6 h7 h8 h9
  refine ⟨q1, le_trans ?_ q2⟩
  have := mul_le_mul_of_nonneg_left p5 K0
  linarith

end FiniteMath.SymmTypes
