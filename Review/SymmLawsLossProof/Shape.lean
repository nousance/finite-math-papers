module

public import Review.SymmLawsLossProof.Colour
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-! # Shapes for the lower construction -/

noncomputable section
namespace FiniteMath.SymmLaws
open Finset
open scoped Classical

def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- `f = min(M, F(n,t))`. -/
def free (n t : ℕ) : ℝ := min ((n.choose 2 : ℕ):ℝ) (lead n t)

theorem choose_real (n : ℕ) : ((n.choose 2 : ℕ):ℝ) = n*(n-1)/2 := Nat.cast_choose_two ℝ n

theorem wrap {n m a b h h' : ℕ} {x f f' M d Zc δ z : ℝ} (hh : 2 ≤ h) (h1 : h ≤ h') (h2 : h' ≤ h+1)
    (hn : n = a + b + 2) (hb : h' ≤ b) (hf1 : f' ≤ f) (hf2 : f ≤ f' + (h+3)*n)
    (hM : M = f' + Zc + 2*n - 3) (hd : (b:ℝ) ≤ 5*d + h) (hZc : (b:ℝ)*(b-1)/2 ≤ Zc)
    (hδ : δ = max 0 (((m:ℝ)-x) - (Zc - (b:ℝ)^2/(2*h')))) (hz : |z - ((m:ℝ)-x)| ≤ h'*b + δ) :
    |(f' + b - a) - f| ≤ (h+5)*(n:ℝ) ∧ 0 ≤ δ ∧ δ ≤ max 0 (((m:ℝ)-x) - (M-f) + 2*n + (25*d^2/h + h)) ∧
      ((m:ℝ) = x → δ = 0) ∧ |((m:ℝ) - z - 1 - a) - x| ≤ (h+5)*(n:ℝ) + δ := by
  have hhr : (2:ℝ) ≤ h := by exact_mod_cast hh
  have h1r : (h:ℝ) ≤ h' := by exact_mod_cast h1
  have h2r : (h':ℝ) ≤ h+1 := by exact_mod_cast h2
  have hbr : (h':ℝ) ≤ b := by exact_mod_cast hb
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have hnr : (n:ℝ) = a+b+2 := by rw [hn]; push_cast; ring
  have d1 : (b:ℝ)^2/(2*h') ≤ (b:ℝ)^2/(2*h) := by gcongr
  have d2 : (b:ℝ)^2/(2*h) ≤ 25*d^2/h + h := by
    rw [div_le_iff₀ (by linarith)]
    have : (25*d^2/h + h)*(2*h) = 50*d^2 + 2*h^2 := by field_simp; ring
    rw [this]
    have : (b:ℝ)^2 ≤ (5*d+h)^2 := by gcongr
    nlinarith [sq_nonneg (5*d-h)]
  have δ0 : 0 ≤ δ := by rw [hδ]; exact le_max_left _ _
  refine ⟨?_, δ0, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [hδ]; exact max_le_max le_rfl (by linarith)
  · intro hx
    rw [hδ, hx]
    refine max_eq_left ?_
    have : (b:ℝ)^2/(2*h') ≤ (b:ℝ)^2/4 := by gcongr; linarith
    nlinarith
  · rw [abs_le] at hz ⊢
    have : (h':ℝ)*b ≤ (h+1)*b := by gcongr
    constructor <;> nlinarith [hz.1, hz.2]

theorem shape {n m t h : ℕ} (hh : 2 ≤ h) (ht : 2*h+8 ≤ t) (htn : t ≤ n) {x : ℝ} (hxm : x ≤ m) :
    ∃ (W : ℕ) (Y : ℤ) (δ : ℝ), |(W:ℝ) - free n t| ≤ (h+5)*(n:ℝ) ∧ 0 ≤ δ ∧
      δ ≤ max 0 (((m:ℝ)-x) - (((n.choose 2 : ℕ):ℝ) - free n t) + 2*n + (25*((n:ℝ)-t)^2/h + h)) ∧
      ((m:ℝ) = x → δ = 0) ∧ |(Y:ℝ) - x| ≤ (h+5)*(n:ℝ) + δ ∧
      ∀ y : ℕ, (y:ℤ) = Y → W.choose y ≤ count n m t true := by
  have hhr : (2:ℝ) ≤ h := by exact_mod_cast hh
  have htnr : (t:ℝ) ≤ n := by exact_mod_cast htn
  rcases le_or_gt ((n:ℝ)*t/2 - (t:ℝ)^2/8) ((t:ℝ)^2/2) with hc | hc
  · obtain ⟨a, ha⟩ : ∃ a, t = a + h + 2 := ⟨t-2-h, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n = a + b + 2 := ⟨n-2-a, by omega⟩
    obtain ⟨c, hcs, j, hj, hz⟩ := near_edges (b := b) (h := h) (by omega) (by omega) a ((m:ℝ)-x) (by linarith)
    have hnr : (n:ℝ) = a+b+2 := by rw [hb]; push_cast; ring
    have htr : (t:ℝ) = a+h+2 := by rw [ha]; push_cast; ring
    have a3 : (3:ℝ) ≤ a := by exact_mod_cast (by omega : 3 ≤ a)
    have b0 : (h:ℝ) ≤ b := by exact_mod_cast (by omega : h ≤ b)
    have ca : a ≤ a.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
      exact Nat.mul_le_mul_left _ (by omega)
    have hf : free n t = min ((n:ℝ)*(n-1)/2) ((t:ℝ)^2/2) := by
      unfold free lead; rw [choose_real, max_eq_left hc]
    have key := wrap (m := m) (x := x) (f := free n t) (f' := a*(a-1)/2) (M := ((n.choose 2 : ℕ):ℝ))
      (d := (n:ℝ)-t) (Zc := b*(b-1)/2 + b*a) (z := ((partite c + b*j : ℕ):ℝ)) hh le_rfl (Nat.le_succ h) hb (by omega)
      (by
        rw [hf]
        refine le_min ?_ ?_
        · rw [hnr]; nlinarith
        · rw [htr]; nlinarith)
      (by
        rw [hf]
        refine (min_le_right _ _).trans ?_
        rw [htr, hnr]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ b-h) (by linarith : (0:ℝ) ≤ h)])
      (by rw [choose_real, hnr]; ring) (by rw [hnr, htr]; linarith) (by nlinarith) rfl
      (by rw [choose_real] at hz; exact hz)
    refine ⟨a.choose 2 + (a+b) - 2*a, (m:ℤ) - ((partite c + b*j : ℕ):ℤ) - 1 - a, _, ?_, key.2.1, key.2.2.1, key.2.2.2.1, ?_, ?_⟩
    · have : ((a.choose 2 + (a+b) - 2*a : ℕ):ℝ) = a*(a-1)/2 + b - a := by
        rw [Nat.cast_sub (by omega)]; push_cast; rw [choose_real]; ring
      rw [this]; exact key.1
    · have := key.2.2.2.2; push_cast at this ⊢; exact this
    · intro y hy
      rw [ha]
      exact internal (by omega) hh c hcs (fun i : Fin a => decide (i.1 < j)) hb (by rw [ones_prefix hj]; push_cast at hy; omega)
  · obtain ⟨h', a, h1, h2, ha⟩ : ∃ h' a, h ≤ h' ∧ h' ≤ h+1 ∧ t = 2*a + h' + 2 := by
      rcases Nat.even_or_odd' (t-2-h) with ⟨a, e | e⟩
      · exact ⟨h, a, le_rfl, by omega, by omega⟩
      · exact ⟨h+1, a, by omega, le_rfl, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n = a + b + 2 := ⟨n-2-a, by omega⟩
    obtain ⟨c, hcs, j, hj, hz⟩ := near_edges (b := b) (h := h') (by omega) (by omega) 0 ((m:ℝ)-x) (by linarith)
    obtain rfl : j = 0 := by omega
    have hnr : (n:ℝ) = a+b+2 := by rw [hb]; push_cast; ring
    have htr : (t:ℝ) = 2*a+h'+2 := by rw [ha]; push_cast; ring
    have a1 : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    have b0 : (a:ℝ)+h' ≤ b := by exact_mod_cast (by omega : a+h' ≤ b)
    have h1r : (h:ℝ) ≤ h' := by exact_mod_cast h1
    have h2r : (h':ℝ) ≤ h+1 := by exact_mod_cast h2
    have t0 : (0:ℝ) < t := by rw [htr]; linarith
    have tn : 5*(t:ℝ) ≤ 4*n := by
      have : (t:ℝ)*(5*t) ≤ t*(4*n) := by nlinarith
      exact le_of_mul_le_mul_left this t0
    have hf : free n t = min ((n:ℝ)*(n-1)/2) ((n:ℝ)*t/2 - (t:ℝ)^2/8) := by
      unfold free lead; rw [choose_real, max_eq_right hc.le]
    have key := wrap (m := m) (x := x) (f := free n t) (f' := a*(a-1)/2 + a*b) (M := ((n.choose 2 : ℕ):ℝ))
      (d := (n:ℝ)-t) (Zc := b*(b-1)/2) (z := ((partite c + b*0 : ℕ):ℝ)) hh h1 h2 hb (by omega)
      (by
        rw [hf]
        refine le_min ?_ ?_
        · rw [hnr]; nlinarith
        · rw [htr, hnr]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ b-a-h') (by linarith : (0:ℝ) ≤ h'+2)])
      (by
        rw [hf]
        refine (min_le_right _ _).trans ?_
        have e : (n:ℝ)*t/2 - (t:ℝ)^2/8 = a*(a-1)/2 + a*b + (n*(h'+2)/2 - a*(h'+2)/2 - (h'+2)^2/8 + 5/2*a) := by
          rw [htr, hnr]; ring
        rw [e]
        have e1 : (n:ℝ)*(h'+2)/2 ≤ n*(h+3)/2 := by
          have := mul_le_mul_of_nonneg_left (by linarith : (h':ℝ)+2 ≤ h+3) (Nat.cast_nonneg (α := ℝ) n)
          linarith
        have e2 : (0:ℝ) ≤ a*(h'+2)/2 := by positivity
        have e3 : 0 ≤ ((h':ℝ)+2)^2/8 := by positivity
        have e4 : (a:ℝ) ≤ n := by linarith
        have e5 : (n:ℝ)*(h+3)/2 + 5/2*n ≤ (h+3)*n := by nlinarith
        linarith)
      (by rw [choose_real, hnr]; ring) (by linarith) le_rfl rfl
      (by rw [choose_real] at hz; simpa using hz)
    refine ⟨a.choose 2 + a*b + (a+b) - 2*a, (m:ℤ) - ((partite c + b*0 : ℕ):ℤ) - 1 - a, _, ?_, key.2.1, key.2.2.1, key.2.2.2.1, ?_, ?_⟩
    · have : ((a.choose 2 + a*b + (a+b) - 2*a : ℕ):ℝ) = a*(a-1)/2 + a*b + b - a := by
        have : 2*a ≤ a.choose 2 + a*b + (a+b) := by omega
        rw [Nat.cast_sub this]; push_cast; rw [choose_real]; ring
      rw [this]; exact key.1
    · have := key.2.2.2.2; push_cast at this ⊢; exact this
    · intro y hy
      rw [ha]
      exact incident (by omega) (by omega) c hcs hb (by push_cast at hy; omega)

end FiniteMath.SymmLaws
