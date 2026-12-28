module

public import Mathlib.Data.Nat.Log
public import Review.CliqueCountProof.CliquePadding
public import Review.CliqueCountProof.CliqueTarget

@[expose] public section
/-!
# The initial interval and the number of covered binary places
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

def Initial (n t : ℕ) := ∀ y, n < y → y ≤ t → y ∈ spectrum n

def Covers (n b : ℕ) := ∀ y : ℕ, ∃ x ∈ spectrum n, x ≡ y [MOD 2^b]

def endpoint (n : ℕ) := Nat.findGreatest (Initial n) (2^n)
def width (n : ℕ) := Nat.findGreatest (Covers n) n

variable {n b t x N g s : ℕ}

lemma spectrum_le (h : x ∈ spectrum n) : x ≤ 2^n := by
  obtain ⟨G,rfl⟩ := mem_spectrum.mp h
  simpa using trivial_bound G

lemma spectrum_card_le (n : ℕ) : #(spectrum n) ≤ 2^n := by
  have sub : spectrum n ⊆ Ioc 0 (2^n) := by
    intro x hx
    refine mem_Ioc.mpr ⟨?_,spectrum_le hx⟩
    obtain ⟨G,rfl⟩ := mem_spectrum.mp hx
    exact card_pos.mpr ⟨∅,by simp⟩
  simpa using card_le_card sub

lemma minimum_mem (n : ℕ) : n+1 ∈ spectrum n := by
  exact mem_spectrum.mpr ⟨⊥,by simpa [restricted] using bottom_count (univ : Finset (Fin n))⟩

theorem initial_endpoint (n : ℕ) : Initial n (endpoint n) :=
  Nat.findGreatest_spec (Nat.zero_le _) (fun _ _ _ => by omega : Initial n 0)

theorem Initial.le (h : Initial n t) : t ≤ endpoint n := by
  apply Nat.le_findGreatest _ h
  rcases le_or_gt t n with ht|ht
  · exact ht.trans Nat.lt_two_pow_self.le
  · exact spectrum_le (h _ ht le_rfl)

theorem endpoint_le_card (n : ℕ) : endpoint n ≤ n + #(spectrum n) := by
  have sub : Ioc n (endpoint n) ⊆ spectrum n := by
    intro y hy
    exact initial_endpoint _ _ (mem_Ioc.mp hy).1 (mem_Ioc.mp hy).2
  have h := card_le_card sub
  rw [Nat.card_Ioc] at h
  omega

theorem Covers.card (h : Covers n b) : 2^b ≤ #(spectrum n) := by
  have sub : range (2^b) ⊆ (spectrum n).image (· % 2^b) := by
    intro y hy
    obtain ⟨x,hx,he⟩ := h y
    exact mem_image.mpr ⟨x,hx,Eq.trans he (Nat.mod_eq_of_lt (mem_range.mp hy))⟩
  simpa using (card_le_card sub).trans card_image_le

theorem Covers.le (h : Covers n b) : b ≤ width n := by
  apply Nat.le_findGreatest _ h
  by_contra! ht
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) ht).not_ge (h.card.trans (spectrum_card_le n))

theorem covers_width (n : ℕ) : Covers n (width n) :=
  Nat.findGreatest_spec (Nat.zero_le n)
    (fun _ => ⟨_,minimum_mem n,by simp [Nat.ModEq,Nat.mod_one]⟩ : Covers n 0)

theorem Initial.covers (h : Initial n t) (ht : n + 2^b ≤ t) : Covers n b := by
  intro y
  let d := y+(n+1)*2^b-(n+1)
  have hd : n+1 ≤ y+(n+1)*2^b :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (Nat.le_add_left _ _)
  refine ⟨n+1+d%2^b,h _ (by omega) (by have := Nat.mod_lt d (Nat.two_pow_pos b); omega),?_⟩
  refine (Nat.ModEq.add_left (n+1) (show d%2^b ≡ d [MOD 2^b] from Nat.mod_mod ..)).trans ?_
  rw [show n+1+d = y+(n+1)*2^b from Nat.add_sub_of_le hd]
  exact Nat.add_mul_mod_self_right ..

theorem initial_interval (hn : n ≤ 2^N) (hg : N < 2^g) (hs : 0 < s) (hp : 0 < g)
    (ht : t + reserve N s g ≤ n) : Initial n (2^t) := by
  intro y hy h
  have hz : Nat.log 2 y ≤ t := by
    simpa [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) h
  obtain ⟨v,hv,hmem⟩ := target hg hs hp (hz.trans (by omega : t ≤ 2^N))
    (Nat.pow_log_le_self 2 (by omega : y ≠ 0)) (Nat.lt_pow_succ_log_self (by decide) _)
  exact pad (by omega : v ≤ n) hy hmem

end CliqueCounts
