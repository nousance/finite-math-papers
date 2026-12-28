module

public import Review.CliqueCountProof.CliqueProgram

@[expose] public section
/-!
# Integer allocation of blocks

At scale N at most 2^N places remain. One block, possibly empty,
brings the remainder down to 2^(N-s). The quadratic budget telescopes.
-/
noncomputable section
namespace CliqueCounts

def overhead (s g : ℕ) := 2*g + 4*2^s

namespace Schedule
variable {m a s g N : ℕ}

private lemma choose_width {q T : ℕ} (ha : a ≤ m) (hp : 0 < q)
    (hq : g ≤ q) (hm : m-a ≤ T*q) :
    ∃ t ≤ T, a+t*q ≤ m ∧ m-(a+t*q) ≤ 4*q ∧
      (0 < t → a+(t+1)*q+g-1 ≤ m) := by
  by_cases h : m-a ≤ 4*q
  · exact ⟨0,Nat.zero_le _,by simpa,by simpa using h,by simp⟩
  have high : 4 ≤ (m-a)/q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have low : (m-a)/q ≤ T := (Nat.div_le_iff_le_mul hp).mpr (by omega)
  have hq' := Nat.mod_lt (m-a) hp
  have he := Nat.mod_add_div (m-a) q
  rw [mul_comm q] at he
  refine ⟨(m-a)/q-2,by omega,?_⟩
  rw [Nat.sub_mul,Nat.add_mul,one_mul,Nat.sub_mul]
  omega

private lemma power_split (h : s+2 ≤ N) :
    2^N = 4*2^s*2^(N-s-2) ∧ 2^(N-s) = 4*2^(N-s-2) := by
  constructor
  · rw [show 4 = (2:ℕ)^2 from rfl,← pow_add,← pow_add]
    congr 1
    omega
  · rw [show 4 = (2:ℕ)^2 from rfl,← pow_add]
    congr 1
    omega

private lemma step (ha : a ≤ m) (hg : g ≤ a) (hm : m-a ≤ 2^N) (hn : N < 2^g)
    (hs : s+2 ≤ N) (hq : g ≤ 2^(N-s-2)) :
    ∃ a' k, a ≤ a' ∧ a' ≤ m ∧ m-a' ≤ 2^(N-s) ∧
      k ≤ N+overhead s g ∧ Encodes m a a' k (k*2^(m+N+overhead s g)) := by
  obtain ⟨h1,h2⟩ := power_split hs
  rw [h1] at hm
  rw [h2]
  obtain ⟨t,ht,fit,rem,core⟩ := choose_width ha (Nat.two_pow_pos _) hq hm
  by_cases hp : 0 < t
  · let w := N-s-2 + 2*g + t
    have hw : w ≤ N + overhead s g := by unfold w overhead; omega
    refine ⟨_,w,Nat.le_add_right _ _,fit,rem,hw,?_⟩
    apply (block_encodes (by omega : N-s-2 < 2^g) hg hp (core hp)).weaken
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m+w ≤ m+N+overhead s g by omega)).trans
        (Nat.le_mul_of_pos_left _ (show 0 < w by unfold w; omega))
  · have hz : t = 0 := by omega
    rw [hz,zero_mul,add_zero] at rem
    exact ⟨a,0,le_rfl,ha,rem,Nat.zero_le _,by simpa using Encodes.zero m a⟩

private lemma price {k l e : ℕ} (hs : s ≤ N) (hk : k ≤ N+e)
    (hl : 2*s*l ≤ (N-s)*(N-s+s+2*e)) :
    2*s*(k+l) ≤ N*(N+s+2*e) := by
  have he : 2*s*(N+e) + (N-s)*(N-s+s+2*e) = N*(N+s+2*e) := by
    rw [Nat.sub_add_cancel hs,Nat.sub_mul]
    have : s*(N+2*e) ≤ N*(N+2*e) := Nat.mul_le_mul_right _ hs
    rw [← Nat.add_sub_assoc this]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [Nat.mul_add,← he]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hk) hl

theorem blocks (ha : a ≤ m) (hg : g ≤ a) (hm : m-a ≤ 2^N)
    (hn : N < 2^g) (hs : 0 < s) (hp : 0 < g) :
    ∃ b k, a ≤ b ∧ b ≤ m ∧ m-b ≤ 4*2^s*g ∧
      2*s*k ≤ N*(N+s+2*overhead s g) ∧ Encodes m a b k (k*2^(m+N+overhead s g)) := by
  induction N using Nat.strong_induction_on generalizing a with
  | ind N ih =>
    by_cases hr : m-a ≤ 4*2^s*g
    · exact ⟨a,0,le_rfl,ha,hr,by simp,by simpa using Encodes.zero m a⟩
    have hN : s+2 ≤ N := by
      by_contra! hc
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hc.le
      rw [pow_add,pow_two] at h
      have := Nat.le_mul_of_pos_right (4*2^s) hp
      omega
    have hq : g ≤ 2^(N-s-2) := by
      rw [(power_split hN).1] at hm
      by_contra! hc
      exact hr (hm.trans (Nat.mul_le_mul_left _ hc.le))
    obtain ⟨a',k,ha',ham,rem,hk,code⟩ := step ha hg hm hn hN hq
    have hlt : N-s < N := by omega
    obtain ⟨b,l,hb,hbm,hrem,hl,rest⟩ := ih _ hlt ham (hg.trans ha') rem (hlt.trans hn)
    refine ⟨b,k+l,ha'.trans hb,hbm,hrem,price (by omega) hk hl,?_⟩
    apply (code.add rest).weaken
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _

end Schedule

/-- Includes the first g places. All contributions are bounded together,
regardless of the word selected. -/
theorem schedule {m N s g : ℕ} (hg : g ≤ m) (hm : m ≤ 2^N)
    (hn : N < 2^g) (hs : 0 < s) (hp : 0 < g) :
    ∃ b k, b ≤ m ∧ m-b ≤ 4*2^s*g ∧
      k ≤ g + N*(N+s+2*overhead s g)/(2*s) ∧ Encodes m 0 b k (k*2^(m+N+overhead s g)) := by
  obtain ⟨b,k,_,hb,hr,hk,h⟩ :=
    Schedule.blocks hg le_rfl ((Nat.sub_le m g).trans hm) hn hs hp
  refine ⟨b,g+k,hb,hr,Nat.add_le_add_left ?_ _,?_⟩
  · rw [Nat.le_div_iff_mul_le (by omega),mul_comm]; exact hk
  apply ((Encodes.low_places hg).add h).weaken
  rw [Nat.add_mul]
  have : 0 < overhead s g := by unfold overhead; omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _

end CliqueCounts
