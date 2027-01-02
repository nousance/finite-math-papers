module

public import Review.BinaryProductProof.DenseEnvelope

@[expose] public section

/-! # Pairs of columns with a common sum

Fix two columns `p ≠ ±q` and `s = p + q`. The rows split into those with `s = 0` and the rest. The
partners are the columns `u` for which `s - u` is a column. -/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

theorem isSign_cases {x : ℝ} (h : IsSign x) : x = 1 ∨ x = -1 := h

theorem sum_signs {x y : ℝ} (hx : IsSign x) (hy : IsSign y) : x+y = 0 ∨ x+y = 2 ∨ x+y = -2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

namespace System
variable (S : System)

structure Core (p q : S.I → ℝ) : Prop where
  left : p ∈ S.B
  right : q ∈ S.B
  ne : p ≠ q
  opp : p ≠ -q

def partners (s : S.I → ℝ) : Finset (S.I → ℝ) := S.B.filter fun u => s - u ∈ S.B

def zeros (s : S.I → ℝ) : Finset S.I := univ.filter fun i => s i = 0

variable {S} {p q : S.I → ℝ}

theorem mem_zeros {s : S.I → ℝ} {i : S.I} : i ∈ S.zeros s ↔ s i = 0 := by simp [zeros]

theorem Core.cases (c : S.Core p q) (i : S.I) : (p+q) i = 0 ∨ (p+q) i = 2 ∨ (p+q) i = -2 :=
  sum_signs (S.signs p c.left i) (S.signs q c.right i)

theorem Core.turn (c : S.Core p q) : S.Core p (-q) :=
  ⟨c.left, S.closed q c.right, c.opp, by rw [neg_neg]; exact c.ne⟩

theorem Core.zero (c : S.Core p q) : (S.zeros (p+q)).Nonempty := by
  by_contra h
  apply c.ne
  funext i
  by_contra ne
  refine h ⟨i, mem_zeros.mpr ?_⟩
  rw [Pi.add_apply, sign_neg_of_ne (S.signs p c.left i) (S.signs q c.right i) ne, neg_add_cancel]

theorem Core.nonzero (c : S.Core p q) : ((S.zeros (p+q))ᶜ).Nonempty := by
  by_contra h
  apply c.opp
  funext i
  by_contra ne
  refine h ⟨i, mem_compl.mpr fun z => ne ?_⟩
  have := mem_zeros.mp z
  rw [Pi.add_apply] at this
  rw [Pi.neg_apply]
  linarith

theorem Core.stable (c : S.Core p q) (i j : S.I) (h : ∀ f ∈ S.B, f j = -f i) :
    j ∈ S.zeros (p+q) ↔ i ∈ S.zeros (p+q) := by
  rw [mem_zeros, mem_zeros, Pi.add_apply, Pi.add_apply, h p c.left, h q c.right]
  constructor <;> intro e <;> linarith

/-- The rows with `s = 0`. -/
def Core.on (c : S.Core p q) : System := S.keep (S.zeros (p+q)) c.zero c.stable

/-- The other rows. -/
def Core.off (c : S.Core p q) : System := S.keep (S.zeros (p+q))ᶜ c.nonzero fun i j h => by
  rw [mem_compl, mem_compl, c.stable i j h]

theorem Core.on_card (c : S.Core p q) : Fintype.card c.on.I = #(S.zeros (p+q)) := Fintype.card_coe _

theorem Core.off_card (c : S.Core p q) : Fintype.card c.off.I = #(S.zeros (p+q))ᶜ := Fintype.card_coe _

theorem cap (S : System) : Fintype.card S.I ≤ 2^S.rank := by rw [S.card_a]; exact S.a_bound

theorem Core.on_cap (c : S.Core p q) : #(S.zeros (p+q)) ≤ 2^c.on.rank := by
  rw [← c.on_card]; exact c.on.cap

theorem Core.off_cap (c : S.Core p q) : #(S.zeros (p+q))ᶜ ≤ 2^c.off.rank := by
  rw [← c.off_card]; exact c.off.cap

theorem split_zeros (p q : S.I → ℝ) :
    #(S.zeros (p+q)) + #(S.zeros (p+q))ᶜ = Fintype.card S.I := card_add_card_compl _

theorem Core.sum_mem (c : S.Core p q) : p+q ∈ space S.B :=
  (space S.B).add_mem (Submodule.subset_span c.left) (Submodule.subset_span c.right)

theorem Core.sum_ne (c : S.Core p q) : p+q ≠ 0 := fun e => c.opp (eq_neg_of_add_eq_zero_left e)

/-- The columns in the span that vanish where `s = 0`. -/
def Core.kernel (_ : S.Core p q) := LinearMap.ker (projection (S.zeros (p+q)) S.B)

theorem Core.kernel_rank (c : S.Core p q) : c.on.rank + finrank ℝ c.kernel = S.rank :=
  rank_nullity _ _

def Core.sum (c : S.Core p q) : c.kernel :=
  ⟨⟨p+q, c.sum_mem⟩, by
    rw [kernel, LinearMap.mem_ker]
    funext i
    exact mem_zeros.mp i.property⟩

theorem Core.sum_nonzero (c : S.Core p q) : c.sum ≠ 0 := fun e =>
  c.sum_ne (congrArg (fun x : c.kernel => x.val.val) e)

theorem Core.drop (c : S.Core p q) : c.on.rank + 1 ≤ S.rank := by
  have : Nontrivial c.kernel := ⟨⟨c.sum, 0, c.sum_nonzero⟩⟩
  have := finrank_pos (R := ℝ) (M := c.kernel)
  have := c.kernel_rank
  omega

theorem Core.kernel_mem (c : S.Core p q) {w : S.I → ℝ} (hw : w ∈ space S.B)
    (h : ∀ i ∈ S.zeros (p+q), w i = 0) :
    (⟨w, hw⟩ : space S.B) ∈ c.kernel := by
  rw [kernel, LinearMap.mem_ker]
  funext i
  exact h i.val i.property

/-- If only one dimension is lost, a combination that vanishes where `s = 0` is a multiple of `s`. -/
theorem Core.multiple (c : S.Core p q) (rk : c.on.rank + 1 = S.rank) {w : S.I → ℝ}
    (hw : w ∈ space S.B) (h : ∀ i ∈ S.zeros (p+q), w i = 0) : ∃ x : ℝ, w = x • (p+q) := by
  have one : finrank ℝ c.kernel = 1 := by have := c.kernel_rank; omega
  obtain ⟨x, hx⟩ := (finrank_eq_one_iff_of_ne_zero' c.sum c.sum_nonzero).mp one ⟨_, c.kernel_mem hw h⟩
  exact ⟨x, (congrArg (fun x : c.kernel => x.val.val) hx).symm⟩

theorem mem_partners {s u : S.I → ℝ} : u ∈ S.partners s ↔ u ∈ S.B ∧ s - u ∈ S.B := mem_filter

theorem partner_half {s u : S.I → ℝ} (h : u ∈ S.partners s) {i : S.I}
    (hi : s i = 2 ∨ s i = -2) : u i = s i / 2 := by
  obtain ⟨h1, h2⟩ := mem_partners.mp h
  have a := S.signs u h1 i
  have b := S.signs _ h2 i
  rw [Pi.sub_apply] at b
  rcases hi with e | e <;> rw [e] at b ⊢ <;> rcases a with a | a <;> rcases b with b | b <;> linarith

theorem Core.out (c : S.Core p q) {i : S.I} (hi : i ∉ S.zeros (p+q)) : (p+q) i = 2 ∨ (p+q) i = -2 :=
  (c.cases i).resolve_left fun e => hi (mem_zeros.mpr e)

/-- Away from the partners, columns are determined where `s = 0`. -/
theorem Core.columns (c : S.Core p q) (rk : c.on.rank + 1 = S.rank) :
    2*S.b ≤ #(S.partners (p+q)) + 2*c.on.b := by
  rw [← S.card_b, ← c.on.card_b]
  have inj : #(S.B \ S.partners (p+q)) ≤ #c.on.B := by
    refine card_le_card_of_injOn (restrict (S.zeros (p+q))) (fun u hu => ?_) fun u hu v hv e => ?_
    · exact mem_coe.mpr (mem_image_of_mem _ (mem_sdiff.mp (mem_coe.mp hu)).1)
    · obtain ⟨hu, nu⟩ := mem_sdiff.mp (mem_coe.mp hu)
      obtain ⟨hv, nv⟩ := mem_sdiff.mp (mem_coe.mp hv)
      obtain ⟨x, hx⟩ := c.multiple rk (w := u-v)
        ((space S.B).sub_mem (Submodule.subset_span hu) (Submodule.subset_span hv))
        fun i hi => sub_eq_zero.mpr (congrFun e ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := c.nonzero
      have at_i := congrFun hx i
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at at_i
      have cases : x = 0 ∨ x = 1 ∨ x = -1 := by
        rcases c.out (mem_compl.mp hi) with z | z <;> rw [z] at at_i <;>
          rcases S.signs u hu i with a | a <;> rcases S.signs v hv i with b | b <;>
          rw [a, b] at at_i
        · left; linarith
        · right; left; linarith
        · right; right; linarith
        · left; linarith
        · left; linarith
        · right; right; linarith
        · right; left; linarith
        · left; linarith
      rcases cases with rfl | rfl | rfl
      · rwa [zero_smul, sub_eq_zero] at hx
      · refine (nu (mem_partners.mpr ⟨hu, ?_⟩)).elim
        rw [one_smul] at hx
        rw [← hx, show u - v - u = -v by abel]
        exact S.closed v hv
      · refine (nv (mem_partners.mpr ⟨hv, ?_⟩)).elim
        rw [show p+q-v = -u by
          have : p+q = v-u := by rw [← neg_sub u v, hx, neg_smul, one_smul, neg_neg]
          rw [this]; abel]
        exact S.closed u hu
  have := card_sdiff_add_card_eq_card (show S.partners (p+q) ⊆ S.B from filter_subset _ _)
  omega

/-- Many partners make the other rows thin. -/
theorem Core.thin (c : S.Core p q) {k : ℕ} (hk : 2^k < #(S.partners (p+q))) :
    2^(k+1) * #(S.zeros (p+q))ᶜ ≤ 2^S.rank := by
  let z := S.zeros (p+q)
  let R := project z (S.partners (p+q))
  let K := LinearMap.ker (projection zᶜ S.B)
  have inj : #R = #(S.partners (p+q)) := by
    refine card_image_of_injOn fun u hu v hv e => ?_
    funext i
    by_cases hi : i ∈ z
    · exact congrFun e ⟨i, hi⟩
    · rw [partner_half (mem_coe.mp hu) (c.out hi), partner_half (mem_coe.mp hv) (c.out hi)]
  have bound : #R ≤ 2^dim R := col_bound (signs_project z fun u hu => S.signs u (mem_partners.mp hu).1)
  have low : k+1 ≤ dim R := by
    by_contra no
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show dim R ≤ k by omega)
    omega
  have le : dim R ≤ finrank ℝ K := by
    let φ : space S.B →ₗ[ℝ] (z → ℝ) := (restrict z).domRestrict (space S.B)
    have sub : space R ≤ K.map φ := by
      refine Submodule.span_le.mpr fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      have mem : u - (1/2 : ℝ) • (p+q) ∈ space S.B := (space S.B).sub_mem
        (Submodule.subset_span (mem_partners.mp hu).1) ((space S.B).smul_mem _ c.sum_mem)
      refine ⟨⟨_, mem⟩, LinearMap.mem_ker.mpr ?_, ?_⟩
      · funext i
        change u i.val - (1/2 : ℝ) * (p+q) i.val = 0
        rw [partner_half hu (c.out (mem_compl.mp i.property))]
        ring
      · funext i
        change u i.val - (1/2 : ℝ) * (p+q) i.val = u i.val
        rw [mem_zeros.mp i.property]
        ring
    exact (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le φ K)
  have rk : c.off.rank + finrank ℝ K = S.rank := rank_nullity _ _
  calc 2^(k+1) * #(S.zeros (p+q))ᶜ ≤ 2^(k+1) * 2^c.off.rank := Nat.mul_le_mul_left _ c.off_cap
    _ = 2^(k+1+c.off.rank) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A dense half forces the largest possible number of partners. -/
theorem Core.star (c : S.Core p q) (many : S.rank + 5 ≤ S.b)
    (large : 15*2^S.rank ≤ 32*Fintype.card S.I)
    (half : 2*Fintype.card S.I ≤ 3*#(S.zeros (p+q))) :
    2*(S.b - S.rank + 1) ≤ #(S.partners (p+q)) := by
  have drop := c.drop
  have cap := c.on_cap
  have rk : c.on.rank + 1 = S.rank := by
    by_contra ne
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show c.on.rank + 2 ≤ S.rank by omega)
    have pos : 0 < 2^S.rank := by positivity
    rw [pow_add] at this
    omega
  have cols := c.columns rk
  have split := split_zeros p q
  have env := c.on.envelope c.on.rank le_rfl
  unfold Envelope at env
  have card : #(S.zeros (p+q)) = 2*c.on.a := by rw [← c.on_card, c.on.card_a]
  have small : ∀ l w, w * 2^c.on.rank ≤ 16 * #(S.zeros (p+q)) → 8 < (w-8)*2^(l+1) → 8 < w →
      c.on.b ≤ c.on.rank + l := by
    intro l w dense h hw
    by_contra no
    have p1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show c.on.rank + (l+1) ≤ c.on.b by omega)
    obtain ⟨v, rfl⟩ : ∃ v, w = v+8 := ⟨w-8, by omega⟩
    rw [Nat.add_sub_cancel] at h
    rw [pow_add] at p1
    have pos : 0 < 2^c.on.rank := by positivity
    rw [card] at dense
    set P := 2^c.on.rank
    set Q := 2^c.on.b
    -- (v+8) P Q ≤ 32 a Q ≤ 8 P (Q + P)
    have e1 : (v+8)*P*Q ≤ 8*(P*Q + P*P) := by
      calc (v+8)*P*Q ≤ 16*(2*c.on.a)*Q := Nat.mul_le_mul_right _ dense
        _ = 8*(4*c.on.a*Q) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ env
    have e2 : v*Q ≤ 8*P := by
      apply Nat.le_of_mul_le_mul_left _ pos
      nlinarith only [e1]
    have e3 : v*(P*2^(l+1)) ≤ 8*P := (Nat.mul_le_mul_left v p1).trans e2
    have e4 : v*2^(l+1) ≤ 8 := by
      apply Nat.le_of_mul_le_mul_left _ pos
      nlinarith only [e3]
    omega
  have two : 2^S.rank = 2*2^c.on.rank := by rw [← rk, pow_succ]; ring
  have b2 := small 2 10 (by omega) (by norm_num) (by norm_num)
  have t2 := c.thin (k := 2) (by norm_num; omega)
  norm_num at t2
  have b1 := small 1 11 (by omega) (by norm_num) (by norm_num)
  have t3 := c.thin (k := 3) (by norm_num; omega)
  norm_num at t3
  have dense : c.on.Dense := by
    unfold Dense
    have pos : 0 < 2^c.on.rank := by positivity
    rw [c.on_card]
    omega
  have := c.on.dense_size dense
  omega

end System
end SignProjection
