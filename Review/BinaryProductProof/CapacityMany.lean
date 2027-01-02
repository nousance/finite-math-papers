module

public import Review.BinaryProductProof.CapacityRelation

@[expose] public section

/-! # Five extra columns on many rows force a common sum

If two dimensions are lost on the denser half, that half has no extra columns at all. Then at least
seven columns repeat another one there. Their differences lie in a plane and take at most four
values up to sign, so two of them agree and give a relation. -/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

namespace System
variable {S : System} {p q u v : S.I → ℝ}

/-- Two coordinates determine the members of a plane of functions, and the first can be prescribed. -/
theorem _root_.SignProjection.second_point {I : Type} [Fintype I] {K : Submodule ℝ (I → ℝ)}
    (two : finrank ℝ K = 2) {s : I → ℝ} (hs : s ∈ K) {i : I} (hi : s i ≠ 0) :
    ∃ j, ∀ w ∈ K, w i = 0 → w j = 0 → w = 0 := by
  let H : Submodule ℝ (I → ℝ) := K ⊓ LinearMap.ker (restrict {i})
  have memH : ∀ {w}, w ∈ K → w i = 0 → w ∈ H := fun hw h => ⟨hw, LinearMap.mem_ker.mpr (funext fun k => by
    have : k.val = i := mem_singleton.mp k.property
    exact (congrArg _ this).trans h)⟩
  have lt : finrank ℝ H < finrank ℝ K := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => hi ?_)
    have : s ∈ H := by rw [h]; exact hs
    exact congrFun (LinearMap.mem_ker.mp this.2) ⟨i, mem_singleton_self i⟩
  by_cases h : ∃ v ∈ H, v ≠ 0
  · obtain ⟨v, hv, nz⟩ := h
    have : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    obtain ⟨j, hj⟩ := this
    have nz' : (⟨v, hv⟩ : H) ≠ 0 := fun e => nz (congrArg Subtype.val e)
    have : Nontrivial H := ⟨⟨_, _, nz'⟩⟩
    have pos := finrank_pos (R := ℝ) (M := H)
    have one : finrank ℝ H = 1 := by omega
    refine ⟨j, fun w hw h1 h2 => ?_⟩
    obtain ⟨x, hx⟩ := (finrank_eq_one_iff_of_ne_zero' _ nz').mp one ⟨w, memH hw h1⟩
    have hx : x • v = w := congrArg Subtype.val hx
    have := congrFun hx j
    rw [Pi.smul_apply, smul_eq_mul, h2] at this
    rw [← hx, (mul_eq_zero.mp this).resolve_right hj, zero_smul]
  · push Not at h
    exact ⟨i, fun w hw h1 _ => h w (memH hw h1)⟩

/-- Two rows determine the combinations that vanish where `s = 0`. -/
theorem Core.second_row (c : S.Core p q) (rk : c.on.rank + 2 = S.rank) {i : S.I}
    (hi : (p+q) i ≠ 0) : ∃ j, ∀ w ∈ space S.B, (∀ k ∈ S.zeros (p+q), w k = 0) → w i = 0 → w j = 0 → w = 0 := by
  have two : finrank ℝ (c.kernel.map (space S.B).subtype) = 2 := by
    rw [Submodule.finrank_map_subtype_eq]
    have := c.kernel_rank
    omega
  obtain ⟨j, hj⟩ := second_point two (Submodule.mem_map_of_mem c.sum.property) hi
  exact ⟨j, fun w hw h0 => hj w (Submodule.mem_map_of_mem (c.kernel_mem hw h0))⟩

theorem square_cases {x y : ℝ} (hx : x = 0 ∨ x = 2 ∨ x = -2) (hy : y = 0 ∨ y = 2 ∨ y = -2)
    (ne : ¬ (x = 0 ∧ y = 0)) :
    (x*x, x*y, y*y) ∈ ({(0, 0, 4), (4, 0, 0), (4, 4, 4), (4, -4, 4)} : Finset (ℝ × ℝ × ℝ)) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (ne ⟨rfl, rfl⟩).elim | norm_num

theorem square_eq {x y x' y' : ℝ} (h1 : x*x = x'*x') (h2 : x*y = x'*y') (h3 : y*y = y'*y') :
    (x = x' ∧ y = y') ∨ (x = -x' ∧ y = -y') := by
  rcases mul_self_eq_mul_self_iff.mp h1 with rfl | rfl
  · by_cases z : x = 0
    · subst z
      rcases mul_self_eq_mul_self_iff.mp h3 with e | e
      · exact Or.inl ⟨rfl, e⟩
      · exact Or.inr ⟨neg_zero.symm, e⟩
    · exact Or.inl ⟨rfl, mul_left_cancel₀ z h2⟩
  · by_cases z : x' = 0
    · subst z
      rcases mul_self_eq_mul_self_iff.mp h3 with e | e
      · exact Or.inl ⟨neg_zero, e⟩
      · exact Or.inr ⟨rfl, e⟩
    · exact Or.inr ⟨rfl, mul_left_cancel₀ z (by linarith)⟩

theorem sub_signs {x y : ℝ} (hx : IsSign x) (hy : IsSign y) : x-y = 0 ∨ x-y = 2 ∨ x-y = -2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem Core.lost_two (c : S.Core p q) (rk : c.on.rank + 2 = S.rank) (dense : c.on.Dense)
    (many : S.rank + 5 ≤ S.b) (free : S.Free) : False := by
  obtain ⟨j₀, hj₀⟩ := c.zero
  obtain ⟨i, hi⟩ := c.nonzero
  have hi : (p+q) i ≠ 0 := fun e => mem_compl.mp hi (mem_zeros.mpr e)
  obtain ⟨j, hj⟩ := c.second_row rk hi
  let z := S.zeros (p+q)
  let Plus := S.B.filter fun f => f j₀ = 1
  let R := Plus.image (restrict z)
  have size : S.b ≤ #Plus := by
    have sub : S.B ⊆ Plus ∪ Plus.image Neg.neg := by
      intro f hf
      rcases S.signs f hf j₀ with e | e
      · exact mem_union_left _ (mem_filter.mpr ⟨hf, e⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨-f, mem_filter.mpr ⟨S.closed f hf, by
          rw [Pi.neg_apply, e, neg_neg]⟩, neg_neg f⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_image_of_injective _ neg_injective, S.card_b] at this
    omega
  have small : #R ≤ c.on.rank := by
    rw [← c.on.dense_size dense]
    have disj : Disjoint R (R.image Neg.neg) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
      obtain ⟨y, hy, e⟩ := mem_image.mp hy
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
      have := congrFun e ⟨j₀, hj₀⟩
      change -(g j₀) = f j₀ at this
      rw [(mem_filter.mp hf).2, (mem_filter.mp hg).2] at this
      norm_num at this
    have sub : R ∪ R.image Neg.neg ⊆ c.on.B := by
      refine union_subset (image_subset_image (filter_subset _ _)) fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact c.on.closed y (image_subset_image (filter_subset _ _) hy)
    have := card_le_card sub
    rw [card_union_of_disjoint disj, card_image_of_injective _ neg_injective] at this
    have := this.trans_eq c.on.card_b
    omega
  have pick : ∀ x ∈ R, ∃ f ∈ Plus, restrict z f = x := fun x hx => by
    obtain ⟨f, hf, e⟩ := mem_image.mp hx; exact ⟨f, hf, e⟩
  choose! rep hrep erep using pick
  have inR : ∀ {f}, f ∈ Plus → restrict z f ∈ R := fun hf => mem_image_of_mem _ hf
  let T := Plus.filter fun f => rep (restrict z f) ≠ f
  have seven : 7 ≤ #T := by
    have h : #(Plus.filter fun f => ¬ rep (restrict z f) ≠ f) ≤ #R := by
      refine card_le_card_of_injOn (restrict z) (fun f hf => ?_) fun f hf g hg e => ?_
      · exact mem_coe.mpr (inR (mem_filter.mp (mem_coe.mp hf)).1)
      · have a := not_not.mp (mem_filter.mp (mem_coe.mp hf)).2
        have b := not_not.mp (mem_filter.mp (mem_coe.mp hg)).2
        rw [← a, ← b, e]
    have := card_filter_add_card_filter_not (s := Plus) fun f => rep (restrict z f) ≠ f
    change #T + _ = _ at this
    omega
  let D : (S.I → ℝ) → S.I → ℝ := fun f => f - rep (restrict z f)
  have facts : ∀ f ∈ T, f ∈ S.B ∧ rep (restrict z f) ∈ S.B ∧ f j₀ = 1 ∧ rep (restrict z f) j₀ = 1 ∧
      restrict z (rep (restrict z f)) = restrict z f ∧ rep (restrict z f) ≠ f := by
    intro f hf
    obtain ⟨hf, ne⟩ := mem_filter.mp hf
    have h := mem_filter.mp (hrep _ (inR hf))
    exact ⟨(mem_filter.mp hf).1, h.1, (mem_filter.mp hf).2, h.2, erep _ (inR hf), ne⟩
  have inside : ∀ f ∈ T, D f ∈ space S.B ∧ ∀ k ∈ z, D f k = 0 := by
    intro f hf
    obtain ⟨h1, h2, -, -, h5, -⟩ := facts f hf
    refine ⟨(space S.B).sub_mem (Submodule.subset_span h1) (Submodule.subset_span h2), fun k hk => ?_⟩
    have := congrFun h5 ⟨k, hk⟩
    change rep (restrict z f) k = f k at this
    change f k - rep (restrict z f) k = 0
    rw [this, sub_self]
  have maps : ∀ f ∈ T, (D f i * D f i, D f i * D f j, D f j * D f j) ∈
      ({(0, 0, 4), (4, 0, 0), (4, 4, 4), (4, -4, 4)} : Finset (ℝ × ℝ × ℝ)) := by
    intro f hf
    obtain ⟨h1, h2, -, -, -, ne⟩ := facts f hf
    refine square_cases (sub_signs (S.signs f h1 i) (S.signs _ h2 i))
      (sub_signs (S.signs f h1 j) (S.signs _ h2 j)) fun h => ne ?_
    exact (sub_eq_zero.mp (hj _ (inside f hf).1 (inside f hf).2 h.1 h.2)).symm
  obtain ⟨f, hf, g, hg, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (lt_of_le_of_lt card_le_four (by omega)) maps
  simp only [Prod.mk.injEq] at same
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts f hf
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := facts g hg
  have rep_of : ∀ {a b}, a = rep (restrict z b) → restrict z (rep (restrict z b)) = restrict z b →
      rep (restrict z a) = a := by
    intro a b e h
    have : restrict z a = restrict z b := by rw [e, h]
    rw [this, ← e]
  rcases square_eq same.1 same.2.1 same.2.2 with ⟨a, b⟩ | ⟨a, b⟩
  · have e : D f - D g = 0 := hj _ ((space S.B).sub_mem (inside f hf).1 (inside g hg).1)
      (fun k hk => by rw [Pi.sub_apply, (inside f hf).2 k hk, (inside g hg).2 k hk, sub_zero])
      (by rw [Pi.sub_apply, a, sub_self]) (by rw [Pi.sub_apply, b, sub_self])
    have e : f + rep (restrict z g) = g + rep (restrict z f) := by
      have : (f - rep (restrict z f)) - (g - rep (restrict z g)) = 0 := e
      rw [sub_eq_zero, sub_eq_sub_iff_add_eq_add] at this
      exact this
    have core : S.Core f (rep (restrict z g)) := ⟨f1, g2, fun h => f6 (rep_of h g5), fun h => by
      have := congrFun h j₀
      rw [Pi.neg_apply, f3, g4] at this
      norm_num at this⟩
    rcases free _ _ _ _ core g1 f2 e with h | h
    · exact ne h.symm
    · exact g6 h.symm
  · have e : D f + D g = 0 := hj _ ((space S.B).add_mem (inside f hf).1 (inside g hg).1)
      (fun k hk => by rw [Pi.add_apply, (inside f hf).2 k hk, (inside g hg).2 k hk, add_zero])
      (by rw [Pi.add_apply, a, neg_add_cancel]) (by rw [Pi.add_apply, b, neg_add_cancel])
    have e : f + g = rep (restrict z f) + rep (restrict z g) := by
      have : (f - rep (restrict z f)) + (g - rep (restrict z g)) = 0 := e
      rw [show (f - rep (restrict z f)) + (g - rep (restrict z g)) =
        (f + g) - (rep (restrict z f) + rep (restrict z g)) by abel, sub_eq_zero] at this
      exact this
    have core : S.Core f g := ⟨f1, g1, ne, fun h => by
      have := congrFun h j₀
      rw [Pi.neg_apply, f3, g3] at this
      norm_num at this⟩
    rcases free _ _ _ _ core f2 g2 e with h | h
    · exact f6 h
    · exact g6 (rep_of h.symm f5)

theorem exists_core (S : System) (h : 1 < S.b) : ∃ p q, S.Core p q := by
  obtain ⟨p, hp⟩ := S.has
  have small : #({p, -p} : Finset (S.I → ℝ)) ≤ 2 := card_le_two
  obtain ⟨q, hq, no⟩ := exists_mem_notMem_of_card_lt_card (s := {p, -p}) (t := S.B)
    (by rw [S.card_b]; omega)
  simp only [mem_insert, mem_singleton, not_or] at no
  exact ⟨p, q, hp, hq, fun e => no.1 e.symm, fun e => no.2 (by rw [e, neg_neg])⟩

/-- With five extra columns and at least `15/32` of the rows, `t+1` pairs have the same sum. -/
theorem common_sum (S : System) (many : S.rank + 5 ≤ S.b) (large : 15*2^S.rank ≤ 32*Fintype.card S.I) :
    ∃ p q, S.Core p q ∧ 2*(S.b - S.rank + 1) ≤ #(S.partners (p+q)) := by
  induction h : S.rank using Nat.strong_induction_on generalizing S with
  | _ r ih =>
    subst h
    by_cases free : S.Free
    · exfalso
      obtain ⟨p, q, c, half⟩ : ∃ p q, S.Core p q ∧ Fintype.card S.I ≤ 2*#(S.zeros (p+q)) := by
        obtain ⟨p, q, c⟩ := S.exists_core (by omega)
        by_cases h : Fintype.card S.I ≤ 2*#(S.zeros (p+q))
        · exact ⟨p, q, c, h⟩
        · refine ⟨p, -q, c.turn, ?_⟩
          have e : S.zeros (p+-q) = (S.zeros (p+q))ᶜ := by
            ext i
            rw [mem_compl, mem_zeros, mem_zeros, Pi.add_apply, Pi.add_apply, Pi.neg_apply]
            rcases S.signs p c.left i with a | a <;> rcases S.signs q c.right i with b | b <;>
              rw [a, b] <;> norm_num
          have := split_zeros (S := S) p q
          rw [e]
          omega
      have drop := c.drop
      have cap := c.on_cap
      have pos : 0 < 2^S.rank := by positivity
      have card := c.on_card
      rcases (show c.on.rank + 1 = S.rank ∨ c.on.rank + 2 = S.rank ∨ c.on.rank + 3 ≤ S.rank by omega)
        with rk | rk | rk
      · have two : 2^S.rank = 2*2^c.on.rank := by rw [← rk, pow_succ]; ring
        have few : #(S.partners (p+q)) ≤ 2 := by
          refine (card_le_card (t := {p, q}) fun u hu => ?_).trans card_le_two
          obtain ⟨h1, h2⟩ := mem_partners.mp hu
          rcases free p q u _ c h1 h2 (add_sub_cancel u _).symm with rfl | rfl <;> simp
        have cols := c.columns rk
        obtain ⟨x, y, d, h⟩ := ih c.on.rank (by omega) c.on (by omega) (by rw [card]; omega) rfl
        exact c.lift_star rk free d (by omega)
      · have two : 2^S.rank = 4*2^c.on.rank := by rw [← rk, pow_add]; ring
        exact c.lost_two rk (by unfold Dense; rw [card]; omega) many free
      · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) rk
        rw [pow_add] at this
        omega
    · unfold Free at free
      push Not at free
      obtain ⟨p, q, u, v, c, hu, hv, e, np, nq⟩ := free
      exact c.relation hu hv e np nq many large

end System
end SignProjection
