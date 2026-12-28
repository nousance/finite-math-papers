module

public import Review.BinaryProductProof.Complement
public import Review.BinaryProductProof.SignCube

@[expose] public section

/-!
# The shared difference and the remaining coordinates

The two lifts of a paired restriction have a half-sum extending it by
zero, without any rank assumption. If the agreement rows have codimension
one, all half-differences are proportional to the same column `z`.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

lemma IsSign.neg {x : ℝ} (e : IsSign x) : IsSign (-x) := by
  rcases e with rfl|rfl <;> simp [IsSign]

lemma IsSign.ne_neg {x : ℝ} (e : IsSign x) : x ≠ -x :=
  fun h => sign_ne_zero e (by linarith)

lemma IsSign.eq_or_neg {x y : ℝ} (e : IsSign x) (f : IsSign y) :
    x = y ∨ x = -y := (eq_or_ne x y).imp_right (sign_neg_of_ne e f)

variable {I : Type} [Fintype I]

def pad (s : Finset I) : (s → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun v j := if h : j ∈ s then v ⟨j,h⟩ else 0
  map_add' v w := by
    funext j
    by_cases h : j ∈ s <;> simp [h]
  map_smul' a v := by
    funext j
    by_cases h : j ∈ s <;> simp [h]

omit [Fintype I] in
lemma pad_at {s : Finset I} (v : s → ℝ) {j : I} (hj : j ∈ s) :
    pad s v j = v ⟨j,hj⟩ := dite_eq_left hj

omit [Fintype I] in
lemma pad_off {s : Finset I} (v : s → ℝ) {j : I} (hj : j ∉ s) :
    pad s v j = 0 := dite_eq_right hj

omit [Fintype I] in
lemma restrict_pad (s : Finset I) (v : s → ℝ) :
    restrict s (pad s v) = v := funext fun i => pad_at v i.property

namespace Cut

variable (D : Cut)

theorem paired_pad {y : ↥(D.sᶜ : Finset D.S.I) → ℝ} (hy : y ∈ D.X) :
    pad D.sᶜ y ∈ space D.S.B := by
  obtain ⟨f,hf,g,hg,fe,ge,ne⟩ := (mem_both D.S.signs y).mp hy
  have eq : pad D.sᶜ y = (1/2 : ℝ) • (f+g) := by
    funext j
    by_cases hj : j ∈ D.sᶜ
    · have e₁ : f j = y ⟨j,hj⟩ := congrFun fe ⟨j,hj⟩
      have e₂ : g j = y ⟨j,hj⟩ := congrFun ge ⟨j,hj⟩
      rw [pad_at _ hj, Pi.smul_apply, smul_eq_mul, Pi.add_apply, e₁, e₂]
      ring
    · have jmem : j ∈ D.s := by simpa using hj
      have e := D.minimal.flip D.S.signs hf hg (fun h => ne (congrFun h D.i))
        (fe.trans ge.symm) j jmem
      rw [pad_off _ hj, Pi.smul_apply, smul_eq_mul, Pi.add_apply, e]
      ring
  rw [eq]
  exact (space D.S.B).smul_mem _ ((space D.S.B).add_mem
    (Submodule.subset_span hf) (Submodule.subset_span hg))

theorem pad_span {v : ↥(D.sᶜ : Finset D.S.I) → ℝ} (hv : v ∈ space D.X) :
    pad D.sᶜ v ∈ space D.S.B := by
  have le : space D.X ≤ (space D.S.B).comap (pad D.sᶜ) :=
    Submodule.span_le.mpr fun _ hy => D.paired_pad hy
  exact le hv

theorem contrast_exists :
    ∃ z ∈ space D.S.B, restrict D.sᶜ z = 0 ∧ ∀ j ∈ D.s, IsSign (z j) := by
  obtain ⟨f,hf,g,hg,ne,eq⟩ := D.minimal.attained
  have same : restrict D.sᶜ f = restrict D.sᶜ g := by
    funext j
    change f j.val = g j.val
    by_contra no
    have mem := (mem_disagreements j.val f g).mpr no
    rw [← eq] at mem
    exact mem_compl.mp j.property mem
  refine ⟨(1/2 : ℝ) • (f-g), (space D.S.B).smul_mem _
    ((space D.S.B).sub_mem (Submodule.subset_span hf) (Submodule.subset_span hg)), ?_, ?_⟩
  · rw [map_smul, map_sub, same, sub_self, smul_zero]
  · intro j hj
    have flip := D.minimal.flip D.S.signs hf hg ne same j hj
    rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, flip, show
      (1/2 : ℝ)*(-g j - g j) = -g j by ring]
    exact (D.S.signs g hg j).neg

/-- A frame is needed only when the agreement rows lose one rank. -/
structure Frame (D : Cut) where
  full : D.agree.rank + 1 = D.S.rank
  saturated : D.S.Saturated
  z : D.S.I → ℝ
  mem : z ∈ space D.S.B
  zero : restrict D.sᶜ z = 0
  sign : ∀ j ∈ D.s, IsSign (z j)
  E : Complement D.X (project D.sᶜ D.S.B)
  lift : E.U → D.S.I → ℝ
  has : ∀ u, lift u ∈ D.S.B
  section_eq : ∀ u, restrict D.sᶜ (lift u) = u.val

theorem frame_exists (full : D.agree.rank + 1 = D.S.rank) (sat : D.S.Saturated) :
    Nonempty (Frame D) := by
  obtain ⟨z,hm,hz,hs⟩ := D.contrast_exists
  obtain ⟨E⟩ := complete D.X_subset
  choose f hf he using fun u : E.U => mem_image.mp (E.sub u.property)
  exact ⟨⟨full,sat,z,hm,hz,hs,E,f,hf,he⟩⟩

namespace Frame
variable {D} (F : Frame D)

lemma z_off {i : D.S.I} (hi : i ∈ D.sᶜ) : F.z i = 0 :=
  congrFun F.zero ⟨i,hi⟩

/-- All lifts on the hyperplane differ by a scalar multiple of z. -/
lemma multiple {f : D.S.I → ℝ} (hf : f ∈ space D.S.B)
    (he : restrict D.sᶜ f = 0) : ∃ t : ℝ, f = t • F.z := by
  let K := LinearMap.ker (projection D.sᶜ D.S.B)
  let v : K := ⟨⟨F.z,F.mem⟩, LinearMap.mem_ker.mpr F.zero⟩
  let u : K := ⟨⟨f,hf⟩, LinearMap.mem_ker.mpr he⟩
  have nz : v ≠ 0 := by
    intro e
    exact sign_ne_zero (F.sign D.i D.hi) (congrArg (fun x : K => x.val.val D.i) e)
  have hn : finrank ℝ K = 1 := by
    have h : D.agree.rank + finrank ℝ K = D.S.rank := rank_nullity _ _
    have := F.full
    omega
  have eq := (finrank_eq_one_iff_of_ne_zero v nz).mp hn
  have mem : u ∈ Submodule.span ℝ {v} := by rw [eq]; exact Submodule.mem_top
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp mem
  exact ⟨c,congrArg (fun x : K => x.val.val) e.symm⟩

/-- A single column cannot be constant relative to z on the changed set. -/
lemma single_varies {f : D.S.I → ℝ} (hf : f ∈ D.S.B)
    (single : restrict D.sᶜ f ∉ D.X) (c : ℝ) :
    ¬ ∀ j ∈ D.s, f j = c * F.z j := by
  intro const
  let g := f - (2*c) • F.z
  have on : ∀ j ∈ D.s, g j = -f j := by
    intro j hj
    change f j - 2*c*F.z j = -f j
    rw [const j hj]
    ring
  have off : restrict D.sᶜ g = restrict D.sᶜ f := by
    unfold g
    rw [map_sub, map_smul, F.zero, smul_zero, sub_zero]
  have hg : g ∈ D.S.B := by
    apply F.saturated
    · exact (space D.S.B).sub_mem (Submodule.subset_span hf) ((space D.S.B).smul_mem _ F.mem)
    intro j
    by_cases hj : j ∈ D.s
    · rw [on j hj]; exact (D.S.signs _ hf j).neg
    · have e : g j = f j := congrFun off ⟨j,mem_compl.mpr hj⟩
      rw [e]; exact D.S.signs _ hf j
  apply single
  apply (mem_both D.S.signs _).mpr
  exact ⟨f,hf,g,hg,rfl,off,by rw [on _ D.hi]; exact (D.S.signs _ hf _).ne_neg⟩

lemma with_contrast {v : ↥(D.sᶜ : Finset D.S.I) → ℝ} (hv : v ∈ D.X) :
    pad D.sᶜ v + F.z ∈ D.S.B := by
  apply F.saturated _ ((space D.S.B).add_mem (D.paired_pad hv) F.mem)
  intro i
  by_cases hi : i ∈ D.sᶜ
  · rw [Pi.add_apply, pad_at _ hi, F.z_off hi, add_zero]
    exact D.X_signs v hv _
  · rw [Pi.add_apply, pad_off _ hi, zero_add]
    exact F.sign i (by simpa using hi)

def w := #F.E.U

lemma rank_eq : D.p + F.w = D.agree.rank := by
  rw [Nat.add_comm]; exact F.E.size

lemma count : #(D.X ∪ (F.E.U ∪ F.E.U.image Neg.neg)) = 2 * D.x + 2 * F.w := by
  rw [F.E.many D.X_closed, D.x_count]
  rfl

lemma enough : F.w ≤ D.y := by
  have le := card_le_card (F.E.within D.X_subset (closed_project D.sᶜ D.S.closed))
  rw [F.count, D.c_count, D.c_eq] at le
  omega


/-- The vector of remaining coordinates on any row. -/
def bits (i : D.S.I) : F.E.U → ℝ := fun u => F.lift u i

lemma bits_mem (i : D.S.I) : F.bits i ∈ cube F.E.U :=
  mem_cube.mpr fun u => D.S.signs _ (F.has u) i

lemma bits_off (i : ↥(D.sᶜ : Finset D.S.I)) :
    F.bits i.val = rowEval F.E.U i := by
  funext u
  exact congrFun (F.section_eq u) i

lemma linear_bits (L : (F.E.U → ℝ) →ₗ[ℝ] ℝ) :
    (fun i => L (F.bits i)) ∈ space D.S.B := by
  have e : (fun i => L (F.bits i)) =
      ∑ u : F.E.U, L (Pi.single u 1) • F.lift u := by
    funext j
    have eq : F.bits j = ∑ u : F.E.U, F.bits j u • Pi.single u (1 : ℝ) := by
      funext u
      simp [Pi.single_apply]
    rw [eq, map_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro u _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun u _ => (space D.S.B).smul_mem _ (Submodule.subset_span (F.has u))

lemma decompose {f : D.S.I → ℝ} (hf : f ∈ D.S.B) :
    ∃ L : (F.E.U → ℝ) →ₗ[ℝ] ℝ, ∃ g ∈ space D.X, ∃ t : ℝ,
      ∀ j, f j = L (F.bits j) + pad D.sᶜ g j + t * F.z j := by
  obtain ⟨L,g,hg,eq⟩ := F.E.represent (mem_image_of_mem (restrict D.sᶜ) hf)
  let v := f - ((fun j => L (F.bits j)) + pad D.sᶜ g)
  have mem : v ∈ space D.S.B := (space D.S.B).sub_mem (Submodule.subset_span hf)
    ((space D.S.B).add_mem (F.linear_bits L) (D.pad_span hg))
  have zero : restrict D.sᶜ v = 0 := by
    funext j
    change f j.val - (L (F.bits j.val) + pad D.sᶜ g j.val) = 0
    rw [F.bits_off j, pad_at _ j.property]
    exact sub_eq_zero.mpr (eq j)
  obtain ⟨t,ht⟩ := F.multiple mem zero
  refine ⟨L,g,hg,t,fun j => ?_⟩
  have e : f j - (L (F.bits j) + pad D.sᶜ g j) = t * F.z j := congrFun ht j
  linarith

lemma single_parts {f : D.S.I → ℝ} (hf : f ∈ D.S.B) (single : restrict D.sᶜ f ∉ D.X) :
    ∃ L : (F.E.U → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∃ g ∈ space D.X, ∃ t : ℝ,
      (∀ i : ↥(D.sᶜ : Finset D.S.I), f i.val = L (F.bits i.val) + g i) ∧
      (∀ j ∈ D.s, f j = L (F.bits j) + t * F.z j) := by
  obtain ⟨L,g,hg,t,eq⟩ := F.decompose hf
  have on : ∀ j ∈ D.s, f j = L (F.bits j) + t * F.z j := by
    intro j hj
    rw [eq, pad_off _ (show j ∉ D.sᶜ by simpa), add_zero]
  have nz : L ≠ 0 := by
    intro e
    exact F.single_varies hf single t (fun j hj => by rw [on j hj,e]; simp)
  refine ⟨L,nz,g,hg,t,?_,on⟩
  intro j
  rw [eq, pad_at _ j.property, F.z_off j.property, mul_zero, add_zero]

lemma second_cap : D.a₁ ≤ 2 ^ F.w := by
  have le : D.p + D.change.rank ≤ D.S.rank := D.minimal.both_rank D.S.signs D.i
  have h := D.change.a_bound
  have rk := F.rank_eq
  have full := F.full
  have upper := h.trans (Nat.pow_le_pow_right (by decide) (show D.change.rank ≤ F.w + 1 by omega))
  rw [pow_succ] at upper
  change D.change.a ≤ _
  omega

lemma same_in_span {i j : ↥(D.sᶜ : Finset D.S.I)}
    (e : rowEval D.X i = rowEval D.X j)
    {g : ↥(D.sᶜ : Finset D.S.I) → ℝ} (hg : g ∈ space D.X) : g i = g j := by
  change g ∈ Submodule.span ℝ (D.X : Set _) at hg
  induction hg using Submodule.span_induction with
  | mem f hf => exact congrFun e ⟨f,hf⟩
  | zero => rfl
  | add f g _ _ a b => simp only [Pi.add_apply,a,b]
  | smul c f _ a => simp only [Pi.smul_apply,a]

def record (i : ↥(D.sᶜ : Finset D.S.I)) := (rowEval D.X i, F.bits i.val)

lemma record_inj : Function.Injective F.record := by
  intro i j e
  have same : rowEval D.X i = rowEval D.X j := congrArg Prod.fst e
  have eq : F.bits i.val = F.bits j.val := congrArg Prod.snd e
  apply Subtype.ext
  apply D.S.sep
  intro f hf
  obtain ⟨L,g,hg,t,h⟩ := F.decompose hf
  rw [h, h j.val, F.z_off i.property, F.z_off j.property, pad_at _ i.property,
    pad_at _ j.property, eq, same_in_span same hg]

def possible := rows D.X ×ˢ cube F.E.U

lemma record_mem (i : ↥(D.sᶜ : Finset D.S.I)) : F.record i ∈ F.possible :=
  mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i), F.bits_mem i.val⟩

lemma possible_size : #F.possible = 2 * D.M * 2 ^ F.w := by
  unfold possible w
  rw [card_product, D.M_count, card_cube, Fintype.card_coe]

lemma first_cap : D.a₀ ≤ D.M * 2 ^ F.w := by
  have h := card_le_card_of_injOn F.record
    (s := univ) (t := F.possible) (fun i _ => F.record_mem i) F.record_inj.injOn
  rw [card_univ, Fintype.card_coe, D.a₀_count, F.possible_size, Nat.mul_assoc] at h
  omega

end Frame
end Cut
end SignProjection
