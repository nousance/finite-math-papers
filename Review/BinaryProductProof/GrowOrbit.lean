module

public import Review.BinaryProductProof.GrowClosure

@[expose] public section

/-! # Signed coordinate permutations of the projective cube -/

noncomputable section
namespace SignProjection.Grow

open Finset Spanning
open scoped Classical

variable {r : ℕ}

def move (σ : Equiv.Perm (Fin r)) (ε : Fin r → ℝ) (x : Space r) : Space r := fun i => ε i * x (σ i)

def SameOrbit (D E : Finset (Space r)) : Prop :=
  ∃ σ ε, (∀ i, IsSign (ε i)) ∧
    ∀ y, (y ∈ E ∨ -y ∈ E) ↔ ∃ x ∈ D, y = move σ ε x ∨ y = -move σ ε x

/-- A linear map that permutes the coordinates up to sign. -/
def Signed (g : Space r ≃ₗ[ℝ] Space r) : Prop :=
  ∃ (σ : Equiv.Perm (Fin r)) (ε : Fin r → ℝ), (∀ i, IsSign (ε i)) ∧ ∀ x i, g x i = ε i * x (σ i)

/-- `g` takes the pairs of `D` to the pairs of `E`. -/
def Carries (g : Space r ≃ₗ[ℝ] Space r) (D E : Finset (Space r)) : Prop :=
  ∀ x, (g x ∈ E ∨ -g x ∈ E) ↔ (x ∈ D ∨ -x ∈ D)

theorem sign_sq {s : ℝ} (h : IsSign s) : s * s = 1 := by rcases h with rfl | rfl <;> norm_num

theorem exists_signed (σ : Equiv.Perm (Fin r)) (ε : Fin r → ℝ) (h : ∀ i, IsSign (ε i)) :
    ∃ g : Space r ≃ₗ[ℝ] Space r, ∀ x, g x = move σ ε x := by
  refine ⟨{ toFun := move σ ε
            map_add' := fun x y => funext fun i => by simp [move, mul_add]
            map_smul' := fun c x => funext fun i => by simp [move]; ring
            invFun := fun y i => ε (σ.symm i) * y (σ.symm i)
            left_inv := fun x => funext fun i => ?_
            right_inv := fun y => funext fun i => ?_ }, fun _ => rfl⟩
  · simp only [move, Equiv.apply_symm_apply]
    rw [← mul_assoc, sign_sq (h _), one_mul]
  · simp only [move, Equiv.symm_apply_apply]
    rw [← mul_assoc, sign_sq (h _), one_mul]

theorem sameOrbit_iff {D E : Finset (Space r)} :
    SameOrbit D E ↔ ∃ g : Space r ≃ₗ[ℝ] Space r, Signed g ∧ Carries g D E := by
  have key : ∀ (g : Space r ≃ₗ[ℝ] Space r) (σ : Equiv.Perm (Fin r)) (ε : Fin r → ℝ), (∀ x, g x = move σ ε x) →
      (Carries g D E ↔ ∀ y, (y ∈ E ∨ -y ∈ E) ↔ ∃ x ∈ D, y = move σ ε x ∨ y = -move σ ε x) := by
    intro g σ ε h
    have sym : ∀ x, (x ∈ D ∨ -x ∈ D) ↔ ∃ x' ∈ D, g x = move σ ε x' ∨ g x = -move σ ε x' := by
      intro x
      constructor
      · rintro (hx | hx)
        · exact ⟨x, hx, Or.inl (h x)⟩
        · exact ⟨-x, hx, Or.inr (by rw [← h, map_neg, neg_neg])⟩
      · rintro ⟨x', hx', e | e⟩
        · rw [← h] at e
          exact Or.inl (g.injective e ▸ hx')
        · rw [← h, ← map_neg] at e
          exact Or.inr (by rw [g.injective e, neg_neg]; exact hx')
    constructor
    · intro c y
      have := c (g.symm y)
      rw [LinearEquiv.apply_symm_apply] at this
      rw [this, sym, LinearEquiv.apply_symm_apply]
    · intro c x
      rw [c, sym]
  constructor
  · rintro ⟨σ, ε, h, c⟩
    obtain ⟨g, hg⟩ := exists_signed σ ε h
    exact ⟨g, ⟨σ, ε, h, fun x i => by rw [hg]; rfl⟩, (key g σ ε hg).mpr c⟩
  · rintro ⟨g, ⟨σ, ε, h, hg⟩, c⟩
    exact ⟨σ, ε, h, (key g σ ε fun x => funext fun i => hg x i).mp c⟩

theorem Signed.symm {g : Space r ≃ₗ[ℝ] Space r} (h : Signed g) : Signed g.symm := by
  obtain ⟨σ, ε, hε, hg⟩ := h
  refine ⟨σ.symm, fun i => ε (σ.symm i), fun i => hε _, fun x i => ?_⟩
  have := hg (g.symm x) (σ.symm i)
  rw [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  rw [this, ← mul_assoc, sign_sq (hε _), one_mul]

theorem Signed.trans {g h : Space r ≃ₗ[ℝ] Space r} (hg : Signed g) (hh : Signed h) : Signed (g.trans h) := by
  obtain ⟨σ, ε, hε, hg⟩ := hg
  obtain ⟨τ, δ, hδ, hh⟩ := hh
  refine ⟨τ.trans σ, fun i => δ i * ε (τ i), fun i => (hδ i).prod (hε _), fun x i => ?_⟩
  rw [LinearEquiv.trans_apply, hh, hg, mul_assoc]; rfl

theorem signed_refl : Signed (LinearEquiv.refl ℝ (Space r)) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun x i => by simp⟩

theorem Carries.symm {g : Space r ≃ₗ[ℝ] Space r} {D E : Finset (Space r)} (h : Carries g D E) :
    Carries g.symm E D := fun x => by
  have := h (g.symm x)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this.symm

theorem SameOrbit.refl (D : Finset (Space r)) : SameOrbit D D :=
  sameOrbit_iff.mpr ⟨_, signed_refl, fun _ => Iff.rfl⟩

theorem SameOrbit.symm {D E : Finset (Space r)} (h : SameOrbit D E) : SameOrbit E D := by
  obtain ⟨g, hg, c⟩ := sameOrbit_iff.mp h
  exact sameOrbit_iff.mpr ⟨g.symm, hg.symm, c.symm⟩

theorem SameOrbit.trans {D E F : Finset (Space r)} (h : SameOrbit D E) (k : SameOrbit E F) : SameOrbit D F := by
  obtain ⟨g, hg, c⟩ := sameOrbit_iff.mp h
  obtain ⟨g', hg', c'⟩ := sameOrbit_iff.mp k
  exact sameOrbit_iff.mpr ⟨g.trans g', hg.trans hg', fun x => (c' (g x)).trans (c x)⟩

theorem sameOrbit_congr {D E F : Finset (Space r)} (h : SameOrbit D E) : SameOrbit D F ↔ SameOrbit E F :=
  ⟨h.symm.trans, h.trans⟩

theorem Signed.sign_iff {g : Space r ≃ₗ[ℝ] Space r} (h : Signed g) (x : Space r) :
    (∀ i, IsSign (g x i)) ↔ ∀ i, IsSign (x i) := by
  have key : ∀ {g : Space r ≃ₗ[ℝ] Space r}, Signed g → ∀ x : Space r, (∀ i, IsSign (x i)) → ∀ i, IsSign (g x i) := by
    rintro g ⟨σ, ε, hε, hg⟩ x hx i
    rw [hg]
    exact (hε i).prod (hx _)
  exact ⟨fun hx => by simpa using key h.symm _ hx, key h x⟩

/-- Both orientations of the points of the projective cube are all sign vectors, at every rank. -/
theorem half_both {x : Space r} : (x ∈ half r ∨ -x ∈ half r) ↔ ∀ k, IsSign (x k) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact iff_of_true (Or.inl (mem_half.mpr ⟨fun i => i.elim0, fun i => i.elim0⟩)) fun i => i.elim0
  · exact half_or hr

theorem half_unique {x y : Space r} (hx : x ∈ half r) (hy : y ∈ half r) (h : x = -y) : x = y := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact funext fun i => i.elim0
  · exact (half_proj hr y hy (h ▸ hx)).elim

theorem exists_transpose (g : Space r ≃ₗ[ℝ] Space r) (f : Space r) :
    ∃ f' : Space r, ∀ x, f ⬝ᵥ g x = f' ⬝ᵥ x := by
  let φ : Space r →ₗ[ℝ] ℝ := {
    toFun := fun x => f ⬝ᵥ g x
    map_add' := fun x y => by rw [g.map_add, dotProduct_add]
    map_smul' := fun c x => by rw [g.map_smul, dotProduct_smul]; rfl }
  exact exists_dot φ

theorem good_both {f : Space r} {P : Finset (Space r)} : Good f P ↔ ∀ x, (x ∈ P ∨ -x ∈ P) → IsSign (f ⬝ᵥ x) := by
  constructor
  · rintro h x (hx | hx)
    · exact h x hx
    · have := h _ hx
      rwa [dotProduct_neg, isSign_neg] at this
  · exact fun h x hx => h x (Or.inl hx)

theorem Carries.good {g : Space r ≃ₗ[ℝ] Space r} {P P' : Finset (Space r)} (c : Carries g P P') {f f' : Space r}
    (h : ∀ x, f ⬝ᵥ g x = f' ⬝ᵥ x) : Good f P' ↔ Good f' P := by
  rw [good_both, good_both]
  constructor
  · intro k x hx
    rw [← h]
    exact k _ ((c x).mpr hx)
  · intro k y hy
    have := k (g.symm y) ((c.symm y).mpr hy)
    rwa [← h, LinearEquiv.apply_symm_apply] at this

theorem cl_both {P : Finset (Space r)} {x : Space r} :
    (x ∈ cl P ∨ -x ∈ cl P) ↔ (∀ i, IsSign (x i)) ∧ ∀ f, Good f P → IsSign (f ⬝ᵥ x) := by
  unfold cl
  rw [mem_filter, mem_filter, ← half_both]
  simp only [dotProduct_neg, isSign_neg]
  tauto

theorem Carries.cl {g : Space r ≃ₗ[ℝ] Space r} (hg : Signed g) {P P' : Finset (Space r)}
    (c : Carries g P P') : Carries g (cl P) (cl P') := by
  have key : ∀ {g : Space r ≃ₗ[ℝ] Space r} {P P' : Finset (Space r)}, Signed g → Carries g P P' →
      ∀ x, (x ∈ Grow.cl P ∨ -x ∈ Grow.cl P) → (g x ∈ Grow.cl P' ∨ -g x ∈ Grow.cl P') := by
    intro g P P' hg c x hx
    obtain ⟨sg, all⟩ := cl_both.mp hx
    refine cl_both.mpr ⟨(hg.sign_iff x).mpr sg, fun f good => ?_⟩
    obtain ⟨f', hf⟩ := exists_transpose g f
    rw [hf]
    exact all f' ((c.good hf).mp good)
  exact fun x => ⟨fun hx => by simpa using key hg.symm c.symm _ hx, key hg c x⟩

theorem Carries.insert {g : Space r ≃ₗ[ℝ] Space r} {P P' : Finset (Space r)} (c : Carries g P P') {x y : Space r}
    (h : y = g x ∨ y = -g x) : Carries g (insert x P) (insert y P') := by
  intro z
  have a : g z = g x ↔ z = x := g.injective.eq_iff
  have b : g z = -g x ↔ z = -x := by rw [← map_neg]; exact g.injective.eq_iff
  have a' : -g z = g x ↔ -z = x := by rw [← map_neg]; exact g.injective.eq_iff
  have b' : -g z = -g x ↔ -z = -x := by rw [neg_inj, a, neg_inj]
  have e : (z = -x) ↔ -z = x := neg_eq_iff_eq_neg.symm
  have e' : (-z = -x) ↔ z = x := neg_inj
  rw [mem_insert, mem_insert, mem_insert, mem_insert, or_or_or_comm, or_or_or_comm (a := z = x)]
  refine or_congr ?_ (c z)
  rcases h with rfl | rfl
  · exact or_congr a a'
  · exact (or_congr (b.trans e) (b'.trans e')).trans or_comm

theorem SameOrbit.cl {P P' : Finset (Space r)} (h : SameOrbit P P') : SameOrbit (cl P) (cl P') := by
  obtain ⟨g, hg, c⟩ := sameOrbit_iff.mp h
  exact sameOrbit_iff.mpr ⟨g, hg, c.cl hg⟩

/-- The point of the projective cube on the line of `x`. -/
def lift (g : Space r ≃ₗ[ℝ] Space r) (x : Space r) : Space r := pick (half r) (g x)

theorem lift_mem {g : Space r ≃ₗ[ℝ] Space r} (hg : Signed g) {x : Space r} (hx : x ∈ half r) :
    lift g x ∈ half r :=
  pick_mem (half_both.mpr ((hg.sign_iff x).mpr (mem_half.mp hx).1))

theorem lift_eq (g : Space r ≃ₗ[ℝ] Space r) (x : Space r) : lift g x = g x ∨ lift g x = -g x := pick_eq _

theorem lift_inj {g : Space r ≃ₗ[ℝ] Space r} {x y : Space r} (hx : x ∈ half r) (hy : y ∈ half r)
    (e : lift g x = lift g y) : x = y := by
  have key : g x = g y ∨ g x = -g y := by
    rcases lift_eq g x with a | a <;> rcases lift_eq g y with b | b <;> rw [a, b] at e
    · exact Or.inl e
    · exact Or.inr e
    · exact Or.inr (by rw [← e, neg_neg])
    · exact Or.inl (neg_injective e)
  rcases key with h | h
  · exact g.injective h
  · rw [← map_neg] at h
    exact half_unique hx hy (g.injective h)

theorem Carries.lift_iff {g : Space r ≃ₗ[ℝ] Space r} (hg : Signed g) {D E : Finset (Space r)}
    (hD : D ⊆ half r) (hE : E ⊆ half r) (c : Carries g D E) {x : Space r} (hx : x ∈ half r) :
    lift g x ∈ E ↔ x ∈ D := by
  have a : lift g x ∈ E ↔ (g x ∈ E ∨ -g x ∈ E) := by
    constructor
    · intro h
      rcases lift_eq g x with e | e <;> rw [e] at h
      · exact Or.inl h
      · exact Or.inr h
    · have L := lift_mem hg hx
      rintro (h | h)
      · rcases lift_eq g x with e | e
        · rwa [e]
        · rwa [half_unique L (hE h) e]
      · rcases lift_eq g x with e | e
        · rwa [half_unique L (hE h) (by rw [e, neg_neg])]
        · rwa [e]
  rw [a, c]
  exact ⟨fun h => h.elim id fun h => by
    rwa [half_unique hx (hD h) (neg_neg x).symm], Or.inl⟩

theorem Carries.card_le {g : Space r ≃ₗ[ℝ] Space r} (hg : Signed g) {D E : Finset (Space r)}
    (hD : D ⊆ half r) (hE : E ⊆ half r) (c : Carries g D E) : #D ≤ #E :=
  card_le_card_of_injOn (lift g) (fun _ hx => (c.lift_iff hg hD hE (hD hx)).mpr hx)
    fun _ hx _ hy e => lift_inj (hD hx) (hD hy) e

theorem SameOrbit.card {D E : Finset (Space r)} (hD : D ⊆ half r) (hE : E ⊆ half r) (h : SameOrbit D E) :
    #D = #E := by
  obtain ⟨g, hg, c⟩ := sameOrbit_iff.mp h
  exact le_antisymm (c.card_le hg hD hE) (c.symm.card_le hg.symm hE hD)

theorem SameOrbit.spans {D E : Finset (Space r)} (h : SameOrbit D E) (sp : Spans D) : Spans E := by
  obtain ⟨g, -, c⟩ := sameOrbit_iff.mp h
  by_contra no
  obtain ⟨f, nz, hf⟩ := exists_zero no
  obtain ⟨f', hf'⟩ := exists_transpose g f
  refine not_spans (f := f') ?_ (fun x hx => ?_) sp
  · rintro rfl
    apply nz
    funext i
    have := hf' (g.symm (Pi.single i 1))
    rwa [LinearEquiv.apply_symm_apply, zero_dotProduct, dotProduct_single_one] at this
  · rw [← hf']
    rcases (c x).mpr (Or.inl hx) with h | h
    · exact hf _ h
    · have := hf _ h
      rwa [dotProduct_neg, neg_eq_zero] at this

theorem spans_congr {D E : Finset (Space r)} (h : SameOrbit D E) : Spans D ↔ Spans E := ⟨h.spans, h.symm.spans⟩

end SignProjection.Grow
