module

public import Review.BlocksAlgebraProof.Chain
public import Mathlib.Algebra.Polynomial.Splits

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The bound for algebras -/

noncomputable section
open Finset Module Polynomial
open scoped Classical
namespace ChangingBlocks
namespace Algebras

variable {ι : Type*} [Fintype ι] {A : Type*} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

/-- The functional a ↦ L (u a). -/
def twist (L : A →ₗ[ℝ] ℝ) (u : A) : A →ₗ[ℝ] ℝ := L ∘ₗ LinearMap.mulLeft ℝ u

theorem twist_apply (L : A →ₗ[ℝ] ℝ) (u a : A) : twist L u a = L (u * a) := rfl

theorem mem_twist {L : A →ₗ[ℝ] ℝ} {u a : A} : a ∈ rad (twist L u) ↔ u * a ∈ rad L := by
  constructor
  · intro h y
    have := h y
    rwa [twist_apply, ← mul_assoc] at this
  · intro h y
    have := h y
    rwa [mul_assoc] at this

/-- The elements that u brings into I. -/
def colon (I : Ideal A) (u : A) : Ideal A := Submodule.comap (LinearMap.mulLeft A u) I

theorem mem_colon {I : Ideal A} {u a : A} : a ∈ colon I u ↔ u * a ∈ I := Iff.rfl

/-- Cauchy–Schwarz when one square vanishes. -/
theorem cs_zero {L : A →ₗ[ℝ] ℝ} {I : Ideal A} (neg : ∀ a ∈ I, L (a * a) ≤ 0) {a c : A} (ha : a ∈ I)
    (hc : c ∈ I) (z : L (c * c) = 0) : L (a * c) = 0 := by
  have key : ∀ t : ℝ, L (a * a) + 2 * t * L (a * c) ≤ 0 := by
    intro t
    have h := neg (a + t • c) (I.add_mem ha (Submodule.smul_of_tower_mem I t hc))
    have e : (a + t • c) * (a + t • c) = a * a + (2 * t) • (a * c) + (t * t) • (c * c) := by
      simp only [Algebra.smul_def, map_mul, map_ofNat]; ring
    rw [e, map_add, map_add, map_smul, map_smul, z, smul_zero, add_zero, smul_eq_mul] at h
    exact h
  by_contra ne
  have := key ((1 - L (a*a)) / (2 * L (a*c)))
  have e : 2 * ((1 - L (a*a)) / (2 * L (a*c))) * L (a*c) = 1 - L (a*a) := by field_simp
  rw [e] at this
  linarith

/-- The polynomial that generates the relations of x modulo rad L. -/
def gen (L : A →ₗ[ℝ] ℝ) (x : A) : ℝ[X] := minpoly ℝ (Ideal.Quotient.mkₐ ℝ (rad L) x)

theorem gen_monic (L : A →ₗ[ℝ] ℝ) (x : A) : (gen L x).Monic :=
  minpoly.monic ((Algebra.IsIntegral.isIntegral (R := ℝ) x).map (Ideal.Quotient.mkₐ ℝ (rad L)))

theorem gen_dvd {L : A →ₗ[ℝ] ℝ} {x : A} {g : ℝ[X]} : aeval x g ∈ rad L ↔ gen L x ∣ g := by
  unfold gen
  rw [minpoly.dvd_iff, aeval_algHom_apply]
  exact (Ideal.Quotient.eq_zero_iff_mem).symm

theorem gen_splits (L : A →ₗ[ℝ] ℝ) {x : A} (h : (minpoly ℝ x).Splits) : (gen L x).Splits :=
  h.of_dvd (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
    (gen_dvd.mp (by rw [minpoly.aeval]; exact (rad L).zero_mem))

theorem bounds {b : ℕ} (hb : 2 ≤ b) {x : ι → A} (spl : ∀ i, (minpoly ℝ (x i)).Splits) :
    ∀ m, b ≤ m → ∀ T : Finset ι, T.card = m → ∀ L : A →ₗ[ℝ] ℝ, Good b x T L →
      dm (rad L) + bound m b ≤ finrank ℝ A ∧
      ∀ I : Ideal A, rad L ≤ I → (∀ a ∈ I, L (a * a) ≤ 0) →
        2 * dm I + bound m b ≤ 2 * finrank ℝ A := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro T hT L hL
    have L1 : L 1 = 0 := hL.vis T subset_rfl hT 1 (Subalgebra.one_mem _)
    obtain ⟨a, ha⟩ : ∃ a, L a ≠ 0 := by
      by_contra all
      push Not at all
      exact hL.nz (LinearMap.ext all)
    rw [bound_self hb]
    have r1 : (1 : A) ∉ rad L := fun h => ha (by have := h a; rwa [one_mul] at this)
    constructor
    · have h1 : (rad L).restrictScalars ℝ < LinearMap.ker L :=
        lt_of_le_of_ne (fun y hy => rad_zero hy) fun e => r1 (by
          have : (1 : A) ∈ LinearMap.ker L := L1
          rw [← e] at this; exact this)
      have h2 : LinearMap.ker L < ⊤ := lt_top_iff_ne_top.mpr fun e => ha (by
        have : a ∈ LinearMap.ker L := e ▸ Submodule.mem_top
        exact this)
      have h3 := Submodule.finrank_lt_finrank_of_lt h1
      have h4 := Submodule.finrank_lt h2.ne
      unfold dm
      omega
    · intro I _ neg
      have : I < ⊤ := lt_top_iff_ne_top.mpr fun e => ha (by
        have := cs_zero neg (a := a) (c := 1) (e ▸ Submodule.mem_top) (e ▸ Submodule.mem_top)
          (by rw [one_mul]; exact L1)
        rwa [mul_one] at this)
      have h1 := dm_lt this
      have h2 := dm_le (⊤ : Ideal A)
      omega
  | succ m hm ih =>
    intro T hT L hL
    obtain ⟨i, hi, large⟩ := exists_large hb hL (by omega) (fun i => gen L (x i))
      (fun i => gen_monic L (x i)) fun i => gen_dvd.mpr dvd_rfl
    set f := gen L (x i) with hf
    set F := bound m b with hF
    have hr : m/(b-1) + 1 ≤ f.natDegree := by
      rw [hT] at large
      refine Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      rw [mul_comm]; omega
    have fs : f.Splits := gen_splits L (spl i)
    have fm : f.Monic := gen_monic L (x i)
    set S := f.roots.toFinset with hS
    set e : ℝ → ℕ := fun c => f.roots.count c with he
    have fprod : f = ∏ c ∈ S, (X - C c) ^ e c := by
      conv_lhs => rw [fs.eq_prod_roots_of_monic fm]
      exact Finset.prod_multiset_map_count _ _
    have deg : ∑ c ∈ S, e c = f.natDegree := by
      rw [fs.natDegree_eq_card_roots]
      exact Multiset.toFinset_sum_count_eq _
    have e1 : ∀ c ∈ S, 1 ≤ e c := fun c hc => Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hc)
    let w : ℝ → A := fun c => x i - algebraMap ℝ A c
    have wp : ∀ c, w c = aeval (x i) (X - C c) := fun c => by simp [w]
    let G : ℝ → A := fun c => ∏ r ∈ S.erase c, w r ^ e r
    let g : ℝ → ℝ[X] := fun c => ∏ r ∈ S.erase c, (X - C r) ^ e r
    have Gp : ∀ c, G c = aeval (x i) (g c) := fun c => by
      simp only [G, g, map_prod, map_pow, wp]
    have full : ∀ c ∈ S, G c * w c ^ e c ∈ rad L := fun c hc => by
      have : G c * w c ^ e c = aeval (x i) f := by
        rw [Gp, wp, ← map_pow, ← map_mul, mul_comm, fprod]
        exact congrArg _ (Finset.mul_prod_erase S (fun c => (X - C c) ^ e c) hc)
      rw [this]
      exact gen_dvd.mpr dvd_rfl
    let u : ℝ → A := fun c => G c * G c * w c ^ (e c - 1)
    let J : ℝ → Ideal A := fun c => rad (twist L (u c))
    -- x i is constant modulo J c
    have wJ : ∀ c ∈ S, w c ∈ J c := fun c hc => by
      refine mem_twist.mpr ?_
      have : u c * w c = G c * (G c * w c ^ e c) := by
        have p : w c ^ e c = w c ^ (e c - 1) * w c := by
          rw [← pow_succ, Nat.sub_add_cancel (e1 c hc)]
        simp only [u]; rw [p]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (full c hc)
    have uL : ∀ c ∈ S, u c ∉ rad L := fun c hc h => by
      have h1 : u c = aeval (x i) (g c * g c * (X - C c) ^ (e c - 1)) := by
        simp only [u, map_mul, map_pow, ← Gp, ← wp]
      rw [h1] at h
      have h2 : (X - C c) ^ e c ∣ (g c * g c) * (X - C c) ^ (e c - 1) :=
        (fprod ▸ Finset.dvd_prod_of_mem _ hc : (X - C c) ^ e c ∣ f).trans (gen_dvd.mp h)
      have ne : (X - C c : ℝ[X]) ^ (e c - 1) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
      have h3 : (X - C c) ∣ g c * g c := by
        have p : (X - C c : ℝ[X]) ^ e c = (X - C c) * (X - C c) ^ (e c - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (e1 c hc)]
        rw [p] at h2
        exact (mul_dvd_mul_iff_right ne).mp h2
      have h4 : (X - C c) ∣ g c := by
        rcases (prime_X_sub_C c).dvd_or_dvd h3 with h | h <;> exact h
      rw [dvd_iff_isRoot, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at h4
      obtain ⟨r, hr, z⟩ := h4
      rw [eval_pow, eval_sub, eval_X, eval_C] at z
      exact Finset.ne_of_mem_erase hr (sub_eq_zero.mp (pow_eq_zero_iff (Nat.one_le_iff_ne_zero.mp (e1 r (Finset.mem_of_mem_erase hr))) |>.mp z)).symm
    have LJ : ∀ c, rad L ≤ J c := fun c a ha => mem_twist.mpr (Ideal.mul_mem_left _ _ ha)
    -- the hypotheses for one slot less
    have good : ∀ c ∈ S, Good b x (T.erase i) (twist L (u c)) := by
      intro c hc
      have xi : x i ∈ Algebra.adjoin ℝ (x '' (T : Set ι)) := Algebra.subset_adjoin ⟨i, hi, rfl⟩
      refine ⟨fun a => ?_, ?_, fun B hB cB a ha => ?_, fun z => ?_⟩
      · obtain ⟨s, hs, js⟩ := hL.gen a
        have key : ∀ s ∈ Algebra.adjoin ℝ (x '' (T : Set ι)),
            ∃ s' ∈ Algebra.adjoin ℝ (x '' (T.erase i : Finset ι)), s - s' ∈ J c := by
          intro s hs
          induction hs using Algebra.adjoin_induction with
          | mem y hy =>
            obtain ⟨j, hj, rfl⟩ := hy
            by_cases ne : j = i
            · subst ne
              exact ⟨algebraMap ℝ A c, Subalgebra.algebraMap_mem _ c, wJ c hc⟩
            · refine ⟨x j, Algebra.subset_adjoin (Set.mem_image_of_mem x (Finset.mem_coe.mpr
                (Finset.mem_erase.mpr ⟨ne, hj⟩))), ?_⟩
              rw [sub_self]; exact (J c).zero_mem
          | algebraMap r =>
            exact ⟨_, Subalgebra.algebraMap_mem _ r, by rw [sub_self]; exact (J c).zero_mem⟩
          | add y z _ _ h1 h2 =>
            obtain ⟨y', hy, jy⟩ := h1
            obtain ⟨z', hz, jz⟩ := h2
            refine ⟨y' + z', Subalgebra.add_mem _ hy hz, ?_⟩
            rw [add_sub_add_comm]; exact (J c).add_mem jy jz
          | mul y z _ _ h1 h2 =>
            obtain ⟨y', hy, jy⟩ := h1
            obtain ⟨z', hz, jz⟩ := h2
            refine ⟨y' * z', Subalgebra.mul_mem _ hy hz, ?_⟩
            have : y * z - y' * z' = z * (y - y') + y' * (z - z') := by ring
            rw [this]
            exact (J c).add_mem (Ideal.mul_mem_left _ _ jy) (Ideal.mul_mem_left _ _ jz)
        obtain ⟨s', hs', js'⟩ := key s hs
        refine ⟨s', hs', ?_⟩
        have : a - s' = (a - s) + (s - s') := by abel
        rw [this]
        exact (J c).add_mem (LJ c js) js'
      · obtain ⟨d, hd⟩ := hL.sum
        refine ⟨d - c, ?_⟩
        have : ∑ j ∈ T.erase i, x j - algebraMap ℝ A (d - c) =
            (∑ j ∈ T, x j - algebraMap ℝ A d) - w c := by
          rw [← Finset.add_sum_erase T x hi, map_sub]
          simp only [w]; ring
        rw [this]
        exact (J c).sub_mem (LJ c hd) (wJ c hc)
      · rw [twist_apply]
        have iB : i ∉ B := fun h => Finset.notMem_erase i T (hB h)
        have xo : x i ∈ Algebra.adjoin ℝ (x '' (T \ B : Finset ι)) :=
          Algebra.subset_adjoin (Set.mem_image_of_mem x (Finset.mem_coe.mpr
            (Finset.mem_sdiff.mpr ⟨hi, iB⟩)))
        have wo : ∀ c, w c ∈ Algebra.adjoin ℝ (x '' (T \ B : Finset ι)) := fun c =>
          Subalgebra.sub_mem _ xo (Subalgebra.algebraMap_mem _ c)
        have Go : G c ∈ Algebra.adjoin ℝ (x '' (T \ B : Finset ι)) :=
          Subalgebra.prod_mem _ fun r _ => Subalgebra.pow_mem _ (wo r) _
        refine hL.vis B (hB.trans (Finset.erase_subset _ _)) cB _ (Subalgebra.mul_mem _
          (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ Go Go) (Subalgebra.pow_mem _ (wo c) _)) ?_)
        refine Algebra.adjoin_mono (Set.image_mono ?_) ha
        exact Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) subset_rfl)
      · exact uL c hc fun y => LinearMap.congr_fun z y
    have cardT : (T.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hT]; omega
    have IH := fun c hc => ih (T.erase i) cardT (twist L (u c)) (good c hc)
    have recur : bound (m+1) b ≤ F * f.natDegree := by
      rw [bound_succ m hb]; exact Nat.mul_le_mul_left _ hr
    -- the chain for an ideal above the radical
    have ch : ∀ I : Ideal A, rad L ≤ I →
        dm I + ∑ c ∈ S, ∑ k ∈ range (e c), (finrank ℝ A - dm (J c ⊔ colon I (G c * w c ^ k))) ≤
          finrank ℝ A := by
      intro I hI
      have := chain I w e (fun c k => J c ⊔ colon I (G c * w c ^ k)) S
        fun S' hS' c hc nc k hk a ha => by
          obtain ⟨y, hy, z, hz, eq⟩ := Submodule.mem_sup.mp ha
          obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hy
          obtain ⟨R, hR⟩ : (∏ r ∈ S', w r ^ e r) ∣ G c :=
            Finset.prod_dvd_prod_of_subset _ _ _ fun r hr =>
              Finset.mem_erase.mpr ⟨fun h => nc (h ▸ hr), hS' hr⟩
          have : a = d * w c + (a - d * w c) := by ring
          rw [this]
          refine Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (wJ c hc)) ?_
          rw [mem_colon, hR]
          have : (∏ r ∈ S', w r ^ e r) * R * w c ^ k * (a - d * w c) = R * z := by
            rw [← sub_eq_iff_eq_add'.mpr eq.symm]; ring
          rw [this]
          exact Ideal.mul_mem_left _ _ hz
      refine le_trans (Nat.add_le_add_right (dm_mono le_sup_right) _) this
    constructor
    · have h1 := ch (rad L) le_rfl
      have h2 : ∑ c ∈ S, ∑ k ∈ range (e c), F ≤ ∑ c ∈ S, ∑ k ∈ range (e c),
          (finrank ℝ A - dm (J c ⊔ colon (rad L) (G c * w c ^ k))) := by
        refine Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun k hk => ?_
        have hk := Finset.mem_range.mp hk
        have : J c ⊔ colon (rad L) (G c * w c ^ k) = J c := by
          refine sup_eq_left.mpr fun a ha => mem_twist.mpr ?_
          have p : u c * a = G c * w c ^ (e c - 1 - k) * (G c * w c ^ k * a) := by
            have : w c ^ (e c - 1) = w c ^ (e c - 1 - k) * w c ^ k := by
              rw [← pow_add]; congr 1; omega
            simp only [u]; rw [this]; ring
          rw [p]
          exact Ideal.mul_mem_left _ _ (mem_colon.mp ha)
        rw [this]
        have := (IH c hc).1
        have : dm (J c) + F ≤ finrank ℝ A := this
        omega
      simp only [Finset.sum_const, card_range, smul_eq_mul] at h2
      rw [← Finset.sum_mul, deg, mul_comm] at h2
      omega
    · intro I hI neg
      have h1 := ch I hI
      have pair : ∀ c ∈ S, ∀ k < e c, F ≤ (finrank ℝ A - dm (J c ⊔ colon I (G c * w c ^ k))) +
          (finrank ℝ A - dm (J c ⊔ colon I (G c * w c ^ (e c - 1 - k)))) := by
        intro c hc
        have prod : ∀ k l, k + l = e c - 1 → ∀ a d, u c * (a * d) =
            (G c * w c ^ k * a) * (G c * w c ^ l * d) := fun k l hkl a d => by
          simp only [u]; rw [← hkl, pow_add]; ring
        -- elements modulo J c
        have red : ∀ k a, a ∈ J c ⊔ colon I (G c * w c ^ k) → ∃ a', a - a' ∈ J c ∧
            G c * w c ^ k * a' ∈ I := fun k a ha => by
          obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ha
          exact ⟨z, by rw [add_sub_cancel_right]; exact hy, hz⟩
        have big : ∀ k l, k + l = e c - 1 → k < l → F ≤
            (finrank ℝ A - dm (J c ⊔ colon I (G c * w c ^ k))) +
            (finrank ℝ A - dm (J c ⊔ colon I (G c * w c ^ l))) := by
          intro k l hkl lt
          have o := ortho ((J c ⊔ colon I (G c * w c ^ k)).restrictScalars ℝ)
            ((J c ⊔ colon I (G c * w c ^ l)).restrictScalars ℝ) ((J c).restrictScalars ℝ)
            (twist L (u c)) (fun a ha d hd => by
              obtain ⟨a', ja, ha'⟩ := red k a ha
              obtain ⟨d', jd, hd'⟩ := red l d hd
              have s : a * d = a' * d' + ((a - a') * d + a' * (d - d')) := by ring
              have j : (a - a') * d + a' * (d - d') ∈ J c :=
                (J c).add_mem (Ideal.mul_mem_right _ _ ja) (Ideal.mul_mem_left _ _ jd)
              rw [s, map_add, rad_zero j, add_zero, twist_apply, prod k l hkl]
              refine cs_zero neg ha' hd' (rad_zero ?_)
              have p : G c * w c ^ l * d' * (G c * w c ^ l * d') =
                  (G c * w c ^ (2*l - e c) * d' * d') * (G c * w c ^ e c) := by
                have : w c ^ l * w c ^ l = w c ^ (2*l - e c) * w c ^ e c := by
                  rw [← pow_add, ← pow_add]; congr 1; omega
                calc _ = G c * G c * (w c ^ l * w c ^ l) * d' * d' := by ring
                  _ = _ := by rw [this]; ring
              rw [p]
              exact Ideal.mul_mem_left _ _ (full c hc))
            fun l hl y => by rw [mul_comm]; exact hl y
          have := (IH c hc).1
          have : dm (J c) + F ≤ finrank ℝ A := this
          unfold dm at *
          omega
        intro k hk
        rcases lt_trichotomy k (e c - 1 - k) with lt | eq | gt
        · exact big k _ (by omega) lt
        · have := (IH c hc).2 (J c ⊔ colon I (G c * w c ^ k)) le_sup_left fun a ha => by
            obtain ⟨a', ja, ha'⟩ := red k a ha
            have s : a * a = a' * a' + ((a - a') * a + a' * (a - a')) := by ring
            have j : (a - a') * a + a' * (a - a') ∈ J c :=
              (J c).add_mem (Ideal.mul_mem_right _ _ ja) (Ideal.mul_mem_left _ _ ja)
            rw [s, map_add, rad_zero j, add_zero, twist_apply, prod k k (by omega)]
            exact neg _ ha'
          rw [← eq]
          omega
        · have := big (e c - 1 - k) k (by omega) gt
          omega
      have h2 : ∑ c ∈ S, ∑ k ∈ range (e c), F ≤ 2 * ∑ c ∈ S, ∑ k ∈ range (e c),
          (finrank ℝ A - dm (J c ⊔ colon I (G c * w c ^ k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c hc => ?_
        have h3 := Finset.sum_le_sum fun k hk => pair c hc k (Finset.mem_range.mp hk)
        rw [Finset.sum_add_distrib, Finset.sum_range_reflect
          (fun k => finrank ℝ A - dm (J c ⊔ colon I (G c * w c ^ k)))] at h3
        omega
      simp only [Finset.sum_const, card_range, smul_eq_mul] at h2
      rw [← Finset.sum_mul, deg, mul_comm] at h2
      omega

end Algebras
end ChangingBlocks
