module

public import Review.SymmNameFlatsProof.Main

@[expose] public section

/-! # Counting sign draws that depend on their predecessors -/

noncomputable section
namespace FiniteMath.SymmName
open Module Finset
open scoped Classical

theorem seq_count {X : Type} [Fintype X] (x₀ : X) : ∀ (k : ℕ) (R : Fin k → (Fin k → X) → Finset X)
    (N : Fin k → ℕ), (∀ i ω ω', (∀ j < i, ω j = ω' j) → R i ω = R i ω') →
    (∀ i ω, (R i ω).card ≤ N i) →
    (univ.filter fun ω : Fin k → X => ∀ i, ω i ∈ R i ω).card ≤ ∏ i, N i := by
  intro k
  induction k with
  | zero => intro R N _ _; simp
  | succ k ih =>
    intro R N hdep hcard
    let ext : (Fin k → X) → Fin (k+1) → X := fun ω => Fin.snoc ω x₀
    let R' : Fin k → (Fin k → X) → Finset X := fun i ω => R i.castSucc (ext ω)
    have hext : ∀ ω : Fin (k+1) → X, ∀ j : Fin k, ext (Fin.init ω) j.castSucc = ω j.castSucc := by
      intro ω j; simp [ext, Fin.init]
    have h1 := ih R' (fun i => N i.castSucc) (by
      intro i ω ω' h
      refine hdep _ _ _ fun j hj => ?_
      have hjk : j.val < k := by have := Fin.lt_def.1 hj; simp at this; omega
      have : j = (⟨j.val, hjk⟩ : Fin k).castSucc := rfl
      rw [this]
      simp only [ext, Fin.snoc_castSucc]
      exact h _ hj) (fun i ω => hcard _ _)
    set F := univ.filter fun ω : Fin (k+1) → X => ∀ i, ω i ∈ R i ω with hF
    set G := univ.filter fun ω : Fin k → X => ∀ i, ω i ∈ R' i ω with hG
    have himg : F.image Fin.init ⊆ G := by
      intro ω0 h
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 h
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩
      have h2 := (Finset.mem_filter.1 hω).2 i.castSucc
      have h3 : R' i (Fin.init ω) = R i.castSucc ω := by
        refine hdep _ _ _ fun j hj => ?_
        have hjk : j.val < k := by have := Fin.lt_def.1 hj; simp at this; omega
        exact hext ω ⟨j.val, hjk⟩
      rw [h3]; exact h2
    have hfib : ∀ b ∈ F.image Fin.init, (F.filter fun ω => Fin.init ω = b).card ≤ N (Fin.last k) := by
      intro b _
      refine le_trans ?_ (hcard (Fin.last k) (ext b))
      refine Finset.card_le_card_of_injOn (fun ω => ω (Fin.last k)) ?_ ?_
      · intro ω hω
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hω)
        have h4 := (Finset.mem_filter.1 h2).2 (Fin.last k)
        have h5 : R (Fin.last k) (ext b) = R (Fin.last k) ω := by
          refine hdep _ _ _ fun j hj => ?_
          have hjk : j.val < k := by have := Fin.lt_def.1 hj; simpa using this
          rw [← h3]
          exact hext ω ⟨j.val, hjk⟩
        rw [h5]; exact h4
      · intro ω hω ω' hω' h
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hω)).2
        have h3 := (Finset.mem_filter.1 (Finset.mem_coe.1 hω')).2
        rw [← Fin.snoc_init_self ω, ← Fin.snoc_init_self ω', h2, h3]
        exact congrArg _ h
    have h2 := Finset.card_le_mul_card_image F _ hfib
    rw [Fin.prod_univ_castSucc]
    calc F.card ≤ N (Fin.last k) * (F.image Fin.init).card := h2
      _ ≤ N (Fin.last k) * ∏ i : Fin k, N i.castSucc :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card himg).trans h1)
      _ = _ := mul_comm _ _

variable {m : ℕ}

/-- The sign vector of a Boolean word. -/
def signs (b : Fin m → Bool) : Fin m → ℚ := fun i => if b i then 1 else -1

theorem signs_card (U : Submodule ℚ (Fin m → ℚ)) :
    (univ.filter fun b : Fin m → Bool => signs b ∈ U).card ≤ 2 ^ finrank ℚ U := by
  obtain ⟨J, hJ, hinj⟩ := coord_select U
  calc _ ≤ (univ : Finset (J → Bool)).card := by
        refine Finset.card_le_card_of_injOn (fun b i => b i) (fun _ _ => Finset.mem_coe.2 (mem_univ _)) ?_
        intro b hb b' hb' h
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb')).2
        have h3 := hinj _ (U.sub_mem h1 h2) (fun i hi => by
          have : b i = b' i := congrFun h ⟨i, hi⟩
          simp [signs, this])
        funext i
        have h4 := congrFun h3 i
        simp only [signs, Pi.sub_apply, Pi.zero_apply] at h4
        cases hbi : b i <;> cases hbi' : b' i <;> simp_all <;> norm_num at h4
    _ = 2 ^ J.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hJ

variable {k : ℕ}

/-- The span of `A` and the draws before `i`. -/
def before (A : Submodule ℚ (Fin m → ℚ)) (ω : Fin k → Fin m → Bool) (i : ℕ) :
    Submodule ℚ (Fin m → ℚ) :=
  A ⊔ Submodule.span ℚ ((fun j => signs (ω j)) '' {j | j.val < i})

theorem before_dim (A : Submodule ℚ (Fin m → ℚ)) (ω : Fin k → Fin m → Bool) (i : ℕ) (hi : i ≤ k) :
    finrank ℚ (before A ω i) ≤ finrank ℚ A + k := by
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
  have : (fun j => signs (ω j)) '' {j : Fin k | j.val < i} ⊆ Set.range fun j => signs (ω j) :=
    Set.image_subset_range _ _
  refine (Submodule.finrank_mono (Submodule.span_mono this)).trans ((finrank_range_le_card _).trans ?_)
  simp

/-- The draws dependent modulo `A` on their predecessors. -/
def dependent (A : Submodule ℚ (Fin m → ℚ)) (ω : Fin k → Fin m → Bool) : Finset (Fin k) :=
  univ.filter fun i => signs (ω i) ∈ before A ω i

theorem dependent_count (A : Submodule ℚ (Fin m → ℚ)) (ω : Fin k → Fin m → Bool) :
    finrank ℚ A + k ≤
      finrank ℚ (A ⊔ Submodule.span ℚ (Set.range fun j => signs (ω j)) : Submodule ℚ (Fin m → ℚ)) +
        (dependent A ω).card := by
  have key : ∀ i ≤ k, finrank ℚ A + i ≤
      finrank ℚ (before A ω i) + ((dependent A ω).filter fun j => j.val < i).card := by
    intro i
    induction i with
    | zero =>
      intro _
      exact (Submodule.finrank_mono (le_sup_left : A ≤ before A ω 0)).trans (Nat.le_add_right _ _)
    | succ i ih =>
      intro hi
      have hik : i < k := hi
      have h0 := ih hik.le
      let u : Fin k := ⟨i, hik⟩
      have hmono : before A ω i ≤ before A ω (i+1) :=
        sup_le_sup_left (Submodule.span_mono (Set.image_mono fun j hj => Nat.lt_succ_of_lt hj)) _
      have hfs : ((dependent A ω).filter fun j => j.val < i) ⊆
          (dependent A ω).filter fun j => j.val < i+1 := by
        intro j hj
        have := Finset.mem_filter.1 hj
        exact Finset.mem_filter.2 ⟨this.1, Nat.lt_succ_of_lt this.2⟩
      by_cases hu : u ∈ dependent A ω
      · have h1 : insert u ((dependent A ω).filter fun j => j.val < i) ⊆
            (dependent A ω).filter fun j => j.val < i+1 :=
          Finset.insert_subset (Finset.mem_filter.2 ⟨hu, Nat.lt_succ_self _⟩) hfs
        have h2 := Finset.card_le_card h1
        rw [Finset.card_insert_of_notMem (by simp [u])] at h2
        have h3 := Submodule.finrank_mono hmono
        omega
      · have h1 : signs (ω u) ∉ before A ω i := fun h =>
          hu (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
        have h2 : signs (ω u) ∈ before A ω (i+1) :=
          (le_sup_right : _ ≤ before A ω (i+1)) (Submodule.subset_span ⟨u, Nat.lt_succ_self _, rfl⟩)
        have h3 := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne hmono fun h => h1 (h ▸ h2))
        have h4 := Finset.card_le_card hfs
        omega
  refine (key k le_rfl).trans (Nat.add_le_add ?_ (Finset.card_le_card (Finset.filter_subset _ _)))
  exact Submodule.finrank_mono (sup_le_sup_left (Submodule.span_mono (Set.image_subset_range _ _)) _)

/-- Few choices of the draws have `G` dependent ones. -/
theorem many_dependent (A : Submodule ℚ (Fin m → ℚ)) (G : ℕ) (hle : finrank ℚ A + k ≤ m) :
    (univ.filter fun ω : Fin k → Fin m → Bool => G ≤ (dependent A ω).card).card *
      2 ^ ((m - (finrank ℚ A + k)) * G) ≤ 2 ^ k * 2 ^ (m * k) := by
  set P := finrank ℚ A + k with hP
  have hT : ∀ T : Finset (Fin k), T.card = G →
      (univ.filter fun ω : Fin k → Fin m → Bool => T ⊆ dependent A ω).card * 2 ^ ((m-P) * G) ≤
        2 ^ (m*k) := by
    intro T hT
    let R : Fin k → (Fin k → Fin m → Bool) → Finset (Fin m → Bool) := fun i ω =>
      if i ∈ T then univ.filter fun b => signs b ∈ before A ω i else univ
    let N : Fin k → ℕ := fun i => if i ∈ T then 2^P else 2^m
    have h1 := seq_count (fun _ => true) k R N (by
      intro i ω ω' h
      have : before A ω i = before A ω' i := by
        unfold before
        congr 2
        exact Set.image_congr fun j hj => by rw [h j hj]
      simp only [R, this]) (by
      intro i ω
      simp only [R, N]
      split_ifs
      · exact (signs_card _).trans (Nat.pow_le_pow_right (by norm_num) (before_dim A ω i i.2.le))
      · simp)
    have h2 : (univ.filter fun ω : Fin k → Fin m → Bool => T ⊆ dependent A ω) ⊆
        univ.filter fun ω => ∀ i, ω i ∈ R i ω := by
      intro ω hω
      refine Finset.mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
      simp only [R]
      split_ifs with hi
      · exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 ((Finset.mem_filter.1 hω).2 hi)).2⟩
      · exact mem_univ _
    have h3 : (∏ i : Fin k, N i) * 2 ^ ((m-P)*G) = 2^(m*k) := by
      simp only [N]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hT, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have h4 : (univ.filter fun i : Fin k => i ∉ T).card = k - G := by
        rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT]
      have h5 : G ≤ k := by rw [← hT]; simpa using Finset.card_le_univ T
      rw [h4]
      have e1 : (P + (m-P))*G = m*G := by rw [Nat.add_sub_cancel' hle]
      have e2 : m*(G+(k-G)) = m*k := by rw [Nat.add_sub_cancel' h5]
      rw [← e2]
      nlinarith [e1]
    calc _ ≤ (∏ i : Fin k, N i) * 2 ^ ((m-P)*G) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card h2).trans (by convert h1))
      _ = _ := h3
  have hsub : (univ.filter fun ω : Fin k → Fin m → Bool => G ≤ (dependent A ω).card) ⊆
      (univ.powersetCard G : Finset (Finset (Fin k))).biUnion fun T =>
        univ.filter fun ω : Fin k → Fin m → Bool => T ⊆ dependent A ω := by
    intro ω hω
    obtain ⟨T, h1, h2⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.1 hω).2
    exact Finset.mem_biUnion.2 ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, h2⟩,
      Finset.mem_filter.2 ⟨mem_univ _, h1⟩⟩
  calc _ ≤ (∑ T ∈ (univ.powersetCard G : Finset (Finset (Fin k))),
        (univ.filter fun ω : Fin k → Fin m → Bool => T ⊆ dependent A ω).card) * 2 ^ ((m-P)*G) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ T ∈ (univ.powersetCard G : Finset (Finset (Fin k))),
        (univ.filter fun ω : Fin k → Fin m → Bool => T ⊆ dependent A ω).card * 2 ^ ((m-P)*G) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _T ∈ (univ.powersetCard G : Finset (Finset (Fin k))), 2 ^ (m*k) :=
        Finset.sum_le_sum fun T hT' => hT T (Finset.mem_powersetCard.1 hT').2
    _ = (univ.powersetCard G : Finset (Finset (Fin k))).card * 2 ^ (m*k) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.sum_range_choose k]
        by_cases h : G ≤ k
        · exact Finset.single_le_sum (f := fun i => k.choose i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

end FiniteMath.SymmName
