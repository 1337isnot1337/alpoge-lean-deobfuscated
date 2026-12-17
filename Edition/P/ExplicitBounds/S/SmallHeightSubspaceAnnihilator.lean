/- Reading edition
Constructs a nonzero vector annihilating a proper subspace from signed minors of a
basis. Its absolute log projective height is at most the subspace height, which is
the same height of the wedge of the basis. The names
`affine_height_eq_log_mul_height_div` and `subspaceAffineHeight` state projective
height facts, not affine height.
-/

import P.ExplicitBounds.S.SubspaceTheoremReductionStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix Height

theorem nonarch_sup_has_finite_mul_support {K ι : Type} [Field K] [AdmissibleAbsValues K]
    [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x
        i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin : ∀ i : {j // x j ≠ 0}, (Function.mulSupport fun v :
      AdmissibleAbsValues.nonarchAbsVal (K := K) ↦ v.val (x i)).Finite :=
    fun i => AdmissibleAbsValues.hasFiniteMulSupport i.2
  refine (Set.finite_iUnion hfin).subset fun v hMemMulSupport => ?_
  rw [Function.mem_mulSupport] at hMemMulSupport
  rw [Set.mem_iUnion]
  by_contra hNonzero
  have h : ∀ i : {j // x j ≠ 0}, v.val (x i) = 1 := fun i => by
    by_contra h1
    exact hNonzero ⟨i, h1⟩
  apply hMemMulSupport
  refine le_antisymm (ciSup_le fun j => ?_) (Finite.le_ciSup_of_le i₀ (h ⟨i₀, hi₀⟩).ge)
  rcases eq_or_ne (x j) 0 with hj | hj
  · rw [hj, v.val.map_zero]
    exact zero_le_one
  · exact (h ⟨j, hj⟩).le

theorem mul_height_le_of_local_sup_le {K ι ι' : Type} [Field K] [AdmissibleAbsValues K] [Finite ι]
    [Finite ι'] {x : ι' → K} {y : ι → K} (hy : y ≠ 0) (hx : x ≠ 0)
    (H : ∀ v : AbsoluteValue K ℝ, ⨆ i, v (y i) ≤ ⨆ j, v (x j)) : mulHeight y ≤ mulHeight x := by
  have : Nonempty ι := (Function.ne_iff.mp hy).nonempty
  rw [mulHeight_eq hy, mulHeight_eq hx]
  gcongr
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ H v
  · exact finprod_le_finprod₀ (nonarch_sup_has_finite_mul_support hy)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (nonarch_sup_has_finite_mul_support hx) fun v ↦ H v.val

theorem affine_height_eq_log_mul_height_div {K : Type} [Field K] [NumberField K] {n : ℕ} {x : Fin n → K}
    (hx : x ≠ 0) : absoluteLogProjectiveHeight x = Real.log (mulHeight x) / (Module.finrank ℚ K : ℝ) := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem wedge_apply_eq_minor_det {K : Type} [Field K] {n k : ℕ} (u : Fin k → Fin n → K)
    (I : Finset (Fin n)) (hI : I.card = k) :
    wedge2 u (fixedCardSubsetEquivFin n k ⟨I, hI⟩) =
      (Matrix.of fun a b => u b (I.orderEmbOfFin hI a)).det := by
  simp only [wedge2, minorIndices, Equiv.symm_apply_apply]

theorem exists_nonzero_minor_of_linear_independent {K : Type} [Field K] {n k : ℕ} {u : Fin k → Fin n → K}
    (hu : LinearIndependent K u) :
    ∃ (I : Finset (Fin n)) (hI : I.card = k),
      (Matrix.of fun a b => u b (I.orderEmbOfFin hI a)).det ≠ 0 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin k) K, M = Matrix.of fun i b => u b i := ⟨_, rfl⟩
  have hrk : M.rank = k := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
    have hT : Mᵀ.row = u := by
      subst hM
      rfl
    rw [hT, finrank_span_eq_card hu, Fintype.card_fin]
  obtain ⟨κ, a, ha, hSpanRows, hli⟩ : ∃ (κ : Type) (a : κ → Fin n), Function.Injective a ∧
      Submodule.span K (Set.range (M.row ∘ a)) = Submodule.span K (Set.range M.row) ∧
      LinearIndependent K (M.row ∘ a) := exists_linearIndependent' K M.row
  have : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, hSpanRows, ← Matrix.rank_eq_finrank_span_row, hrk]
  have hI : (Finset.univ.image a).card = k := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hcard]
  refine ⟨Finset.univ.image a, hI, ?_⟩
  have hr : ∀ t, ∃ c, a c = (Finset.univ.image a).orderEmbOfFin hI t := fun t => by
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp ((Finset.univ.image a).orderEmbOfFin_mem hI t)
    exact ⟨c, hc⟩
  choose σ hσ using hr
  have hσi : Function.Injective σ := fun t t' h =>
    ((Finset.univ.image a).orderEmbOfFin hI).injective (by rw [← hσ t, ← hσ t', h])
  have hrows : LinearIndependent K
      (Matrix.of fun t b => u b ((Finset.univ.image a).orderEmbOfFin hI t)).row := by
    have h := hli.comp σ hσi
    convert h using 1
    funext t b
    subst hM
    show u b _ = u b (a (σ t))
    rw [hσ t]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem exists_annihilator_signed_minors {K : Type} [Field K] {n k : ℕ}
    (u : Fin k → Fin n → K) (hu : LinearIndependent K u) (hk : k < n) :
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ b, y ⬝ᵥ u b = 0) ∧ wedge2 u ≠ 0 ∧
      ∀ m, y m = 0 ∨ ∃ J, y m = wedge2 u J ∨ y m = -wedge2 u J := by
  classical
  obtain ⟨I, hI, hMinorDetNeZero⟩ := exists_nonzero_minor_of_linear_independent hu
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra! h
    have h' := congrArg Finset.card (Finset.eq_univ_of_forall h)
    rw [hI, Finset.card_univ, Fintype.card_fin] at h'
    omega
  have hI' : (insert j I).card = k + 1 := by rw [Finset.card_insert_of_notMem hj, hI]
  obtain ⟨e, he⟩ : ∃ e, e = (insert j I).orderEmbOfFin hI' := ⟨_, rfl⟩
  have hEMemInsert : ∀ i, e i ∈ insert j I := fun i => by
    rw [he]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hMinorMatrixEq : ∀ (i : Fin (k + 1)) (S : Finset (Fin n)) (hS : S.card = k),
      (∀ a, e (i.succAbove a) ∈ S) →
      (Matrix.of fun a b => u b (e (i.succAbove a))) =
        Matrix.of fun a b => u b (S.orderEmbOfFin hS a) := by
    intro i S hS hmem
    have h := Finset.orderEmbOfFin_unique hS hmem (e.strictMono.comp (Fin.strictMono_succAbove i))
    ext a b
    simp only [Matrix.of_apply]
    rw [show e (i.succAbove a) = S.orderEmbOfFin hS a from congrFun h a]
  obtain ⟨c, hc⟩ : ∃ c : Fin (k + 1) → K, ∀ i,
      c i = (-1) ^ (i : ℕ) * (Matrix.of fun a b => u b (e (i.succAbove a))).det :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n → K, y = fun m => ∑ i, if e i = m then c i else 0 :=
    ⟨_, rfl⟩
  have hYE : ∀ i, y (e i) = c i := fun i => by
    rw [hy]
    simp [e.injective.eq_iff]
  have hy0 : ∀ m, m ∉ Set.range e → y m = 0 := fun m hm => by
    rw [hy]
    exact Finset.sum_eq_zero fun i _ => if_neg fun h => hm ⟨i, h⟩
  have hDotProductEq : ∀ z : Fin n → K, y ⬝ᵥ z = ∑ i, c i * z (e i) := fun z => by
    rw [hy]
    simp only [dotProduct, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ : j ∈ Set.range e := by
      rw [he, Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_self j I
    have hmem : ∀ a, e (i₀.succAbove a) ∈ I := fun a => by
      have h2 : e (i₀.succAbove a) ≠ j := by
        rw [← hi₀]
        exact fun h => Fin.succAbove_ne i₀ a (e.injective h)
      rcases Finset.mem_insert.mp (hEMemInsert (i₀.succAbove a)) with h | h
      · exact absurd h h2
      · exact h
    have hNonzero : y (e i₀) ≠ 0 := by
      rw [hYE, hc, hMinorMatrixEq i₀ I hI hmem]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hMinorDetNeZero
    exact fun h => hNonzero (by rw [h]; rfl)
  · intro b₀
    rw [hDotProductEq]
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (k + 1)) (Fin (k + 1)) K,
        B = Matrix.of fun r col => (Fin.cons (u b₀) u : Fin (k + 1) → Fin n → K) col (e r) :=
      ⟨_, rfl⟩
    have hB0 : B.det = 0 :=
      Matrix.det_zero_of_column_eq (Fin.succ_ne_zero b₀).symm fun r => by simp [hB]
    rw [Matrix.det_succ_column_zero] at hB0
    rw [← hB0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : B.submatrix i.succAbove Fin.succ =
        Matrix.of fun a b => u b (e (i.succAbove a)) := by
      ext a b
      simp [hB]
    rw [hsub, hc]
    simp only [hB, Matrix.of_apply, Fin.cons_zero]
    ring
  · intro h
    apply hMinorDetNeZero
    rw [← wedge_apply_eq_minor_det u I hI, h]
    rfl
  · intro m
    by_cases hm : m ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hm
      right
      have hS : ((insert j I).erase (e i)).card = k := by
        rw [Finset.card_erase_of_mem (hEMemInsert i), hI', Nat.add_sub_cancel]
      refine ⟨fixedCardSubsetEquivFin n k ⟨_, hS⟩, ?_⟩
      have hmem : ∀ a, e (i.succAbove a) ∈ (insert j I).erase (e i) := fun a =>
        Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne i a (e.injective h), hEMemInsert _⟩
      rw [hYE, hc, hMinorMatrixEq i _ hS hmem, ← wedge_apply_eq_minor_det]
      rcases neg_one_pow_eq_or K (i : ℕ) with h | h <;> simp [h]
    · exact Or.inl (hy0 m hm)

theorem exists_annihilator_height_le : OrthogonalVectorSmallHeight := by
  intro n K _ _ T hT
  have hk : Module.finrank K T < n := by
    have h := Submodule.finrank_lt hT
    rwa [Module.finrank_fin_fun] at h
  have hu : LinearIndependent K (subspaceBasis T) :=
    (Module.finBasisOfFinrankEq K T rfl).linearIndependent.map' T.subtype T.ker_subtype
  obtain ⟨y, hy, hYOrthogonal, hω, hCoordSignedMinor⟩ := exists_annihilator_signed_minors (subspaceBasis T) hu hk
  refine ⟨y, hy, fun z hz => ?_, ?_⟩
  · have hz' : z = ∑ i, ((Module.finBasisOfFinrankEq K T rfl).repr ⟨z, hz⟩ i) • subspaceBasis T i := by
      have h := congrArg Subtype.val ((Module.finBasisOfFinrankEq K T rfl).sum_repr ⟨z, hz⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h.symm
    rw [hz', dotProduct_sum]
    simp [dotProduct_smul, hYOrthogonal]
  · unfold subspaceAffineHeight
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [affine_height_eq_log_mul_height_div hy, affine_height_eq_log_mul_height_div hω]
    refine div_le_div_of_nonneg_right (Real.log_le_log (mulHeight_pos _) ?_) (Nat.cast_nonneg _)
    refine mul_height_le_of_local_sup_le hy hω fun v => ciSup_le fun m => ?_
    rcases hCoordSignedMinor m with h | ⟨J, h | h⟩
    · rw [h, map_zero]
      exact Real.iSup_nonneg_of_nonnegHomClass v _
    · rw [h]
      exact Finite.le_ciSup_of_le J le_rfl
    · rw [h, v.map_neg]
      exact Finite.le_ciSup_of_le J le_rfl

end ArithBounds.SubspaceTheorem2
