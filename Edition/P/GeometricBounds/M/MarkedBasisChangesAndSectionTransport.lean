/- Reading edition
Establishes composition, inversion and base change for equivariant marked basis changes,
together with scaling of points and unique lifting of unmarked sections.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2 LaurentFiltrations

variable {R : Type} [CommRing R] {g n : ℕ}

private lemma value_smul4 (p : ℕ → R) (a : R) (y : R⸨X⸩) : nonpositiveCoeffPairing p (a • y) = a * nonpositiveCoeffPairing p y := by
  have hfin : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
    refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset fun l hl => ?_
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra hlt
    apply hl
    rw [HahnSeries.coeff_eq_zero_of_lt_order, zero_mul]
    omega
  simp only [nonpositiveCoeffPairing, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  exact (mul_finsum' _ _ hfin).symm

private lemma value_scaled_comp {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (p : ℕ → R) (y : R⸨X⸩) :
    nonpositiveCoeffPairing (fun j => (μ : R) ^ j * p j) (σ y) = nonpositiveCoeffPairing p y := by
  simp only [nonpositiveCoeffPairing, hσ]
  refine finsum_congr fun l => ?_
  have h : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * (μ : R) ^ l = 1 := by
    rw [zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.inv_mul]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h

private lemma SaturatedFiltration.IsWeightedScaling.f_eq_pow_smul {C C' : SaturatedFiltration R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.IsWeightedScaling μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (j : ℕ) : C'.f j = (μ : R) ^ j • σ (C.f j) := by
  ext k
  have h := h.2 j (k + j)
  simp only [SaturatedFiltration.c, add_sub_cancel_right] at h
  rw [h, HahnSeries.coeff_smul, hσ, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]
  ring

private lemma is_point_of_scaling {C C' : SaturatedFiltration R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.IsWeightedScaling μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) {p : ℕ → R} (hp : IsPoint2 C p) :
    IsPoint2 C' (fun j => (μ : R) ^ j * p j) := by
  refine ⟨by simp [hp.1], fun j hj => by show (μ : R) ^ j * p j = 0; rw [hp.2.1 j (h.1 ▸ hj), mul_zero], fun a b => ?_⟩
  rw [SaturatedFiltration.IsWeightedScaling.f_eq_pow_smul h hσ a, SaturatedFiltration.IsWeightedScaling.f_eq_pow_smul h hσ b, ← HahnSeries.C_mul_eq_smul,
    ← HahnSeries.C_mul_eq_smul]
  have hm : HahnSeries.C ((μ : R) ^ a) * σ (C.f a) * (HahnSeries.C ((μ : R) ^ b) * σ (C.f b)) =
      HahnSeries.C ((μ : R) ^ a * (μ : R) ^ b) * σ (C.f a * C.f b) := by
    rw [map_mul, map_mul]
    ring
  rw [hm, HahnSeries.C_mul_eq_smul, value_smul4, value_scaled_comp hσ, ← hp.2.2 a b]
  ring

private lemma PointedFiltration.scale_constraints_iff {M M' : PointedFiltration R g n} {μ : Rˣ} :
    M.IsWeightedScaling μ M' ↔ M.toSaturatedFiltration.IsWeightedScaling μ M'.toSaturatedFiltration ∧ ∀ i j, M'.val i j = (μ : R) ^ j * M.val i j := by
  constructor
  · rintro ⟨hg, he⟩
    refine ⟨⟨hg, fun j w => he (Sum.inl (j, w))⟩, fun i j => ?_⟩
    simpa [PointedFiltration.coordinate9, PointedFiltrationCoord.lossWeight] using he (Sum.inr (i, j))
  · rintro ⟨⟨hg, hc⟩, hWitness⟩
    refine ⟨hg, ?_⟩
    rintro (⟨j, w⟩ | ⟨i, j⟩)
    · exact hc j w
    · simpa [PointedFiltration.coordinate9, PointedFiltrationCoord.lossWeight] using hWitness i j

private lemma SaturatedFiltration.IsWeightedScaling.scale_unique {C C' C'' : SaturatedFiltration R g} {μ : Rˣ} (h' : C.IsWeightedScaling μ C')
    (h'' : C.IsWeightedScaling μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨hFPrime, hFDoublePrime⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext k
    have h1 := hc' j (k + j)
    have h2 := hFDoublePrime j (k + j)
    simp only [SaturatedFiltration.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' hFPrime
  subst hf
  rw [hg', hFPrime]

private lemma PointedFiltration.IsWeightedScaling.scale_unique {M M' M'' : PointedFiltration R g n} {μ : Rˣ} (h' : M.IsWeightedScaling μ M')
    (h'' : M.IsWeightedScaling μ M'') : M' = M'' := by
  obtain ⟨C', v'⟩ := M'
  obtain ⟨C'', v''⟩ := M''
  rw [PointedFiltration.scale_constraints_iff] at h' h''
  have hc : C' = C'' := SaturatedFiltration.IsWeightedScaling.scale_unique h'.1 h''.1
  subst hc
  have hWitness : v' = v'' := by
    funext i j
    exact (h'.2 i j).trans (h''.2 i j).symm
  subst hWitness
  rfl

private lemma laurent_smul_pow (a : R) (x : R⸨X⸩) (j : ℕ) : (a • x) ^ j = a ^ j • x ^ j := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_pow, map_pow]

private lemma laurent_smul_mem_subalgebra (A : Subalgebra R R⸨X⸩) (a : R) {x : R⸨X⸩} (hx : x ∈ A) : a • x ∈ A := by
  rw [← HahnSeries.C_mul_eq_smul]
  refine A.mul_mem ?_ hx
  have h : (algebraMap R R⸨X⸩ a) = HahnSeries.C a := by
    rw [HahnSeries.algebraMap_apply']
    simp
  exact h ▸ A.algebraMap_mem a

private lemma PointedFiltration.basisChange_refl (pl : PointEvaluationProperties2) (cells : CellDecomposition) {M : PointedFiltration R g n} (hM : M.IsStandard) :
    M.EquivariantBasisChanges M 1 AlgEquiv.refl := by
  refine ⟨⟨(cells.order_zero_constant_coeff.base2 R).1, ?_⟩, fun i j => ?_⟩
  · ext y
    simp
  · exact (((pl R g M.toSaturatedFiltration hM.1).2 (M.val i) (hM.2 i)).2.1 j).symm

private lemma PointedFiltration.exists_scaled_standard (pl : PointEvaluationProperties2) (cells : CellDecomposition) {M : PointedFiltration R g n} (hM : M.IsStandard) (μ : Rˣ) :
    ∃ M' Φ, M'.IsStandard ∧ M.IsWeightedScaling μ M' ∧ M.EquivariantBasisChanges M' μ Φ ∧ ∀ S, M.IsForm2 S → M'.IsForm2 S := by
  obtain ⟨C', Φ, hC', hPhiProp, hiso, hΦ, -, hN, hE⟩ := (cells.order_zero_constant_coeff.hReduce R g M.toSaturatedFiltration hM.1).2.2.2.2.1 μ
  have hWitness : (⟨C', fun i j => (μ : R) ^ j * M.val i j⟩ : PointedFiltration R g n).IsStandard :=
    ⟨hC', fun i => is_point_of_scaling hPhiProp hΦ (hM.2 i)⟩
  refine ⟨⟨C', fun i j => (μ : R) ^ j * M.val i j⟩, Φ, hWitness, PointedFiltration.scale_constraints_iff.2 ⟨hPhiProp, fun _ _ => rfl⟩,
    ⟨hiso, fun i j => ?_⟩, fun S hS => ⟨⟨hC', hE hS.1.2.1, hN hS.1.2.2.1, hPhiProp.1.trans hS.1.2.2.2⟩, hWitness⟩⟩
  change M.val i j = nonpositiveCoeffPairing (fun j => (μ : R) ^ j * M.val i j) (Φ (M.f j))
  rw [value_scaled_comp hΦ]
  exact (((pl R g _ hM.1).2 _ (hM.2 i)).2.1 j).symm

private lemma PointedFiltration.EquivariantBasisChanges.symm (pl : PointEvaluationProperties2) (cells : CellDecomposition) {M D : PointedFiltration R g n} (hM : M.IsStandard)
    (hD : D.IsStandard) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.EquivariantBasisChanges D μ Φ) : D.EquivariantBasisChanges M μ⁻¹ Φ.symm := by
  refine ⟨⟨(((cells.order_zero_constant_coeff.base2 R).2 μ).2 Φ h.1.1).1, ?_⟩, fun i j => ?_⟩
  · rw [← h.1.2, Subalgebra.map_map]
    ext y
    simp
  · have hy : Φ.symm (D.f j) ∈ M.ring := by
      have hf : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← h.1.2] at hf
      obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hf
      have : x = Φ.symm (D.f j) := by
        rw [← hxe]
        simp
      exact this ▸ hx
    have hF := (((pl R g M.toSaturatedFiltration hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toSaturatedFiltration μ Φ hD.1 h.1).2
      (D.val i) (hD.2 i) (h.2 i) _ hy
    rw [hF, AlgEquiv.apply_symm_apply, ((pl R g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i)).2.1 j]

private lemma PointedFiltration.EquivariantBasisChanges.isGeometricallyGood (pl : PointEvaluationProperties2) (cells : CellDecomposition) {M D : PointedFiltration R g n} (hM : M.IsStandard)
    (hD : D.IsStandard) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.EquivariantBasisChanges D μ Φ) (hg : M.IsGeometricallyGood) : D.IsGeometricallyGood := by
  intro L _ _ ρ
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨(), by simp⟩⟩
  · obtain ⟨Φ', hPhiIso2, hcomm⟩ := (((cells.order_zero_constant_coeff.base2 R).2 μ).2 Φ h.1.1).2.2.1 L ρ
    have hEquivariantBasisChanges := ((cells.order_zero_constant_coeff.hReduce R g M.toSaturatedFiltration hM.1).2.2.2.2.2.1 L ρ).2.2.2.2 D.toSaturatedFiltration μ Φ Φ'
      hD.1 h.1 hPhiIso2 hcomm
    have hic : IsIntegrallyClosed (M.toSaturatedFiltration.map ρ).ring := ((hg L ρ).1 ⟨(), by simp⟩).1
    change IsIntegrallyClosed (D.toSaturatedFiltration.map ρ).ring
    rw [← hEquivariantBasisChanges.2]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (M.toSaturatedFiltration.map ρ).ring).toRingEquiv
  · intro i j hij
    have hinj : Function.Injective (M.map ρ).val := ((hg L ρ).1 ⟨(), by simp⟩).2
    apply hinj
    change ρ ∘ M.val i = ρ ∘ M.val j
    change ρ ∘ D.val i = ρ ∘ D.val j at hij
    funext k
    simp only [Function.comp_apply, h.2 i k, h.2 j k]
    rw [← ((pl R g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ |>.2,
      ← ((pl R g D.toSaturatedFiltration hD.1).2 (D.val j) (hD.2 j)).2.2.2.2.1 L ρ |>.2, hij]

private lemma PointedFiltration.EquivariantBasisChanges.errorSubspace_of_basisChange (pl : PointEvaluationProperties2) {M D : PointedFiltration R g n} (hM : M.IsStandard)
    (hD : D.IsStandard) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.EquivariantBasisChanges D μ Φ) (hb : M.errorSubspace) : D.errorSubspace := by
  obtain ⟨T, hT, hTSpec⟩ := hb
  have hc := h.1.1 (-1) T (fun m hm => hT.2 m (by simpa using hm))
  refine ⟨(μ : R) • Φ T, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · have h1 : (-((1 : ℕ) : ℤ)) = -1 := by simp
    rw [HahnSeries.coeff_smul, h1, hc.2, smul_eq_mul, show T.coeff (-1) = 1 by simpa using hT.1, mul_one,
      ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one]
  · rw [HahnSeries.coeff_smul, hc.1 m (by simpa using hm), smul_zero]
  · rw [laurent_smul_pow, ← map_pow]
    refine laurent_smul_mem_subalgebra _ _ ?_
    rw [← h.1.2]
    exact Subalgebra.mem_map.2 ⟨_, (hTSpec j hj).1, rfl⟩
  · rw [laurent_smul_pow, ← map_pow, value_smul4,
      ← (((pl R g M.toSaturatedFiltration hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toSaturatedFiltration μ Φ hD.1 h.1).2
        (D.val i) (hD.2 i) (h.2 i) _ (hTSpec j hj).1, (hTSpec j hj).2 i, mul_zero]

private lemma PointedFiltration.EquivariantBasisChanges.trans (pl : PointEvaluationProperties2) (cells : CellDecomposition) {M D D' : PointedFiltration R g n}
    (hD : D.IsStandard) (hD' : D'.IsStandard) {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.EquivariantBasisChanges D μ Φ) (h' : D.EquivariantBasisChanges D' ν Ψ) :
    M.EquivariantBasisChanges D' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨⟨(((cells.order_zero_constant_coeff.base2 R).2 μ).2 Φ h.1.1).2.1 ν Ψ h'.1.1, ?_⟩, fun i j => ?_⟩
  · rw [← h'.1.2, ← h.1.2, Subalgebra.map_map]
    congr 1
  · have hy : Φ (M.f j) ∈ D.ring := by
      rw [← h.1.2]
      exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
    rw [h.2 i j, AlgEquiv.trans_apply]
    exact (((pl R g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 D'.toSaturatedFiltration ν Ψ hD'.1 h'.1).2
      (D'.val i) (hD'.2 i) (h'.2 i) _ hy

private lemma algEquiv_map_smul (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩) : Ψ (r • y) = r • Ψ y := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
  congr 1
  have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
    rw [HahnSeries.algebraMap_apply']
    simp
  rw [← h]
  exact Ψ.commutes r

private lemma PointedFiltration.IsGlobalSection.exists_step_of_scale (cells : CellDecomposition) {M M' D D' : PointedFiltration R g n} (hM : M.IsStandard)
    {μ : Rˣ} {S : Finset ℕ} {b : Fin (2 * g) → R} (hM' : M.IsWeightedScaling μ M') (hD' : D.IsWeightedScaling μ D')
    (hs : M.IsGlobalSection S b D) : ∃ b', M'.IsGlobalSection S b' D' := by
  obtain ⟨⟨⟨hBasic6, -, hRank9, -⟩, hN, hDetEq30⟩, hNormal3, Φ, ⟨hiso, hPhiComm⟩, hPhiSpec29⟩ := hs
  rw [PointedFiltration.scale_constraints_iff] at hM' hD'
  obtain ⟨C₁, residueChartPoly, -, hC₁, hResidueData, hResidueBound, -, -, -⟩ := (cells.order_zero_constant_coeff.hReduce R g M.toSaturatedFiltration hM.1).2.2.2.2.1 μ
  obtain ⟨D₁, hDiff, hDProperty, hDBound, hDAux, hDeriv, hDerivEq, hND, -⟩ :=
    (cells.order_zero_constant_coeff.hReduce R g D.toSaturatedFiltration hNormal3.1).2.2.2.2.1 μ
  obtain rfl := SaturatedFiltration.IsWeightedScaling.scale_unique hM'.1 hC₁
  obtain rfl := SaturatedFiltration.IsWeightedScaling.scale_unique hD'.1 hDBound
  have baseAction := cells.order_zero_constant_coeff.base2 R
  have hsymm := ((baseAction.2 μ).2 residueChartPoly hResidueData.1).1
  have h1 := ((baseAction.2 1).2 Φ hiso.1).2.1 μ hDiff hDAux.1
  have h2 := ((baseAction.2 μ⁻¹).2 residueChartPoly.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have hf := SaturatedFiltration.IsWeightedScaling.f_eq_pow_smul hM'.1 hResidueBound
  have hValEq4 : ∀ i, D'.val i = fun j => (μ : R) ^ j * D.val i j := fun i => funext (hD'.2 i)
  have hSubstEq3 : M'.subst_computed_inputs (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • residueChartPoly (M.subst_computed_inputs b) := by
    simp only [SaturatedFiltration.subst_computed_inputs, hf, map_add, map_sum, algEquiv_map_smul, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  have hRingMap : M'.ring.map (residueChartPoly.symm.trans (Φ.trans hDiff) : R⸨X⸩ →ₐ[R] R⸨X⸩) = D'.ring := by
    rw [← hDAux.2, ← hiso.2, ← hResidueData.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  have hSubstEq2 : (residueChartPoly.symm.trans (Φ.trans hDiff)) (M'.subst_computed_inputs fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [hSubstEq3, AlgEquiv.trans_apply, AlgEquiv.trans_apply, algEquiv_map_smul, AlgEquiv.symm_apply_apply,
      algEquiv_map_smul, hPhiSpec29, algEquiv_map_smul]
    ext k
    rw [HahnSeries.coeff_smul, hDeriv, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  have hDValid : D'.IsStandard := ⟨hDProperty, fun i => by rw [hValEq4 i]; exact is_point_of_scaling hD'.1 hDeriv (hNormal3.2 i)⟩
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, hDProperty, by rw [hD'.1.1, hRank9], residueChartPoly.symm.trans (Φ.trans hDiff), ⟨h2, hRingMap⟩, hSubstEq2⟩, hND hN,
      by rw [hDerivEq]; exact hDetEq30⟩, hDValid, residueChartPoly.symm.trans (Φ.trans hDiff), ⟨⟨h2, hRingMap⟩, fun i j => ?_⟩, hSubstEq2⟩
  · simp [hBasic6 h (hM'.1.1 ▸ hh)]
  · rw [hM'.2 i j, hf j, AlgEquiv.trans_apply, AlgEquiv.trans_apply, algEquiv_map_smul, AlgEquiv.symm_apply_apply,
      algEquiv_map_smul, algEquiv_map_smul, hValEq4 i, value_smul4, value_scaled_comp hDeriv, ← hPhiComm i j]

private lemma PointedFiltration.exists_unique_marked_section_lift (pl : PointEvaluationProperties2) (cells : CellDecomposition) {M : PointedFiltration R g n} (hg : 0 < g)
    (hM : M.IsStandard) (hs : IsUnit (small g : R)) {S : Finset ℕ} {b : Fin (2 * g) → R} {C' : SaturatedFiltration R g}
    (hC : M.toSaturatedFiltration.IsGlobalSection S b C') : ∃! p, M.IsGlobalSection S b ⟨C', p⟩ := by
  obtain ⟨hMPos16, hMp⟩ := hM
  have hC' := hC
  obtain ⟨⟨-, hStd, -, frameZero, hFrame, hFnNe⟩, -, -⟩ := hC'
  have h2g : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have baseAction := cells.order_zero_constant_coeff.base2 R
  have hsymm := (((baseAction.2 1).2 frameZero hFrame.1).1)
  have hmonic : IsMonicPole (2 * g) (M.subst_computed_inputs b) := by
    have hy : M.subst_computed_inputs b = frameZero.symm (single (-(2 * g : ℕ) : ℤ) 1) := by
      rw [← hFnNe, AlgEquiv.symm_apply_apply]
    have hz : ∀ m < (-(2 * g : ℕ) : ℤ), (single (-(2 * g : ℕ) : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
      simp only [HahnSeries.coeff_single]
      split_ifs with h
      · omega
      · rfl
    have h1 := hsymm _ _ hz
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hy, h1.2]
      simp
    · rw [hy]
      exact h1.1 m hm
  obtain ⟨rootData, -, huniq⟩ := cells.order_zero_constant_coeff.root R (2 * g) (M.subst_computed_inputs b) (by omega) h2g hmonic
  have hPlCell := fun i => ((pl R g M.toSaturatedFiltration hMPos16).2 (M.val i) (hMp i)).2.2.2.2.2 C' 1 frameZero hStd hFrame
  choose p hp hpu using fun i => (hPlCell i).1
  refine ⟨p, ⟨hC, ⟨hStd, fun i => (hp i).1⟩, frameZero, ⟨hFrame, fun i j => (hp i).2 j⟩, hFnNe⟩, ?_⟩
  rintro q ⟨-, hqv, hQMonic, hInvData, hInvSpec3⟩
  have e1 := huniq hQMonic ⟨hInvData.1.1, hInvSpec3⟩
  have e0 := huniq frameZero ⟨hFrame.1, hFnNe⟩
  have e : hQMonic = frameZero := e1.trans e0.symm
  subst e
  funext i
  exact hpu i (q i) ⟨hqv.2 i, hInvData.2 i⟩

private lemma PointedFiltration.EquivariantBasisChanges.map (pl : PointEvaluationProperties2) (cells : CellDecomposition) {M D : PointedFiltration R g n} (hM : M.IsStandard)
    (hD : D.IsStandard) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.EquivariantBasisChanges D μ Φ) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (M.map ρ).EquivariantBasisChanges (D.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨hMPos16, -⟩ := hM
  obtain ⟨hDLeft, hDRight⟩ := hD
  obtain ⟨Φ', hPhiIso2, hcomm⟩ := (((cells.order_zero_constant_coeff.base2 R).2 μ).2 Φ h.1.1).2.2.1 R' ρ
  have hEquivariantBasisChanges := ((cells.order_zero_constant_coeff.hReduce R g M.toSaturatedFiltration hMPos16).2.2.2.2.2.1 R' ρ).2.2.2.2 D.toSaturatedFiltration μ Φ Φ' hDLeft
    h.1 hPhiIso2 hcomm
  refine ⟨Φ', ⟨hEquivariantBasisChanges, fun i j => ?_⟩, hcomm⟩
  show ρ (M.val i j) = nonpositiveCoeffPairing (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
  rw [hcomm, (((pl R g D.toSaturatedFiltration hDLeft).2 (D.val i) (hDRight i)).2.2.2.2.1 R' ρ).2, h.2 i j]

private lemma PointedFiltration.isStandard_map (pl : PointEvaluationProperties2) (cells : CellDecomposition) {M : PointedFiltration R g n} (hM : M.IsStandard)
    {R' : Type} [CommRing R'] (ρ : R →+* R') : (M.map ρ).IsStandard := by
  obtain ⟨hC, hp⟩ := hM
  exact ⟨((cells.order_zero_constant_coeff.hReduce R g M.toSaturatedFiltration hC).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toSaturatedFiltration hC).2 (M.val i) (hp i)).2.2.2.2.1 R' ρ).1⟩

private lemma SaturatedFiltration.substComputed_map (C : SaturatedFiltration R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).subst_computed_inputs (ρ ∘ b) = (C.subst_computed_inputs b).map ρ := by
  ext k
  simp [SaturatedFiltration.subst_computed_inputs, SaturatedFiltration.map, HahnSeries.map]

private lemma PointedFiltration.IsGlobalSection.map (pl : PointEvaluationProperties2) (cells : CellDecomposition) {M D : PointedFiltration R g n} (hM : M.IsStandard)
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hs : M.IsGlobalSection S b D) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (M.map ρ).IsGlobalSection S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨hBasic6, hNormal3, hRank9, -⟩, hN, hDetEq30⟩, hValEq4, Φ, hiso, hPhiSpec29⟩ := hs
  obtain ⟨Φ', hEquivariantBasisChanges, hcomm⟩ := PointedFiltration.EquivariantBasisChanges.map pl cells hM hValEq4 hiso ρ
  rw [map_one] at hEquivariantBasisChanges
  have hD := (cells.order_zero_constant_coeff.hReduce R g D.toSaturatedFiltration hNormal3).2.2.2.2.2.1 R' ρ
  have hSubstEq3 : Φ' ((M.map ρ).toSaturatedFiltration.subst_computed_inputs (ρ ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [show (M.map ρ).toSaturatedFiltration = M.toSaturatedFiltration.map ρ from rfl, SaturatedFiltration.substComputed_map, hcomm, hPhiSpec29]
    ext k
    simp [HahnSeries.map, HahnSeries.coeff_single]
  refine ⟨⟨⟨fun h hh => ?_, hD.1, hRank9, Φ', hEquivariantBasisChanges.1, hSubstEq3⟩, hD.2.2.1 hN, ?_⟩,
    PointedFiltration.isStandard_map pl cells hValEq4 ρ, Φ', hEquivariantBasisChanges, hSubstEq3⟩
  · show ρ (b h) = 0
    rw [hBasic6 h hh, map_zero]
  · show IsUnit (D.toSaturatedFiltration.map ρ).base_scale_input
    rw [hD.2.1]
    exact hDetEq30.map ρ

theorem marked_basis_change_properties : MarkedBasisChangeReduction := by
  intro theory pl R _ g n M hg hM
  have cells := theory.cells
  refine ⟨PointedFiltration.basisChange_refl pl cells hM, PointedFiltration.exists_scaled_standard pl cells hM, fun _ _ _ => PointedFiltration.IsWeightedScaling.scale_unique,
    fun D μ Φ hD h => ⟨PointedFiltration.EquivariantBasisChanges.symm pl cells hM hD h, PointedFiltration.EquivariantBasisChanges.isGeometricallyGood pl cells hM hD h,
      PointedFiltration.EquivariantBasisChanges.errorSubspace_of_basisChange pl hM hD h, fun D' ν Ψ hD' h' => PointedFiltration.EquivariantBasisChanges.trans pl cells hD hD' h h'⟩,
    fun _ _ _ _ _ _ hM' hD' hs => PointedFiltration.IsGlobalSection.exists_step_of_scale cells hM hM' hD' hs,
    fun hs _ _ _ hC => PointedFiltration.exists_unique_marked_section_lift pl cells hg hM hs hC,
    fun R' _ ρ => ⟨PointedFiltration.isStandard_map pl cells hM ρ, fun _ _ _ hs => PointedFiltration.IsGlobalSection.map pl cells hM hs ρ,
      fun D μ Φ hD h => (PointedFiltration.EquivariantBasisChanges.map pl cells hM hD h ρ).imp fun _ h => h.1⟩⟩

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
