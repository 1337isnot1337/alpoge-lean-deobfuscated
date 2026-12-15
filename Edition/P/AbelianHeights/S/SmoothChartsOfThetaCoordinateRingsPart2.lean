/- Reading edition
Controls transcendence degree of localized theta coordinate algebras and shows that after
inverting a suitable integer multiple the chart rings become smooth over their generic
presentations.
-/

module
public import P.AbelianHeights.T.ThetaConeCharacterLocalizationsPart2
public import P.AbelianHeights.T.ThetaFiberChartDerivations
public import P.AbelianHeights.T.ThetaGradedPieceRankAndDerivations
public import P.Arithmetic.C.ChartSmoothnessFromDualDerivations
public import P.Arithmetic.G.GradedRankGrowthAndChartDimension
public import P.Arithmetic.C.ChartBaseChangeAndSmoothnessDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct

variable {g M : ℕ}

theorem trdeg_localization_away2 {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {a : A} (ha : a ≠ 0) :
    Algebra.trdeg ℚ (Localization.Away a) = Algebra.trdeg ℚ A := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have := (faithfulSMul_iff_algebraMap_injective A (Localization.Away a)).2 (IsLocalization.injective _ hle)
  have : FaithfulSMul ℚ A := (faithfulSMul_iff_algebraMap_injective ℚ A).2 (algebraMap ℚ A).injective
  have := IsLocalization.isAlgebraic (Localization.Away a) (Submonoid.powers a)
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hle
  have h0 : Algebra.trdeg A (Localization.Away a) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq ℚ A (A := Localization.Away a), h0, add_zero]

theorem frameDet_repeated_eq_zero {M : ℕ} (f : Frame g M) {i j : ExtendedSymmetricIndex g} (hij : i ≠ j) :
    normalizedJacobian (Function.update (fun s => thetaGenerator M (f s)) i (thetaGenerator M (f j))) = 0 := by
  rw [normalizedJacobian, holomorphicAlgebra.jacobianDet6, Matrix.det_zero_of_row_eq hij]
  · simp
  · funext t
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hij.symm]

theorem derivation_preserves_range {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    {h : SiegelChartAlgebra g} (hh : h ∈ thetaJacobianAlgebra g M)
    (hB : ∀ x : ThetaFiberFractionField g, x ∈ (algebraMap B (ThetaFiberFractionField g)).range ↔
      ∃ (m : ℕ) (F : SiegelChartAlgebra g), F ∈ thetaJacobianAlgebra g M ∧ x * baseToFiberField g h ^ m = baseToFiberField g F)
    (f : Frame g M) (i : ExtendedSymmetricIndex g) (E : Derivation ℂ (ThetaFiberFractionField g) (ThetaFiberFractionField g))
    (hE : ∀ F : SiegelChartAlgebra g, E (baseToFiberField g F) =
      baseToFiberField g (normalizedJacobian (Function.update (fun s => thetaGenerator M (f s)) i F)))
    {x : ThetaFiberFractionField g} (hx : x ∈ (algebraMap B (ThetaFiberFractionField g)).range) :
    E x ∈ (algebraMap B (ThetaFiberFractionField g)).range := by
  obtain ⟨m, F, hF, hxF⟩ := (hB x).1 hx
  set J : SiegelChartAlgebra g → SiegelChartAlgebra g := fun G => normalizedJacobian (Function.update (fun s => thetaGenerator M (f s)) i G)
  have h1 := congrArg E hxF
  rw [Derivation.leibniz, Derivation.leibniz_pow, hE, hE, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul] at h1
  refine (hB _).2 ⟨m + m, J F * h ^ m - (m : SiegelChartAlgebra g) * F * h ^ (m - 1) * J h, ?_, ?_⟩
  · exact sub_mem (mul_mem (normalized_jacobian_mem_algebra hF f i) (pow_mem hh m))
      (mul_mem (mul_mem (mul_mem (Subalgebra.natCast_mem _ m) hF) (pow_mem hh _))
        (normalized_jacobian_mem_algebra hh f i))
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hxF]
    linear_combination baseToFiberField g h ^ m * h1

theorem trdeg_le_of_localization_presentation {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] [Algebra ℚ B]
    (hinj : Function.Injective (algebraMap B (ThetaFiberFractionField g))) {h : SiegelChartAlgebra g} (hh : h ∈ thetaJacobianAlgebra g M)
    (hh₀ : h ≠ 0) (hB : ∀ b : B, ∃ (m : ℕ) (F : SiegelChartAlgebra g), F ∈ thetaJacobianAlgebra g M ∧
      algebraMap B (ThetaFiberFractionField g) b * baseToFiberField g h ^ m = baseToFiberField g F) :
    Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ (thetaJacobianAlgebra g M) := by
  let h' : thetaJacobianAlgebra g M := ⟨h, hh⟩
  have hh' : h' ≠ 0 := fun e => hh₀ (congrArg Subtype.val e)
  let φ : thetaJacobianAlgebra g M →+* ThetaFiberFractionField g := (baseToFiberField g).toRingHom.comp (thetaJacobianAlgebra g M).val.toRingHom
  have hφ : Function.Injective φ := base_to_fiber_field_injective.comp Subtype.val_injective
  have hPhiNe : φ h' ≠ 0 := (map_ne_zero_iff φ hφ).2 hh'
  have hunit : ∀ s : Submonoid.powers h', IsUnit (φ s) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow φ h' n).symm ▸ (hPhiNe.isUnit.pow n)
  let L := Localization.Away h'
  let ψ : L →+* ThetaFiberFractionField g := IsLocalization.lift (M := Submonoid.powers h') hunit
  have hle : Submonoid.powers h' ≤ nonZeroDivisors (thetaJacobianAlgebra g M) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh'
  have hL : Function.Injective (algebraMap (thetaJacobianAlgebra g M) L) := IsLocalization.injective L hle
  have hψ : Function.Injective ψ := (IsLocalization.lift_injective_iff hunit).2 fun x y =>
    ⟨fun e => congrArg φ (hL e), fun e => congrArg _ (hφ e)⟩
  let psiAlgHom : L →ₐ[ℚ] ThetaFiberFractionField g := ψ.toRatAlgHom
  have hmem : ∀ b : B, (algebraMap B (ThetaFiberFractionField g)).toRatAlgHom b ∈ psiAlgHom.range := by
    intro b
    obtain ⟨m, F, hF, hbF⟩ := hB b
    let s : Submonoid.powers h' := ⟨h' ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' L (⟨F, hF⟩ : thetaJacobianAlgebra g M) s, ?_⟩
    have hs := congrArg ψ (IsLocalization.mk'_spec L (⟨F, hF⟩ : thetaJacobianAlgebra g M) s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hs
    have hPhiPow : φ (s : thetaJacobianAlgebra g M) = φ h' ^ m := map_pow φ h' m
    rw [hPhiPow] at hs
    refine mul_right_cancel₀ (pow_ne_zero m hPhiNe) ?_
    exact hs.trans hbF.symm
  calc Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ psiAlgHom.range :=
        trdeg_le_of_injective (((algebraMap B (ThetaFiberFractionField g)).toRatAlgHom).codRestrict _ hmem)
          fun a b e => hinj (congrArg Subtype.val e)
    _ = Algebra.trdeg ℚ L := (AlgEquiv.ofInjective psiAlgHom hψ).trdeg_eq.symm
    _ = Algebra.trdeg ℚ (thetaJacobianAlgebra g M) := trdeg_localization_away2 hh'

theorem adjoinInv_le_adjoinInv_mul {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) : adjoinInverse K h ≤ adjoinInverse K ((N : R) * h) := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  have e : (algebraMap R K h)⁻¹ = algebraMap R K (N : R) * (algebraMap R K ((N : R) * h))⁻¹ := by
    rw [map_mul, map_natCast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [SetLike.mem_coe, e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)

theorem exists_pow_mul_mem_adjoinInv {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) {t : K} (ht : t ∈ adjoinInverse K ((N : R) * h)) : ∃ k : ℕ, t * (N : K) ^ k ∈ adjoinInverse K h := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, ?_⟩
    have e : x * (N : K) ^ 1 = (algebraMap R K h)⁻¹ := by
      rw [hx, pow_one, map_mul, map_natCast, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [e]
    exact Algebra.subset_adjoin rfl
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : (x + z) * (N : K) ^ (k + l) = x * (N : K) ^ k * (N : K) ^ l + z * (N : K) ^ l * (N : K) ^ k := by
      ring
    have hNMem : (N : K) ∈ adjoinInverse K h := by
      rw [← map_natCast (algebraMap R K)]
      exact Subalgebra.algebraMap_mem _ _
    rw [e]
    exact add_mem (mul_mem hk (pow_mem hNMem l)) (mul_mem hl (pow_mem hNMem k))
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : x * z * (N : K) ^ (k + l) = x * (N : K) ^ k * (z * (N : K) ^ l) := by ring
    rw [e]
    exact mul_mem hk hl

theorem fraction_map_algebra_map (F : SiegelChartAlgebra g) :
    baseFractionToFiberField g (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F) = baseToFiberField g F :=
  IsFractionRing.lift_algebraMap _ _

theorem lift_intCombination {κ : Type} [Fintype κ] (n : κ → ℤ) (F : κ → SiegelChartAlgebra g) :
    baseFractionToFiberField g (∑ i, (n i : FunctionField3 g) * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (F i)) =
      baseToFiberField g (∑ i, (n i : SiegelChartAlgebra g) * F i) := by
  have e : (∑ i, (n i : FunctionField3 g) * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (F i)) =
      algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) (∑ i, (n i : SiegelChartAlgebra g) * F i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    rfl
  exact (congrArg (baseFractionToFiberField g) e).trans (IsFractionRing.lift_algebraMap _ _)

theorem lift_natCast_mul (c : ℕ) (F : SiegelChartAlgebra g) :
    baseFractionToFiberField g ((c : FunctionField3 g) * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F) = c * baseToFiberField g F := by
  have e : (c : FunctionField3 g) * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F =
      algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) ((c : SiegelChartAlgebra g) * F) := by
    rw [map_mul, map_natCast]
    rfl
  exact (congrArg (baseFractionToFiberField g) e).trans ((IsFractionRing.lift_algebraMap _ _).trans (by simp))

theorem ThetaConeRealization.finiteType_chart (T : ThetaConeRealization g M) (N : ℕ) (k : Fin T.r) :
    Algebra.FiniteType ℤ (T.CharacterLocalization N k) := by
  have : Algebra.FiniteType ℤ T.cone.CoordinateRing3 := inferInstance
  have : Algebra.FiniteType T.cone.CoordinateRing3 (T.CharacterLocalization N k) := by
    unfold ThetaConeRealization.CharacterLocalization adjoinInverse
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  exact Algebra.FiniteType.trans (S := T.cone.CoordinateRing3) inferInstance inferInstance

theorem ThetaCoefficientRingData.smooth_of_presentation {c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] (hM : 0 < M) (h2 : 2 ∣ M) (ht : thetaJacobianTrdegBound g M) (T : ThetaCoefficientRingData g M c B)
    {h : SiegelChartAlgebra g} (hh : h ∈ thetaJacobianAlgebra g M) (hh₀ : h ≠ 0)
    (hB : ∀ x : ThetaFiberFractionField g, x ∈ (algebraMap B (ThetaFiberFractionField g)).range ↔
      ∃ (m : ℕ) (F : SiegelChartAlgebra g), F ∈ thetaJacobianAlgebra g M ∧ x * baseToFiberField g h ^ m = baseToFiberField g F)
    (W : Frame g M → B) (hW : ∀ f, algebraMap B (ThetaFiberFractionField g) (W f) = baseToFiberField g (frameJacobianForm M f))
    (hSpanTop7 : Ideal.span (Set.range W) = ⊤) (P : ChartDerivationData B (ThetaCharacteristic g M) g (fiberTheta M))
    (hP : ∀ j f, P.deriv j f = fiberFieldDerivation j f) :
    isChartwiseSmooth B (fiberTheta (g := g) M) ∧ ∀ a, P.DerivationsDetectDifferentials a := by
  have hBK : Function.Injective (algebraMap B (ThetaFiberFractionField g)) := T.injective
  have : FaithfulSMul B (ThetaFiberFractionField g) := (faithfulSMul_iff_algebraMap_injective _ _).2 hBK
  have hW' : ∀ f : Frame g M, baseToFiberField g (frameJacobianForm M f) ∈ (algebraMap B (ThetaFiberFractionField g)).range :=
    fun f => ⟨W f, hW f⟩
  have hTrdegLe : Algebra.trdeg ℚ B ≤ Fintype.card (ExtendedSymmetricIndex g) :=
    (trdeg_le_of_localization_presentation hBK hh hh₀ fun b => (hB _).1 ⟨b, rfl⟩).trans ht
  have htc : ∀ a, Algebra.trdeg B (chart2 B (fiberTheta (g := g) M) a) ≤ g := fun a =>
    chart_trdeg_le_of_rank_growth (C := (M ^ 2) ^ g) (fiber_theta_ne_zero M) (fun m hm => by
      have := T.rank_gradedPiece_le hM h2 hm
      rwa [mul_pow, mul_comm] at this) a
  have H : ∀ a, Algebra.Smooth B (chart2 B (fiberTheta (g := g) M) a) ∧ P.DerivationsDetectDifferentials a := by
    intro a
    choose E hEF hChartClosed using fun (l : Frame g M) (i : ExtendedSymmetricIndex g) => T.exists_derivation_chart_integral hM h2 hW' l i a
    refine P.smooth_and_derivations_detect_differentials (fiber_theta_ne_zero M) a (fun l s => T.null (l s)) W hSpanTop7
      (fun l i => (E l i).restrictScalars ℚ) ?_ ?_ (fun l i b => hChartClosed l i b) hTrdegLe (htc a)
    · intro l i j
      simp only [Derivation.coe_restrictScalars, T.mapNull, hEF]
      split_ifs with hij
      · subst hij
        rw [Function.update_eq_self, hW]
        rfl
      · rw [frameDet_repeated_eq_zero l hij, map_zero]
    · intro l i b
      exact derivation_preserves_range hh hB l i (E l i) (hEF l i) ⟨b, rfl⟩
  exact ⟨fun a => (H a).1, fun a => (H a).2⟩

theorem smooth_after_inverting_integer {R K ι : Type} [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
    [Algebra R K] [Finite ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    (hs : isChartwiseSmooth (rationalization (adjoinInverse K h) K) y) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ N : ℕ, 0 < N → N₁ ∣ N → isChartwiseSmooth (adjoinInverse K ((N : R) * h)) y := by
  classical
  have := Fintype.ofFinite ι
  have := (faithfulSMul_iff_algebraMap_injective (adjoinInverse K h) K).2 fun a b e => Subtype.ext e
  have : Algebra.FiniteType R (adjoinInverse K h) := by
    unfold adjoinInverse
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : IsNoetherianRing (adjoinInverse K h) := Algebra.FiniteType.isNoetherianRing R _
  have : IsScalarTower (adjoinInverse K h) (rationalization (adjoinInverse K h) K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose a ha H using fun c => chart_smooth_after_inverting_one (B := adjoinInverse K h) (B' := rationalization (adjoinInverse K h) K)
    (Algebra.algebraMapSubmonoid (adjoinInverse K h) (nonZeroDivisors ℤ)) y c (hs c)
  choose n hn hna using ha
  refine ⟨∏ c, (n c).natAbs, Finset.prod_pos fun c _ => Int.natAbs_pos.2 (nonZeroDivisors.ne_zero (hn c)), ?_⟩
  intro N hN hdvd c
  have hh' : algebraMap R K h ≠ 0 := (map_ne_zero_iff _ hinj).2 hh
  have hNNe : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hle := adjoinInv_le_adjoinInv_mul (K := K) h hNNe
  let _ : Algebra (adjoinInverse K h) (adjoinInverse K ((N : R) * h)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (adjoinInverse K h) (adjoinInverse K ((N : R) * h)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcoe : ∀ b : adjoinInverse K h, ((algebraMap (adjoinInverse K h) (adjoinInverse K ((N : R) * h)) b : adjoinInverse K ((N : R) * h)) : K) = b :=
    fun _ => rfl
  have hNUnit : IsUnit (N : adjoinInverse K ((N : R) * h)) := by
    have hmem : algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹ ∈ adjoinInverse K ((N : R) * h) :=
      mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (N : K) * (algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹) = 1
    rw [map_mul, map_natCast]
    field_simp
  have : IsLocalization (Submonoid.powers (N : adjoinInverse K h)) (adjoinInverse K ((N : R) * h)) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [map_pow, map_natCast]
      exact hNUnit.pow k
    · intro z
      obtain ⟨k, hk⟩ := exists_pow_mul_mem_adjoinInv h hNNe z.2
      refine ⟨(⟨_, hk⟩, ⟨(N : adjoinInverse K h) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (z : K) * ((algebraMap (adjoinInverse K h) (adjoinInverse K ((N : R) * h)) ((N : adjoinInverse K h) ^ k) : adjoinInverse K ((N : R) * h)) : K) = _
      rw [hcoe]
      rfl
    · intro x z e
      exact ⟨1, by rw [(Subalgebra.inclusion_injective hle) e]⟩
  refine H c (Submonoid.powers (N : adjoinInverse K h)) (adjoinInverse K ((N : R) * h)) ?_
  rw [← hna c, eq_intCast, map_intCast]
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
    ((Finset.dvd_prod_of_mem (fun c => (n c).natAbs) (Finset.mem_univ c)).trans hdvd))
  have e : (N : adjoinInverse K ((N : R) * h)) = (n c : adjoinInverse K ((N : R) * h)) * (k : adjoinInverse K ((N : R) * h)) := by
    have := congrArg (fun z : ℤ => (z : adjoinInverse K ((N : R) * h))) hk
    push_cast at this
    exact this
  exact isUnit_of_mul_isUnit_left (e ▸ hNUnit)

namespace ThetaConeRealization

variable (T : ThetaConeRealization g M)

theorem chart_smooth (hM : 0 < M) (h2 : 2 ∣ M) (ht : thetaJacobianTrdegBound g M) {N : ℕ} (hN : 0 < N)
    (h : 2 * T.N₀ ∣ N) (k : Fin T.r)
    (P : ChartDerivationData (T.RationalCharacterLocalization N k) (ThetaCharacteristic g M) g (fiberTheta M))
    (hP : ∀ j f, P.deriv j f = fiberFieldDerivation j f) :
    isChartwiseSmooth (T.RationalCharacterLocalization N k) (fiberTheta (g := g) M) ∧ ∀ a, P.DerivationsDetectDifferentials a := by
  obtain ⟨coeffData⟩ := T.rational_coefficient_data_nonempty hN h k
  obtain ⟨n, -, hn⟩ := T.hChExpansion k
  set h₀ : SiegelChartAlgebra g := ∑ σ, (n σ : SiegelChartAlgebra g) * (selectedThetaProduct M σ).1 with hRewrite19
  have hρ : baseFractionToFiberField g (T.ρ (T.ch k)) = baseToFiberField g h₀ := by
    rw [hn, hRewrite19]
    exact lift_intCombination n fun σ => (selectedThetaProduct M σ).1
  have hh : h₀ ∈ thetaJacobianAlgebra g M :=
    sum_mem fun σ _ => mul_mem (intCast_mem _ _) (selectedThetaProduct M σ).2
  have hh₀ : h₀ ≠ 0 := by
    intro h0
    have h1 : T.ρ (T.ch k) = 0 := (baseFractionToFiberField g).injective (by rw [hρ, h0, map_zero]; exact (map_zero (baseFractionToFiberField g)).symm)
    apply T.scaledCharacter_ne_zero hN k
    rw [ThetaConeRealization.exists_shift_large_norm_denominator, Ideal.Quotient.eq_zero_iff_mem, ← T.hRhoDef4, RingHom.mem_ker, map_mul, h1, mul_zero]
  have hB : ∀ x : ThetaFiberFractionField g, x ∈ (algebraMap (T.RationalCharacterLocalization N k) (ThetaFiberFractionField g)).range ↔
      ∃ (m : ℕ) (F : SiegelChartAlgebra g), F ∈ thetaJacobianAlgebra g M ∧ x * baseToFiberField g h₀ ^ m = baseToFiberField g F := by
    intro x
    rw [← hρ, ← T.mem_rationalization_iff_mul_pow hN k]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hc : (T.c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 T.hCPos9.ne'
  let W : Frame g M → T.RationalCharacterLocalization N k := fun f => algebraMap ℚ (T.RationalCharacterLocalization N k) (T.c : ℚ)⁻¹ *
    algebraMap (T.CharacterLocalization N k) (T.RationalCharacterLocalization N k)
      (algebraMap T.cone.CoordinateRing3 (T.CharacterLocalization N k) (T.cone.coordinateClass (T.cone.W (T.frameEquiv.symm f))))
  have hW : ∀ f, algebraMap (T.RationalCharacterLocalization N k) (ThetaFiberFractionField g) (W f) = baseToFiberField g (frameJacobianForm M f) := by
    intro f
    have e : algebraMap (T.RationalCharacterLocalization N k) (ThetaFiberFractionField g) (W f) = algebraMap ℚ (ThetaFiberFractionField g) (T.c : ℚ)⁻¹ *
        algebraMap T.cone.CoordinateRing3 (ThetaFiberFractionField g) (T.cone.coordinateClass (T.cone.W (T.frameEquiv.symm f))) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have hCNe : (T.c : ThetaFiberFractionField g) ≠ 0 := Nat.cast_ne_zero.2 T.hCPos9.ne'
    rw [e, T.coordinateToFiber_class, T.hWEvaluation, Equiv.apply_symm_apply, lift_natCast_mul, map_inv₀, map_natCast,
      ← mul_assoc, inv_mul_cancel₀ hCNe, one_mul]
  have hSpanTop7 : Ideal.span (Set.range W) = ⊤ := by
    have h1 := congrArg (Ideal.map (algebraMap (T.CharacterLocalization N k) (T.RationalCharacterLocalization N k)))
      (T.weightGenerators_span_top hN ((dvd_mul_left T.N₀ 2).trans h) k)
    rw [Ideal.map_span, Ideal.map_top] at h1
    rw [eq_top_iff, ← h1, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    have e : algebraMap (T.CharacterLocalization N k) (T.RationalCharacterLocalization N k)
        (algebraMap T.cone.CoordinateRing3 (T.CharacterLocalization N k) (T.cone.coordinateClass (T.cone.W φ))) =
        algebraMap ℚ (T.RationalCharacterLocalization N k) (T.c : ℚ) * W (T.frameEquiv φ) := by
      simp only [W, Equiv.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have := T.finiteType_chart N k
  exact coeffData.smooth_of_presentation hM h2 ht hh hh₀ hB W hW hSpanTop7 P hP

theorem exists_smooth_chart_level (hM : 0 < M) (h2 : 2 ∣ M) (ht : thetaJacobianTrdegBound g M) :
    ∃ N : ℕ, 0 < N ∧ 2 * T.N₀ ∣ N ∧ ∀ k : Fin T.r, isChartwiseSmooth (T.CharacterLocalization N k) (fiberTheta (g := g) M) := by
  have hN₀ : 0 < 2 * T.N₀ := Nat.mul_pos two_pos T.hNPos17
  have hR : ∀ k, isChartwiseSmooth (T.RationalCharacterLocalization (2 * T.N₀) k) (fiberTheta (g := g) M) := fun k => by
    obtain ⟨coeffData⟩ := T.rational_coefficient_data_nonempty hN₀ dvd_rfl k
    obtain ⟨P, hP, -⟩ := coeffData.exists_theta_derivation_frame hM h2
    exact (T.chart_smooth hM h2 ht hN₀ dvd_rfl k P hP).1
  choose N₁ hN₁ H using fun k => smooth_after_inverting_integer (R := T.cone.CoordinateRing3) T.coordinate_subalgebra_map_injective
    (T.scaledCharacter_ne_zero hN₀ k) (hR k)
  have hProdPos : 0 < ∏ l, N₁ l := Finset.prod_pos fun l _ => hN₁ l
  refine ⟨(∏ l, N₁ l) * (2 * T.N₀), Nat.mul_pos hProdPos hN₀, dvd_mul_left _ _, fun k => ?_⟩
  have e : T.exists_shift_large_norm_denominator ((∏ l, N₁ l) * (2 * T.N₀)) k =
      ((∏ l, N₁ l : ℕ) : T.cone.CoordinateRing3) * T.exists_shift_large_norm_denominator (2 * T.N₀) k := by
    simp only [ThetaConeRealization.exists_shift_large_norm_denominator, Nat.cast_mul, mul_assoc, map_mul]
    congr 1
  show isChartwiseSmooth (adjoinInverse (ThetaFiberFractionField g) (T.exists_shift_large_norm_denominator _ k)) _
  rw [e]
  exact H k _ hProdPos (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

end ThetaConeRealization

end ArithmeticCore.AbelianHeights2
