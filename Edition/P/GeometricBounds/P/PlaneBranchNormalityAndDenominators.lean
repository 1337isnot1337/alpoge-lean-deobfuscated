/- Reading edition
Shows that an intersection of integrally closed subalgebras is integrally closed and that
shifted monic Laurent poles are linearly independent, assembling branch normality and
common-denominator existence from a plane model.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.H.HomogeneousDenominatorsOnPlaneCharts
import P.GeometricBounds.C.CommonDenominatorInAffineCurveCharts
import P.GeometricBounds.I.IntegralClosureOfSmoothPlaneCharts

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open importedCharts AffineChartCommonDenominator PlaneCurveChart



private theorem exists_pderiv_ne_zero_of_smooth {L : Type} [Field L] {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ)
    (hSmooth47 : DefinesSmoothPlaneCurve G) (k : Fin 3) (x : Fin 3 → L) (hk : x k = 1) (hx : eval x G = 0) :
    ∃ j ≠ k, eval x (pderiv j G) ≠ 0 := by
  by_contra hNonzero
  push Not at hNonzero
  have h := congrArg (eval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, hx, smul_zero] at h
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [hNonzero j hj, mul_zero]) (by simp), hk, one_mul] at h
  have h0 := hSmooth47 L (RingHom.id L) x hx fun i => by
    by_cases hi : i = k
    · subst hi; exact h
    · exact hNonzero i hi
  have := congrFun h0 k
  simp [hk] at this

private theorem mem_of_isIntegral_of_eq_div {L K : Type} [Field L] [Field K] [Algebra L K] (R : Subalgebra L K)
    [IsIntegrallyClosed R] {x : K} (a b : R) (hx : x = a / b) (hint : IsIntegral R x) : x ∈ R := by
  have hinj : Function.Injective (Algebra.ofId R K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing R) hinj
  have hφ : ∀ r : R, φ (algebraMap R (FractionRing R) r) = r := fun r => by simp [φ]
  have hy : φ (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) = x := by
    rw [map_div₀, hφ, hφ, hx]
  rw [← hy] at hint
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).1 inferInstance
    ((isIntegral_algHom_iff φ φ.toRingHom.injective).1 hint)
  rw [← hy, ← hr, hφ]; exact r.2

private theorem isIntegrallyClosed_of_inf_eq {L K : Type} [Field L] [Field K] [Algebra L K] (A R₁ R₂ : Subalgebra L K)
    (h₁ : A ≤ R₁) (h₂ : A ≤ R₂) (h : R₁ ⊓ R₂ ≤ A) [IsIntegrallyClosed R₁] [IsIntegrallyClosed R₂] :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hinj : Function.Injective (Algebra.ofId A K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hφ : ∀ r : A, φ (algebraMap A (FractionRing A) r) = r := fun r => by simp [φ]
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hBNeZeroCast : ((b : A) : K) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hx' : φ x = (a : K) / ((b : A) : K) := by
    rw [eq_div_iff hBNeZeroCast]
    have := congrArg φ hab
    rwa [map_mul, hφ, hφ] at this
  have hint : IsIntegral A (φ x) := (isIntegral_algHom_iff φ φ.toRingHom.injective).2 hx
  have hmem : ∀ (R : Subalgebra L K) [IsIntegrallyClosed R], A ≤ R → φ x ∈ R := fun R _ hR => by
    let : Algebra A R := (Subalgebra.inclusion hR).toAlgebra
    have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact mem_of_isIntegral_of_eq_div R (Subalgebra.inclusion hR a) (Subalgebra.inclusion hR b) hx' hint.tower_top
  have hA : φ x ∈ A := h ⟨hmem R₁ h₁, hmem R₂ h₂⟩
  refine ⟨⟨φ x, hA⟩, φ.toRingHom.injective ?_⟩
  change φ _ = φ x
  rw [hφ]

private theorem linearIndependent_of_isMonicPole_add {R : Type} [Field R] (N : ℕ) (f : ℕ → R⸨X⸩)
    (hf : ∀ j, Genus2.IsMonicPole (N + j) (f j)) :
    @LinearIndependent ℕ R R⸨X⸩ f _ _ Algebra.toModule := by
  classical
  let : Module R R⸨X⸩ := Algebra.toModule
  have key : ∀ (r : R) (y : R⸨X⸩) (n : ℤ), (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := fun r y n => by
    have hC : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hNonzero
  set t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i, by simp [t, hi, hNonzero]⟩
  have hm : t.max' ht ∈ t := t.max'_mem ht
  simp only [Algebra.smul_def] at hg
  have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-((N + t.max' ht : ℕ) : ℤ))) hg
  simp only [HahnSeries.coeff_sum, key, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single (t.max' ht), (hf _).1, mul_one] at hc
  · exact (Finset.mem_filter.1 hm).2 hc
  · intro j hj hjm
    by_cases hgZero5 : g j = 0
    · simp [hgZero5]
    · have hJMemT : j ∈ t := Finset.mem_filter.2 ⟨hj, hgZero5⟩
      have hlt : j < t.max' ht := lt_of_le_of_ne (t.le_max' j hJMemT) hjm
      rw [(hf j).2 _ (by push_cast; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_filter.1 hm).1 h


theorem branch_normality_and_denominators : BranchNormalityReduction := by
  intro cells hAuxData hCellsSpec2 pm δ L _ G X hpos
  obtain ⟨hG, hSmooth47, hMon, hXZero, hX1, ρ, hSumBound⟩ := id hpos
  have hmem : ∀ y, y ∈ regularSubalgebra3 X ↔ HasLocalRepresentation X y := ((hAuxData δ L G hG).2 _ X ρ hSumBound).1
  have hc : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → L) i := fun i => (hSumBound.2.1 i).1
  have hreg : ∀ y, y ∈ regularSubalgebra3 X ↔
      (∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := fun y => by
    rw [hmem, regular_differential_coeff_iff_two_charts X y (by simpa using hc 0) (by simpa using hc 1) (by simpa using hc 2)]
  have hXZeroNe : X 0 ≠ 0 := by
    rw [hXZero]; exact HahnSeries.single_ne_zero one_ne_zero
  have hψ : ∀ k, X k ≠ 0 → aeval (fun i => X i * (X k)⁻¹) G = 0 := fun k hk => by
    have := aeval_mul_of_homogeneous8 hG (X k)⁻¹ X
    simp only [mul_comm _ (X k)⁻¹] at this ⊢
    rw [this, hSumBound.1, mul_zero]
  have hnorm : ∀ k, X k ≠ 0 → IsAlgClosed L →
      IsIntegrallyClosed (Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹)) := fun k hk _ =>
    isIntegrallyClosed_smooth_chart _ k G (mul_inv_cancel₀ hk) (hψ k hk)
      (exists_pderiv_ne_zero_of_smooth hG hSmooth47 k)
  have hHomogeneousRep : ∀ y, X 2 = 0 →
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H :=
    fun y h => ⟨1, 0, isHomogeneous_zero _ _ _, by simp [h]⟩
  by_cases h2 : X 2 = 0
  · have heq : regularSubalgebra3 X = Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := by
      ext y; rw [hreg, mem_adjoin_ratios_iff_homogeneous_aeval X 0 hXZeroNe]; exact ⟨fun h => h.1, fun h => ⟨h, hHomogeneousRep y h2⟩⟩
    refine ⟨fun hL => heq ▸ hnorm 0 hXZeroNe hL, (X 0)⁻¹, inv_ne_zero hXZeroNe, fun i => ?_⟩
    rw [heq, mem_adjoin_ratios_iff_homogeneous_aeval X 0 hXZeroNe]
    exact ⟨1, MvPolynomial.X i, isHomogeneous_X _ _, by field_simp [hXZeroNe]; simp⟩
  · have hle₁ : regularSubalgebra3 X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [mem_adjoin_ratios_iff_homogeneous_aeval X 0 hXZeroNe]; exact hy.1
    have hle₂ : regularSubalgebra3 X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [mem_adjoin_ratios_iff_homogeneous_aeval X 2 h2]; exact hy.2
    have hinf : ∀ y, y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) →
        y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) → y ∈ regularSubalgebra3 X := fun y h₁ h₂ => by
      rw [mem_adjoin_ratios_iff_homogeneous_aeval X 0 hXZeroNe] at h₁; rw [mem_adjoin_ratios_iff_homogeneous_aeval X 2 h2] at h₂; exact (hreg y).2 ⟨h₁, h₂⟩
    refine ⟨fun hL => ?_, ?_⟩
    · have := hnorm 0 hXZeroNe hL
      have := hnorm 2 h2 hL
      exact isIntegrallyClosed_of_inf_eq _ _ _ hle₁ hle₂ fun y hy => hinf y hy.1 hy.2
    · obtain ⟨D, hD, hDSpec9⟩ := pm δ L G X hpos
      have hMapId : (fun i => (X i).map (RingHom.id L)) = X := by
        funext i; ext n; simp [HahnSeries.map_coeff]
      have hDMapId : D.map (RingHom.id L) = D := by
        cases D; simp only [Genus2.SaturatedFiltration.map, Genus2.SaturatedFiltration.mk.injEq, true_and]; funext j; ext n; simp [HahnSeries.map_coeff]
      have hRingEq : D.ring = regularSubalgebra3 X := by
        have := hDSpec9 L (RingHom.id L); rwa [hDMapId, hMapId] at this
      have hmonic := (cells.order_zero_constant_coeff.hReduce L (genus2 δ) D hD).2.1
      have hFMem : ∀ j, D.f (2 * genus2 δ + j) ∈ regularSubalgebra3 X := fun j => by
        rw [← hRingEq]; exact Algebra.subset_adjoin ⟨_, rfl⟩
      obtain ⟨c, hc0, hCSpec⟩ := exists_common_denominator_in_charts δ G X hG hMon hSumBound.1 hXZeroNe (by rw [hX1]) h2
        (fun j => D.f (2 * genus2 δ + j))
        (linearIndependent_of_isMonicPole_add (2 * genus2 δ) _ fun j => hmonic _ (Nat.le_add_right _ _))
        (fun j => hle₁ (hFMem j)) (fun j => hle₂ (hFMem j))
      exact ⟨c, hc0, fun i => hinf _ (hCSpec i).1 (hCSpec i).2⟩


end ArithmeticCore.MilnorWood2.PlaneCurveHeights
