/- Reading edition
Constructs an equivariant homomorphism from zero-sum integer vectors on infinite places to
global units whose only input mapping to torsion is zero.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.G.GaloisStableUnitsAndNorms
import P.Analytic.P.PermutationModuleHerbrandQuotient
import P.Analytic.U.UnitDominatedAtOneInfinitePlace
import P.Analytic.Z.ZeroColumnSumMatrixKernel

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem coe_galoisUnitAction (σ : Gal(M/K)) (x : Mˣ) :
    ((galoisUnitsMap K M σ x : Mˣ) : M) = σ (x : M) := rfl

private noncomputable def placeOrbitRepresentative (w : InfinitePlace M) : InfinitePlace M :=
  (Quotient.mk (MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w).out

private theorem exists_smul_placeOrbitRepresentative (w : InfinitePlace M) :
    ∃ g : Gal(M/K), g • placeOrbitRepresentative (K := K) w = w := by
  have h := Quotient.mk_out (s := MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  simp only [placeOrbitRepresentative, ← hg, inv_smul_smul]

private theorem placeOrbitRepresentative_smul (σ : Gal(M/K)) (w : InfinitePlace M) :
    placeOrbitRepresentative (K := K) (σ • w) = placeOrbitRepresentative (K := K) w := by
  unfold placeOrbitRepresentative
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit w σ))

private noncomputable def placeTransporter (w : InfinitePlace M) : Gal(M/K) :=
  (exists_smul_placeOrbitRepresentative (K := K) w).choose

private theorem placeTransporter_smul_rep (w : InfinitePlace M) : placeTransporter (K := K) w • placeOrbitRepresentative (K := K) w = w :=
  (exists_smul_placeOrbitRepresentative (K := K) w).choose_spec

private noncomputable def stabilizerFixedUnit (v : InfinitePlace M) : Mˣ :=
  Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M) (exists_unit_small_off_place_fixed_by_stabilizer (K := K) v).choose

private theorem log_fixed_unit_neg_off_place (v w : InfinitePlace M) (h : w ≠ v) :
    Real.log (w ((stabilizerFixedUnit (K := K) v : Mˣ) : M)) < 0 :=
  (exists_unit_small_off_place_fixed_by_stabilizer (K := K) v).choose_spec.1 w h

private theorem stabilizer_fixes_chosen_unit (v : InfinitePlace M) (g : Gal(M/K)) (h : g • v = v) :
    g ((stabilizerFixedUnit (K := K) v : Mˣ) : M) = (stabilizerFixedUnit (K := K) v : Mˣ) :=
  (exists_unit_small_off_place_fixed_by_stabilizer (K := K) v).choose_spec.2 g h

private noncomputable def conjugateUnitAtInfinitePlace (w : InfinitePlace M) : Mˣ :=
  galoisUnitsMap K M (placeTransporter (K := K) w) (stabilizerFixedUnit (K := K) (placeOrbitRepresentative (K := K) w))

private theorem place_unit_mem_global_units (w : InfinitePlace M) : conjugateUnitAtInfinitePlace (K := K) w ∈ integralUnitsSubgroup M :=
  galoisUnits_mem_integralUnits _ _ ⟨_, rfl⟩

private theorem place_unit_eq_of_transporter (w : InfinitePlace M) (g : Gal(M/K)) (hg : g • placeOrbitRepresentative (K := K) w = w) :
    conjugateUnitAtInfinitePlace (K := K) w = galoisUnitsMap K M g (stabilizerFixedUnit (K := K) (placeOrbitRepresentative (K := K) w)) := by
  apply Units.ext
  rw [conjugateUnitAtInfinitePlace, coe_galoisUnitAction, coe_galoisUnitAction]
  have hfix : (g⁻¹ * placeTransporter (K := K) w) • placeOrbitRepresentative (K := K) w = placeOrbitRepresentative (K := K) w := by
    rw [mul_smul, placeTransporter_smul_rep, inv_smul_eq_iff]
    exact hg.symm
  have h1 := congrArg g (stabilizer_fixes_chosen_unit (K := K) _ _ hfix)
  rw [AlgEquiv.mul_apply] at h1
  simpa [AlgEquiv.aut_inv] using h1

private theorem place_unit_equivariant (σ : Gal(M/K)) (w : InfinitePlace M) :
    galoisUnitsMap K M σ (conjugateUnitAtInfinitePlace (K := K) w) = conjugateUnitAtInfinitePlace (K := K) (σ • w) := by
  rw [place_unit_eq_of_transporter (σ • w) (σ * placeTransporter (K := K) w) (by rw [placeOrbitRepresentative_smul, mul_smul, placeTransporter_smul_rep]), placeOrbitRepresentative_smul]
  apply Units.ext
  rw [conjugateUnitAtInfinitePlace, coe_galoisUnitAction, coe_galoisUnitAction, coe_galoisUnitAction, AlgEquiv.mul_apply]

private theorem log_place_unit_neg_off_place (w w' : InfinitePlace M) (h : w' ≠ w) :
    Real.log (w' ((conjugateUnitAtInfinitePlace (K := K) w : Mˣ) : M)) < 0 := by
  have hNeBase : (placeTransporter (K := K) w)⁻¹ • w' ≠ placeOrbitRepresentative (K := K) w := by
    intro h'
    apply h
    rw [← placeTransporter_smul_rep (K := K) w, ← h', smul_inv_smul]
  have := log_fixed_unit_neg_off_place (K := K) (placeOrbitRepresentative (K := K) w) _ hNeBase
  rw [InfinitePlace.smul_apply] at this
  simpa [conjugateUnitAtInfinitePlace, coe_galoisUnitAction, AlgEquiv.aut_inv] using this

private noncomputable def placeUnitProduct (f : InfinitePlace M → ℤ) : Mˣ := ∏ w, conjugateUnitAtInfinitePlace (K := K) w ^ f w

private theorem placeUnitProduct_mem_global_units (f : InfinitePlace M → ℤ) : placeUnitProduct (K := K) f ∈ integralUnitsSubgroup M :=
  Subgroup.prod_mem _ fun w _ => zpow_mem (place_unit_mem_global_units w) _

private noncomputable def augmentationUnitHom : sumZeroFunctions (InfinitePlace M) →+ Additive (integralUnitsSubgroup M) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul ⟨placeUnitProduct (K := K) (f : InfinitePlace M → ℤ), placeUnitProduct_mem_global_units (K := K) _⟩) (by
    intro f g
    apply Additive.toMul.injective
    apply Subtype.ext
    change placeUnitProduct (K := K) ((f : InfinitePlace M → ℤ) + (g : InfinitePlace M → ℤ)) =
      placeUnitProduct (K := K) (f : InfinitePlace M → ℤ) * placeUnitProduct (K := K) (g : InfinitePlace M → ℤ)
    simp only [placeUnitProduct, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])

private theorem augmentationUnitHom_apply (f : sumZeroFunctions (InfinitePlace M)) :
    ((Additive.toMul (augmentationUnitHom (K := K) f) : integralUnitsSubgroup M) : Mˣ) = placeUnitProduct (K := K) (f : InfinitePlace M → ℤ) := rfl

private theorem log_placeUnitProduct (f : InfinitePlace M → ℤ) (w' : InfinitePlace M) :
    Real.log (w' ((placeUnitProduct (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) =
      ∑ w, (f w : ℝ) * Real.log (w' ((conjugateUnitAtInfinitePlace (K := K) w : Mˣ) : M)) := by
  rw [placeUnitProduct, Units.coe_prod, map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
  · intro w _
    exact (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'

theorem exists_equivariant_unit_embedding (σ : Gal(M/K)) :
    ∃ ψ : sumZeroFunctions (InfinitePlace M) →+ Additive (integralUnitsSubgroup M),
      (∀ f, ψ (restrictAddEnd (permComposeEnd (galoisPlacePerm K M σ)) (sumZeroFunctions (InfinitePlace M))
          (permComposeEnd_preserves_sumZero _) f) =
        restrictedUnitsEnd (galoisUnitsMap K M σ) (integralUnitsSubgroup M) (galoisUnits_mem_integralUnits σ) (ψ f)) ∧
      ∀ f, IsOfFinAddOrder (ψ f) → f = 0 := by
  refine ⟨augmentationUnitHom (K := K), ?_, ?_⟩
  · intro f
    apply Additive.toMul.injective
    apply Subtype.ext
    change placeUnitProduct (K := K) (fun w => (f : InfinitePlace M → ℤ) (galoisPlacePerm K M σ w)) =
      galoisUnitsMap K M σ (placeUnitProduct (K := K) (f : InfinitePlace M → ℤ))
    rw [placeUnitProduct, placeUnitProduct, map_prod]
    simp only [map_zpow, place_unit_equivariant]
    symm
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
    simp [galoisPlacePerm, MulAction.toPerm_apply]
  · intro f hfin
    have h1 : IsOfFinOrder (placeUnitProduct (K := K) (f : InfinitePlace M → ℤ)) := by
      have h0 : IsOfFinOrder (Additive.toMul (augmentationUnitHom (K := K) f)) :=
        (isOfFinAddOrder_ofMul_iff (x := Additive.toMul (augmentationUnitHom (K := K) f))).mp hfin
      exact (integralUnitsSubgroup M).subtype.isOfFinOrder h0
    obtain ⟨n, hn, hxn⟩ := h1.exists_pow_eq_one
    have hw : ∀ w' : InfinitePlace M, Real.log (w' ((placeUnitProduct (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) = 0 := by
      intro w'
      have hp : w' ((placeUnitProduct (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg w' _) hn.ne').mp hp, Real.log_one]
    have hsum : ∑ w, (f : InfinitePlace M → ℤ) w = 0 := f.2
    have hx := eq_zero_of_offdiag_neg_colsum_zero
      (fun w' w => (w'.mult : ℝ) * Real.log (w' ((conjugateUnitAtInfinitePlace (K := K) w : Mˣ) : M)))
      (fun w' w h => mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (log_place_unit_neg_off_place w w' h))
      (fun w => by
        obtain ⟨v, hvEq⟩ := place_unit_mem_global_units (K := K) w
        rw [← hvEq]
        exact NumberField.Units.sum_mult_mul_log v)
      (fun w => ((f : InfinitePlace M → ℤ) w : ℝ))
      (by exact_mod_cast hsum)
      (fun w' => by
        have h2 := log_placeUnitProduct (K := K) (f : InfinitePlace M → ℤ) w'
        rw [hw w'] at h2
        calc ∑ w, (w'.mult : ℝ) * Real.log (w' ((conjugateUnitAtInfinitePlace (K := K) w : Mˣ) : M)) *
              ((f : InfinitePlace M → ℤ) w : ℝ)
            = (w'.mult : ℝ) * ∑ w, ((f : InfinitePlace M → ℤ) w : ℝ) *
              Real.log (w' ((conjugateUnitAtInfinitePlace (K := K) w : Mˣ) : M)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = 0 := by rw [← h2, mul_zero])
    apply Subtype.ext
    funext w
    have := congrFun hx w
    simpa using this

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
