/- Reading edition
For a cyclic Galois extension of number fields, shows that the Galois action on integral
units has finite Tate cohomology and that its Herbrand quotient is 2 to the number of
ramified real places divided by the degree.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.G.GaloisStableUnitsAndNorms
import P.Analytic.H.HerbrandQuotientOfFiniteModule
import P.Analytic.H.HerbrandQuotientOfFiniteIndexSubgroup
import P.Analytic.T.TateCohomologyProductsAndIsomorphisms
import P.Analytic.P.PermutationModuleHerbrandQuotient
import P.Analytic.H.HerbrandQuotientOfSumZeroPlaceFunctions
import P.Analytic.E.EquivariantInfinitePlaceUnitEmbedding
import P.Analytic.I.IntegralUnitsRankAndIndex

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma restrictAddEnd_pow_apply {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((restrictAddEnd φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc (((restrictAddEnd φ H h) ^ (k + 1)) x : A)
        = (((restrictAddEnd φ H h) ^ k) (restrictAddEnd φ H h x) : A) := by rw [pow_succ]; rfl
      _ = (φ ^ k) (φ x) := ih _
      _ = (φ ^ (k + 1)) x := by rw [pow_succ]; rfl

private lemma restrictedUnitsEnd_pow_apply (σ : Gal(M/K)) (k : ℕ) (x : Additive (integralUnitsSubgroup M)) :
    ((((((restrictedUnitsEnd (galoisUnitsMap K M σ) (integralUnitsSubgroup M) (galoisUnits_mem_integralUnits σ)) ^ k) x).toMul :
      integralUnitsSubgroup M) : Mˣ) : M) = (σ ^ k) (((x.toMul : integralUnitsSubgroup M) : Mˣ) : M) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc ((((((restrictedUnitsEnd (galoisUnitsMap K M σ) (integralUnitsSubgroup M) (galoisUnits_mem_integralUnits σ)) ^ (k + 1)) x).toMul :
          integralUnitsSubgroup M) : Mˣ) : M)
        = ((((((restrictedUnitsEnd (galoisUnitsMap K M σ) (integralUnitsSubgroup M) (galoisUnits_mem_integralUnits σ)) ^ k)
            (restrictedUnitsEnd (galoisUnitsMap K M σ) (integralUnitsSubgroup M) (galoisUnits_mem_integralUnits σ) x)).toMul :
            integralUnitsSubgroup M) : Mˣ) : M) := by rw [pow_succ]; rfl
      _ = (σ ^ k) (σ (((x.toMul : integralUnitsSubgroup M) : Mˣ) : M)) := ih _
      _ = (σ ^ (k + 1)) (((x.toMul : integralUnitsSubgroup M) : Mˣ) : M) := by rw [pow_succ]; rfl

theorem herbrandQuotient_integralUnits (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    hasFiniteTateCohomology (restrictedUnitsEnd (galoisUnitsMap K M σ) (integralUnitsSubgroup M) (galoisUnits_mem_integralUnits σ)) (Module.finrank K M) ∧
      herbrandQuotient (restrictedUnitsEnd (galoisUnitsMap K M σ) (integralUnitsSubgroup M) (galoisUnits_mem_integralUnits σ))
        (Module.finrank K M) = (2 ^ (complexifiedRealPlaces K M).card : ℚ) / Module.finrank K M := by
  classical
  set n := Module.finrank K M with hnDef
  set σA := restrictedUnitsEnd (galoisUnitsMap K M σ) (integralUnitsSubgroup M) (galoisUnits_mem_integralUnits σ) with hSigmaAux4
  set σS := restrictAddEnd (permComposeEnd (galoisPlacePerm K M σ)) (sumZeroFunctions (InfinitePlace M))
    (permComposeEnd_preserves_sumZero _) with hLeS
  have hn : σ ^ n = 1 := by
    rw [hnDef, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (restrictedUnitsEnd_pow_apply σ n x).trans (by rw [hn]; rfl)
  obtain ⟨ψ, hPsiProperty, hψ⟩ := exists_equivariant_unit_embedding σ
  set T := AddCommGroup.torsion (Additive (integralUnitsSubgroup M)) with hTDef2
  have hT : ∀ x ∈ T, σA x ∈ T := fun x hx => by
    exact AddMonoidHom.isOfFinAddOrder σA hx
  set sigmaTorsion := restrictAddEnd σA T hT with hCardSigma2
  have : Finite T := finite_torsion_integralUnits
  have hTorsionPow : sigmaTorsion ^ n = 1 := by
    refine AddMonoidHom.ext fun t => Subtype.ext ?_
    exact (restrictAddEnd_pow_apply σA T hT n t).trans (by rw [hA]; rfl)
  set sigmaProd : AddMonoid.End (sumZeroFunctions (InfinitePlace M) × T) := AddMonoidHom.prodMap σS sigmaTorsion with hSigmaP
  set Φ : sumZeroFunctions (InfinitePlace M) × T →+ Additive (integralUnitsSubgroup M) := ψ.coprod T.subtype with hPhiDef2
  have hΦ : ∀ p, Φ (sigmaProd p) = σA (Φ p) := by
    rintro ⟨f, t⟩
    show ψ (σS f) + ((sigmaTorsion t : T) : Additive (integralUnitsSubgroup M)) = σA (ψ f + (t : Additive (integralUnitsSubgroup M)))
    rw [map_add, hPsiProperty f]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, t⟩ h
    have h' : ψ f + (t : Additive (integralUnitsSubgroup M)) = 0 := h
    have h1 : ψ f = -(t : Additive (integralUnitsSubgroup M)) := eq_neg_of_add_eq_zero_left h'
    have hf : f = 0 := hψ f (by
      rw [h1]
      have ht : IsOfFinAddOrder (t : Additive (integralUnitsSubgroup M)) := t.2
      exact ht.neg)
    subst hf
    rw [map_zero, zero_add] at h'
    exact Prod.ext rfl (Subtype.ext h')
  set H := Φ.range with hHDef5
  have hH : ∀ x ∈ H, σA x ∈ H := by
    rintro _ ⟨p, rfl⟩
    exact ⟨sigmaProd p, hΦ p⟩
  set restrictMap := restrictAddEnd σA H hH with hSigmaRestrict
  have : H.FiniteIndex := by
    have := finiteIndex_range_sup_torsion ψ hψ
    refine AddSubgroup.finiteIndex_of_le (H := ψ.range ⊔ T) (sup_le ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨(f, 0), by simp [hPhiDef2]⟩
    · intro t ht
      exact ⟨(0, ⟨t, ht⟩), by simp [hPhiDef2]⟩
  obtain ⟨liftData, hLiftSpec⟩ := herbrandQuotient_finiteIndex_eq σA n hA H restrictMap (fun _ => rfl)
  let e : (sumZeroFunctions (InfinitePlace M) × T) ≃+ H := AddMonoidHom.ofInjective hinj
  have he : ∀ a, e (sigmaProd a) = restrictMap (e a) := fun a => Subtype.ext (hΦ a)
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := tateCohomology_equiv_of_addEquiv sigmaProd restrictMap n e he
  obtain ⟨⟨p0⟩, ⟨p1⟩⟩ := tateCohomology_prod_equiv σS sigmaTorsion sigmaProd (fun _ => rfl) n
  obtain ⟨⟨hTBound, hFirst⟩, hQLeT⟩ := herbrandQuotient_finite_eq_one sigmaTorsion n hTorsionPow
  obtain ⟨⟨hS0, hS1⟩, hSplit⟩ := herbrandQuotient_sumZero_infinitePlaces σ hσ
  let sectionsEquiv : FixedPointsModNorm restrictMap n ≃ FixedPointsModNorm σS n × FixedPointsModNorm sigmaTorsion n := (e0.symm.trans p0).toEquiv
  let f1 : oddTateCohomology restrictMap n ≃ oddTateCohomology σS n × oddTateCohomology sigmaTorsion n := (e1.symm.trans p1).toEquiv
  have hfH : hasFiniteTateCohomology restrictMap n := ⟨Finite.of_equiv _ sectionsEquiv.symm, Finite.of_equiv _ f1.symm⟩
  refine ⟨liftData.mp hfH, ?_⟩
  rw [← hLiftSpec, ← hSplit]
  have c0 : Nat.card (FixedPointsModNorm restrictMap n) = Nat.card (FixedPointsModNorm σS n) * Nat.card (FixedPointsModNorm sigmaTorsion n) := by
    rw [Nat.card_congr sectionsEquiv, Nat.card_prod]
  have c1 : Nat.card (oddTateCohomology restrictMap n) = Nat.card (oddTateCohomology σS n) * Nat.card (oddTateCohomology sigmaTorsion n) := by
    rw [Nat.card_congr f1, Nat.card_prod]
  have hd : (Nat.card (oddTateCohomology sigmaTorsion n) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := oddTateCohomology sigmaTorsion n)).ne'
  have hb : (Nat.card (FixedPointsModNorm sigmaTorsion n) : ℚ) = Nat.card (oddTateCohomology sigmaTorsion n) := (div_eq_one_iff_eq hd).mp hQLeT
  unfold herbrandQuotient
  rw [c0, c1]
  push_cast
  rw [hb]
  exact mul_div_mul_right _ _ hd

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
