/- Reading edition
Proves the local point data statement by checking that every component degree is
nonnegative for a free split configuration and combining this with the model
preconditions.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace SectionFamilyProperties

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem component_degree_nonneg (k : GaloisBasis) (projectiveIndex : ProjectiveLineToolkit) {t : Ω} (hB : FunctionFieldBase L t) (X : Frame Ω F) (b : NormalizedPlace L t)
    {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {P : Finset S.ComponentPlace} (hP : FreeSplitConfiguration X b.1 M P) (i : S.ι) : 0 ≤ S.d i := by
  have hpre := hP.model.pre
  obtain ⟨⟨hKMem7, hK0, hds⟩, -⟩ := projectiveIndex.invertible2 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := projectiveIndex.mul L Ω F t hB X b S M hpre
  obtain ⟨hGCube, hCubeAux6, hCubeSpec⟩ := (hmul _ hKMem7).1 3
  obtain ⟨-, hSubsingleton2, hNonzero, hDegBound, -⟩ := projectiveIndex.one L Ω F t hB X b S M hpre _ hGCube
  obtain ⟨-, -, hDegEq⟩ := projectiveIndex.deg L Ω F t hB X b S M hpre _ hGCube
  obtain ⟨P₀⟩ := (@k.saturated_of_lift_base.liftExt L (S.K i) _ _ _ _).nonempty
  set β : S.ComponentPlace := ⟨i, P₀⟩ with hβ
  obtain ⟨s, hs, hSDegree, hSVal⟩ := hP.gen β
  have hGaussNorm := (k.form.gaussSupNorm L Ω F t hB X b S M hpre 3 (by norm_num) s hs).2
  have hValCube : negativeWeightDivisor M ((M.gen X)⁻¹ ^ (3 : ℤ)) = (3 : ℤ) • X.K := by
    rw [hCubeAux6, hK0]
  have hmem : s ∈ integralSections M ((M.gen X)⁻¹ ^ (3 : ℤ)) := by
    refine (hDegBound s).2 ⟨?_, ?_⟩
    · rw [hValCube]
      simpa [Frame.R] using hs
    · refine Finset.sup_le fun j _ => ?_
      have hj : M.differentialNorm X 3 j s ≤ 1 := by
        rw [hGaussNorm] at hSDegree
        exact (Finset.le_sup (f := fun i => M.differentialNorm X 3 i s) (Finset.mem_univ j)).trans hSDegree
      rw [(hCubeSpec j).2.2, (hds j).2]
      simpa [GaussianRayAgreement.differentialNorm, map_div₀, map_zpow₀] using hj
  have ha : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β ∈ M.CoordPolynomial β := hmem β
  have heq : s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β = s * M.gen X β ^ 3 := by
    simp [div_eq_mul_inv]
  have hR := ((projectiveIndex.rings L Ω F t hB X b S M hpre).2 β).2.2.2 _ ha
  have hEvNeZero : M.ev β (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
    rw [heq]
    exact hSVal
  obtain ⟨ha0, hValOne⟩ := hR.2.2.2.mp hEvNeZero
  have hv1 : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) = 1 := by
    have h1 := ha.2.1
    have h2 := hValOne.2.1
    rw [map_inv₀] at h2
    have hpos : M.v β.1 (s / ((M.gen X)⁻¹ ^ (3 : ℤ)) β) ≠ 0 := by
      simpa using ha0
    exact le_antisymm h1 (by rwa [inv_le_one₀ (pos_iff_ne_zero.mpr hpos)] at h2)
  have hInvCubeNe : ((M.gen X)⁻¹ ^ (3 : ℤ)) β ≠ 0 := hGCube.ne β
  have hvs : M.v β.1 s = componentGeneratorSize M ((M.gen X)⁻¹ ^ (3 : ℤ)) β.1 := by
    rw [(hSubsingleton2 β).2.2.1]
    rw [map_div₀] at hv1
    exact (div_eq_one_iff_eq ((M.v β.1).ne_zero_iff.mpr hInvCubeNe)).mp hv1
  have h0 := hDegEq s hmem β.1 hvs
  rw [(hCubeSpec β.1).2.1, (hds β.1).1] at h0
  simpa [hβ] using h0

end SectionFamilyProperties

theorem local_point_data_proof : SectionFamilyReduction := by
  intro k projectiveIndex L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP
  have hpre := hM.pre
  have hd : ∀ i, 0 ≤ S.d i := SectionFamilyProperties.component_degree_nonneg k projectiveIndex hB X b hP
  have hsum := k.model.degree L Ω F t hB X b S M hpre
  obtain ⟨⟨hKMem7, hK0, hds⟩, -⟩ := projectiveIndex.invertible2 L Ω F t hB X b S M hpre
  obtain ⟨-, hmul⟩ := projectiveIndex.mul L Ω F t hB X b S M hpre
  have hPowProps : ∀ n : ℕ, CompatibleLocalGenerators M ((M.gen X)⁻¹ ^ (n : ℤ)) ∧ negativeWeightDivisor M ((M.gen X)⁻¹ ^ (n : ℤ)) = n • X.K ∧
      ∀ i, componentDegree M ((M.gen X)⁻¹ ^ (n : ℤ)) i = n * S.d i := by
    intro n
    obtain ⟨h1, h2, h3⟩ := (hmul _ hKMem7).1 n
    exact ⟨h1, by rw [h2, hK0, natCast_zsmul], fun i => by rw [(h3 i).2.1, (hds i).1]⟩
  refine ⟨hd, ?_, ?_⟩
  · have hNonzero : (fun i => S.d i) ≠ 0 := by
      intro h
      have h0 : ∑ i, S.d i = 0 := Finset.sum_eq_zero fun i _ => by simpa using congrFun h i
      omega
    obtain ⟨n₀, hZeta, hGAux, hDegLe, hle⟩ := (projectiveIndex.degree_bound4 L Ω F t hB X b S M hpre).2 (fun i => S.d i)
      (∑ j, (S.d j + S.val j) + 3) (Pi.le_def.mpr fun i => hd i) hNonzero
    refine ⟨n₀, fun n hn => ⟨(M.gen X)⁻¹ ^ (n : ℤ) * hZeta, ?_⟩⟩
    obtain ⟨hGStep, hKStep, hdn⟩ := hPowProps n
    obtain ⟨hG, hK, hValBound⟩ := (hmul _ hGStep).2.1 hZeta hGAux
    refine ⟨hG, by rw [hK, hKStep, hDegLe, add_zero], fun i => ?_⟩
    rw [(hValBound i).2.1, hdn i]
    have h1 := hle n hn i
    have h2 : S.d i + S.val i ≤ ∑ j, (S.d j + S.val j) :=
      Finset.single_le_sum (f := fun j => S.d j + (S.val j : ℤ))
        (fun j _ => add_nonneg (hd j) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    omega
  · intro hZero n hn3
    have signBit : ∀ i, S.val i = 0 := fun i => by simp [NodalConfiguration.val, hZero]
    have hFixed : ∀ β : S.ComponentPlace, S.other4 β = β := fun β => by
      by_contra h
      have hmem : β ∈ S.nodeSupport2 := by simpa [NodalConfiguration.nodeSupport2] using h
      simp [hZero] at hmem
    have hconn := k.conn L Ω F t hB hg X b S M hM
    have hSubsingleton2 : ∀ i j : S.ι, i = j := fun i j => by
      have hu := hconn {i} (Set.singleton_nonempty i) (fun β hβ => by rw [hFixed]; exact hβ)
      have hj : j ∈ ({i} : Set S.ι) := hu ▸ Set.mem_univ j
      exact (Set.mem_singleton_iff.mp hj).symm
    refine ⟨(M.gen X)⁻¹ ^ (n : ℤ), (hPowProps n).1, (hPowProps n).2.1, fun i => ?_⟩
    rw [(hPowProps n).2.2 i, signBit i]
    have hdi : ∑ j, S.d j = S.d i :=
      Finset.sum_eq_single i (fun j _ hj => absurd (hSubsingleton2 j i) hj) (by simp)
    have h2 : 2 ≤ S.d i := by omega
    have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn3
    push_cast
    nlinarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
