/- Reading edition
Descends pullback relations of blowup sequences along flat surjective covers and deduces
existence of descent for affine blowup sequence rules whose centers are never the unit
ideal.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.F.FlatDescentOfBlowupSequences
import R.AdditionalResults.F.FlatDescentOfBlowupSequenceIsos
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.A.AffineEtaleRefinementOfOpenCovers
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

private theorem exists_sequence_descent_of_common_pullback {Y W V : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (r : V ⟶ pullback g g) [AlgebraicGeometry.Flat r]
    [AlgebraicGeometry.Surjective r] (t : BlowupSequence2 W) (u : BlowupSequence2 V)
    (h1 : IsSequencePullback (r ≫ pullback.fst g g) u t)
    (h2 : IsSequencePullback (r ≫ pullback.snd g g) u t) :
    ∃ B : BlowupSequence2 Y, IsSequencePullback g t B := by
  have hA : IsSequencePullback (pullback.fst g g) (t.flatPullback (pullback.fst g g)) t :=
    is_sequence_pullback_flat_pullback t (pullback.fst g g)
  have hC : IsSequencePullback (pullback.snd g g) (t.flatPullback (pullback.snd g g)) t :=
    is_sequence_pullback_flat_pullback t (pullback.snd g g)
  have hPullbackFst : IsSequencePullback r ((t.flatPullback (pullback.fst g g)).flatPullback r)
      (t.flatPullback (pullback.fst g g)) :=
    is_sequence_pullback_flat_pullback (t.flatPullback (pullback.fst g g)) r
  have hPullbackSnd : IsSequencePullback r ((t.flatPullback (pullback.snd g g)).flatPullback r)
      (t.flatPullback (pullback.snd g g)) :=
    is_sequence_pullback_flat_pullback (t.flatPullback (pullback.snd g g)) r
  have e1 : u.IsSequenceIso ((t.flatPullback (pullback.fst g g)).flatPullback r) :=
    h1.unique_up_to_iso (hPullbackFst.comp hA)
  have e2 : u.IsSequenceIso ((t.flatPullback (pullback.snd g g)).flatPullback r) :=
    h2.unique_up_to_iso (hPullbackSnd.comp hC)
  exact exists_sequence_of_pullback_iso g t
    (IsSequencePullback.descend5 hPullbackFst hPullbackSnd (e1.symm.trans e2))

private theorem descend_pullback_along_flat_cover {X X' V : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (α : V ⟶ X') [AlgebraicGeometry.Flat α]
    [AlgebraicGeometry.Surjective α] (s : BlowupSequence2 X') (B : BlowupSequence2 X) (u : BlowupSequence2 V)
    (h1 : IsSequencePullback α u s) (h2 : IsSequencePullback (α ≫ φ) u B) :
    IsSequencePullback φ s B := by
  have hbc : IsSequencePullback φ (B.flatPullback φ) B := is_sequence_pullback_flat_pullback B φ
  have hCompose : IsSequencePullback α ((B.flatPullback φ).flatPullback α) (B.flatPullback φ) :=
    is_sequence_pullback_flat_pullback (B.flatPullback φ) α
  have e : u.IsSequenceIso ((B.flatPullback φ).flatPullback α) := h2.unique_up_to_iso (hCompose.comp hbc)
  exact hbc.of_source_iso (IsSequencePullback.descend5 h1 hCompose e).symm

theorem descent_existence_of_nonunit_centers (R : AffineBlowupSequenceRule.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (R k Y p).length → (R k Y p).center i ≠ ⊤) :
    AffineSequenceDescentExistence R := by
  intro hcover k hk hkExtra Y p hPoly4 hRoots5 hpred
  have : AlgebraicGeometry.IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ι, hι, U, hUAffine, hUCover⟩ := exists_finite_affine_open_cover Y
  have : AlgebraicGeometry.IsAffine (openCoproduct Y U) := is_affine_open_coproduct Y U hUAffine
  have : CompactSpace ↥(openCoproduct Y U) := inferInstance
  have : AlgebraicGeometry.Surjective (openCoproductMap Y U) :=
    surjective_open_coproduct_map Y U hUCover
  obtain ⟨V, sV, r, hVAffine, hVFinite, hVSurj, hComparison, hSeqEq, hVCompat, hrq⟩ :=
    exists_affine_etale_refinement Y p U hUAffine (openCoproduct Y U)
      (openCoproductMap Y U ≫ p) (openCoproductMap Y U) rfl
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.fst (openCoproductMap Y U) (openCoproductMap Y U)) :=
    etale_comp_pullback_fst Y U (openCoproduct Y U) (openCoproductMap Y U) V r
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.snd (openCoproductMap Y U) (openCoproductMap Y U)) :=
    etale_comp_pullback_snd Y U (openCoproduct Y U) (openCoproductMap Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.fst (openCoproductMap Y U) (openCoproductMap Y U)) :=
    surjective_comp_pullback_fst Y U hUCover (openCoproduct Y U)
      (openCoproductMap Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.snd (openCoproductMap Y U) (openCoproductMap Y U)) :=
    surjective_comp_pullback_snd Y U (openCoproduct Y U)
      (openCoproductMap Y U) V r
  have hFstComp2 : (r ≫ pullback.fst (openCoproductMap Y U) (openCoproductMap Y U)) ≫
      (openCoproductMap Y U ≫ p) = sV := by
    rw [Category.assoc]
    exact hrq
  have hSndComp : (r ≫ pullback.snd (openCoproductMap Y U) (openCoproductMap Y U)) ≫
      (openCoproductMap Y U ≫ p) = sV := by
    have h := pullback_coproduct_condition Y U (openCoproduct Y U)
      (openCoproductMap Y U) V r
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3]
    exact hrq
  have hcoverInst := hcover k (openCoproduct Y U) V (openCoproductMap Y U ≫ p) sV
    (r ≫ pullback.fst (openCoproductMap Y U) (openCoproductMap Y U)) hFstComp2
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hcoverInst2 := hcover k (openCoproduct Y U) V (openCoproductMap Y U ≫ p) sV
    (r ≫ pullback.snd (openCoproductMap Y U) (openCoproductMap Y U)) hSndComp
    (fun y => AlgebraicGeometry.Surjective.surj y)
  obtain ⟨B, hB⟩ := exists_sequence_descent_of_common_pullback (openCoproductMap Y U) r
    (R k (openCoproduct Y U) (openCoproductMap Y U ≫ p)) (R k V sV) hcoverInst hcoverInst2
  refine ⟨B, hB.centers_ne_top_of_pullback
    (fun i hi => hR k (openCoproduct Y U) (openCoproductMap Y U ≫ p) i hi), ?_⟩
  intro W' q' hWAffine hCoverW hFiniteW hqAux φ hPhiSmooth5 hPhiAux hSurjBase
  have : AlgebraicGeometry.Surjective φ := ⟨hSurjBase⟩
  obtain ⟨V', sVPrime, r', hVPrimeAffine, hrSmooth, hrCover, hrSurj, hrPsi, hrCompat, hrLift⟩ :=
    exists_affine_etale_refinement Y p U hUAffine W' q' φ hPhiAux
  have : AlgebraicGeometry.Etale (r' ≫ pullback.fst φ (openCoproductMap Y U)) :=
    etale_comp_pullback_fst Y U W' φ V' r'
  have : AlgebraicGeometry.Etale (r' ≫ pullback.snd φ (openCoproductMap Y U)) :=
    etale_comp_pullback_snd Y U W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.fst φ (openCoproductMap Y U)) :=
    surjective_comp_pullback_fst Y U hUCover W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.snd φ (openCoproductMap Y U)) :=
    surjective_comp_pullback_snd Y U W' φ V' r'
  have hα : (r' ≫ pullback.fst φ (openCoproductMap Y U)) ≫ q' = sVPrime := by
    rw [Category.assoc]
    exact hrLift
  have hβ : (r' ≫ pullback.snd φ (openCoproductMap Y U)) ≫ (openCoproductMap Y U ≫ p) = sVPrime := by
    have h := pullback_coproduct_condition Y U W' φ V' r'
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3, hPhiAux]
    exact hrLift
  have hu1 := hcover k W' V' q' sVPrime (r' ≫ pullback.fst φ (openCoproductMap Y U)) hα
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hu2 := hcover k (openCoproduct Y U) V' (openCoproductMap Y U ≫ p) sVPrime
    (r' ≫ pullback.snd φ (openCoproductMap Y U)) hβ
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hFstComp : (r' ≫ pullback.fst φ (openCoproductMap Y U)) ≫ φ
      = (r' ≫ pullback.snd φ (openCoproductMap Y U)) ≫ openCoproductMap Y U := by
    simp only [Category.assoc]
    exact pullback_coproduct_condition Y U W' φ V' r'
  have hfin : IsSequencePullback ((r' ≫ pullback.fst φ (openCoproductMap Y U)) ≫ φ)
      (R k V' sVPrime) B := by
    rw [hFstComp]
    exact hu2.comp hB
  exact descend_pullback_along_flat_cover φ (r' ≫ pullback.fst φ (openCoproductMap Y U))
    (R k W' q') B (R k V' sVPrime) hu1 hfin

end SchemeGeometry

end
