/- Reading edition
Derives from the base projective geometry inputs a local structural result about families
over affine spectra, using local specification hypotheses and logarithmic derivative
corrections.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.D.DeformationVectorFieldLifts
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel

open canonicalClass in
theorem local_affine_spec_structure : CoreAnalyticInputs → familyDeformationFieldExists := by
  intro o n N k d a b J _ U G Z ε hBlocks pj s O Φ hO hAffine hLocal mv
  have fl := o.twistOp
  have pt := o.commutatorTerm2
  have co := o.chartUnitDifference
  have hOAux := o.cellDecomposition
  have cl := o.canonicalClassExists
  have hs := hLocal hAffine
  have vr := hOAux.2 n N k d a b J U G Z ε hBlocks pj
  have hMvBound := fun D c₀ c φ P (m : FamilyTrivialization G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => exists_family_lift m t v hy ((vr t (hLocal t.2) v).2 (c t) P _ (m.holomorphic t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, Datum2 (G t) (isVector_sum_elim d G t v) (ε t) (transportedFamily ε Φ ⟨t, h⟩ v) c W p Y x → IsLocalRepresentative μ' c W x) ∧
      ∀ μ, IsDeformationClass (n := n) d (G t) (isVector_sum_elim d G t v) (ε t) μ → IsGloballyDbarExact (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (hLocal h) v).1
      obtain ⟨μ', u, w⟩ := flattenTuple fl pt co (transportedFamily ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, hMinVol⟩ := mv x t h
      obtain ⟨W, e, -⟩ := hMvBound D c₀ c φ P m ⟨t, h⟩ v _ hMinVol
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨μ', ⟨hO, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (hLocal t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, hMinVol⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.baseHolomorphic, m.holomorphic, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => fubiniStudyForm (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, hMinVol⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => continuousOn_fubiniStudy_terms m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) fubiniStudyForm (fun _ _ _ => rfl) _ _
    · have := ((pj t (hLocal t.2)).metric _ _ _ (m.holomorphic t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [pullbackMetricMatrix, partialDeriv3, fderiv_partial_left (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := hMvBound D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, hMinVol⟩ := mv x t t.2
    have q := m.eq t _ hMinVol
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.baseHolomorphic, m.holomorphic t, q.2.2.1, q.2.1, ?_, (eventually_mem_slice m.isOpen hMinVol).mono fun y a => contDiffAt_slice m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end ProjectiveVarieties2.OperatorModel
