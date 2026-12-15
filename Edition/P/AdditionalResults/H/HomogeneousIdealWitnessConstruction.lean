/- Reading edition
Combines hypotheses on prime ideals, homogeneous representatives and generating equations
to obtain the required witnesses for an ideal over a valuation subring.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.R.RelationMapAndSpreadingOut
import P.Varieties.M.ModelIdealReductionAtUniformizer
import P.Varieties.C.CanonicalFormFromHomogeneousGenerators

set_option autoImplicit false
open MvPolynomial IsLocalRing

theorem ProjectiveVarieties2.D.ideal_witnesses_of_homogeneous_gens : ProjectiveVarieties2.D.CoreHypotheses → ProjectiveVarieties2.D.primeReductionContent → ProjectiveVarieties2.D.SmoothOrbitRelationClosed → ProjectiveVarieties2.D.generatorsDetermineSaturation → ProjectiveVarieties2.D.reductionGivesModelData := by
  intro o hHeightBound pr hRankLemma N n d a b K _ _ O I m s q G hG rk hGSpec
  have hSat := o.sat
  by_cases nN : n + 1 ≤ N
  swap
  · refine ⟨0, 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 h => (nN ?_).elim⟩
    obtain ⟨w, i, -⟩ := s.smooth k φ x x0 h
    simpa using i.fintype_card_le_finrank
  obtain ⟨-, p0, hP0, E, c⟩ := hHeightBound N n d a b K O I m s
  refine CanonicalFormConstruction.exists_canonical_comap_valuationSubring p0 (fun f h => (hSat N _ _).1 (Ideal.mem_map_of_mem _ h)) (fun c l => ?_) c hSat o.gen o.cramer o.hEvaluationTransfer o.closure m
    (W.ModelReduction.isPrime_saturated_of_isModel hSat m) hP0 G hG nN hGSpec rk (fun k _ φ => ?_) (fun k _ φ e γ ι κ μ l l' S S' => by rw [SpreadingOutProperties.map_rel o.cramer]; rfl)
    fun k _ φ x x0 => ?_
  · rw [specialSaturation, Ideal.mem_comap, map_C, (residue_eq_zero_iff c).2 ((O.valuation_lt_one_iff c).2 l), C_0]
    exact zero_mem _
  · have hFormSpec := fun J => ((hSat N O J).2.2.2.2.2.2 k φ).2.1
    obtain ⟨e, -, r, -⟩ := (o.gen N O _ G).2.2.2 k φ
    refine (hRankLemma N n k _ ((I.comap (map O.subtype)).map (map φ)) (quarterMin φ G) ⟨fun F _ ψ => ?_, fun F _ ψ x x0 h => ?_⟩
      (fun j => Ideal.mem_map_of_mem _ (hGSpec.le ((hSat N O _).1 (Ideal.subset_span ⟨j, rfl⟩)))) ((r _).1 rk) fun F _ ψ x h => ?_).1
    · rw [Ideal.map_map, show (map ψ).comp (map φ) = map (ψ.comp φ) from RingHom.ext (map_map φ ψ)]
      exact s.integral F _
    · have h := (hFormSpec _ F ψ x).1.1 ⟨x0, h⟩
      rw [(hFormSpec _ F ψ x).2 h]
      exact s.smooth F _ x x0 h.2
    · rw [e] at h
      exact (hFormSpec _ F ψ x).1.2 (hGSpec ▸ ((hSat N O _).2.2.2.1 F _ x).1.2 ((hFormSpec _ F ψ x).1.1 h))
  · obtain ⟨k', _, φ', x', x1, h⟩ := pr N O k φ x x0
    refine ⟨k', _, φ'.comp (residue O), x', x1, fun z => ⟨x1, fun f hf => (eval₂_map _ _ _ _).symm.trans ?_⟩, h⟩
    exact (((hSat N _ _).2.2.2.1 k' φ' x').1.2 ((((hSat N O _).2.2.2.2.2.2 _ (residue O)).2.1 k' φ' x').1.2 z)).2 _ hf
