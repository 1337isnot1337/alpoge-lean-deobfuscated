/- Reading edition
Combines integral generator, saturation and complete-intersection results, plus a lemma
comparing zero loci of base-changed ideals, to establish a reduction statement for
homogeneous ideals.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
set_option autoImplicit false

namespace ProjectiveVarieties2.D
open MvPolynomial IsLocalRing
theorem VanishingLocus.on {N : ℕ} {A B k : Type} [CommRing A] [CommRing B] [Field k] (ψ : A →+* B) (J : Ideal (Poly2 N A)) (φ : B →+* k) (x : Fin N → k) : On2 (J.map (map ψ)) φ x ↔ On2 J (φ.comp ψ) x :=
  and_congr_right fun _ => (Ideal.map_le_iff_le_comap (f := map ψ) (I := J) (K := RingHom.ker (eval₂Hom φ x))).trans (forall₂_congr fun f _ => Eq.congr_left (eval₂_map ψ x φ f))
theorem ideal_reduction_of_inputs : CoreHypotheses → homogeneousIntegralSpan → residueGeneratorsClosed → generatorsDetermineSaturation → residueGeneratorsLift → reductionGivesModelData → uniformDegreeModel := by
  rintro o hIsScalarSub ⟨c, -, hc⟩ hScalarAux cut ge N d
  replace hc := hc (N + d)
  generalize c (N + d) = D at hc
  have hdLeD : d ≤ D := (Nat.le_add_left d N).trans hc.1
  refine ⟨D, fun n a b K _ _ I m => ⟨((o.additionLawsExistIff N n K I).1 d a b m).2.2 _ hdLeD, fun O ⟨g, hScaleChain⟩ => ⟨g, ?_⟩⟩⟩
  have m' : importedIsModel n d a b (move g I) := (o.hEquationTransfer N n a b K I g).2 d m
  obtain ⟨G, e⟩ := (hIsScalarSub N D K O (move g I)).1
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ (move g I).comap (map O.subtype) ∧ f.IsHomogeneous D} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  obtain ⟨rk, on⟩ := hc.2 N n d a b K O _ le_rfl m' hScaleChain _ G e
  obtain ⟨hResidueGen, -, hResidueAux, -⟩ := (o.gen N O _ G).2.2.2 _ (residue O)
  have st := cut N n d a b K O _ m' hScaleChain _ D G g1 (hScalarAux N n _ _ _ (quarterMin (residue O) G) (((o.additionLawsExistIff N n O _).2 hScaleChain).2.1 _ (residue O)) (fun j => Ideal.mem_map_of_mem _ (g1 j).1) ((hResidueAux _).1 rk)
    fun k _ φ x h => (VanishingLocus.on _ _ φ x).2 (on k φ x ((VanishingLocus.on _ _ φ x).1 (hResidueGen ▸ h)))).2
  refine ⟨fun f => ?_, hScaleChain.integral, ge N n D a b K O _ (((o.additionLawsExistIff N n K _).1 d a b m').2.2 _ hdLeD) hScaleChain _ G (fun j => (g1 j).2) rk st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm
end ProjectiveVarieties2.D
