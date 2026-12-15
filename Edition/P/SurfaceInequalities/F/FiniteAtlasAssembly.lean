/- Reading edition
Combines compatible Galois data, admissible models for finite sets and cofinite
single-branch models, with transport of local rings along fixed moves, to obtain finite
étale atlases.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace finite_atlas_exists

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem mem_localRing_move_of_fixed (k : GaloisBasis) [IsCurveFunctionField Ω F] {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (j : SemilinearFieldIso Ω F F)
    {g : F} (hg : j.σ g = g) {β : S.ComponentPlace} (h : g ∈ M.CoordPolynomial β) : g ∈ (M.move j).CoordPolynomial β := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : j.σ.symm g = g := by rw [RingEquiv.symm_apply_eq]; exact hg.symm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hx' : g ∈ (x.mapPlace j).R := (k.saturated_of_lift_base.hMemIff Ω F _ g).mpr (h1 (x.mapPlace j) hx)
    change g ∈ x.R.comap j.σ.symm.toRingHom at hx'
    rw [ValuationSubring.mem_comap] at hx'
    refine (k.saturated_of_lift_base.hMemIff Ω F x g).mp ?_
    have hs' : j.σ.symm.toRingHom g = g := hs
    rwa [hs'] at hx'
  · show M.v β.1 (j.σ g) ≤ 1
    rw [hg]; exact h2
  · show M.v (S.other4 β).1 (j.σ g) ≤ 1
    rw [hg]; exact h3

end finite_atlas_exists

theorem finite_atlas_exists : AtlasReduction := by
  intro k expand_linking_constraints pairWitness pointWitness L Ω F _ _ _ _ _ _ t h X Φ
  obtain ⟨C, -⟩ := k.family L Ω F t h X
  obtain ⟨⟨C', -, -, hfix⟩, -⟩ := expand_linking_constraints L Ω F t h C Φ
  obtain ⟨a, ha0, haSpec⟩ := pointWitness L Ω F t h X Φ
  obtain ⟨s, hs⟩ := (k.hMoment3 h).finite C'.N (fun b => b.1 a = 1) ⟨a, ha0, fun b hb => hb⟩
  have hfm : ∀ b : NormalizedPlace L t, ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel X b.1 M ∧ ValuationCoordinateIntegral M Φ :=
    fun b => by
      obtain ⟨S, M, h1, h2, -⟩ := pairWitness L Ω F t h X b Φ
      exact ⟨S, M, h1, h2⟩
  choose S₀ M₀ hStep74 using hfm
  have hNonempty : ∀ (b : NormalizedPlace L t) (i : (S₀ b).ι), Nonempty (Place5 L ((S₀ b).K i)) := fun b i =>
    @Infinite.nonempty _ (k.saturated_of_lift_base.liftExt L ((S₀ b).K i))
  let R₀ : ∀ b : NormalizedPlace L t, Finset (S₀ b).ComponentPlace := fun b =>
    (S₀ b).nodeSupport2 ∪ Finset.univ.image fun i => (⟨i, (hNonempty b i).some⟩ : (S₀ b).ComponentPlace)
  let Z : Finset (F → L) := s.biUnion fun b => (R₀ b).image fun β u => (M₀ b).ev β u
  have key : ∀ b : NormalizedPlace L t, ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsPreModel b.1 M ∧ ValuationCoordinateIntegral M Φ ∧
      (b.1 a = 1 → Subsingleton S.ι ∧ ∀ i, IsGaussValuation2 b.1 (M.v i) X.x) ∧
      (Subsingleton S.ι ∨ ∃ R : Set S.ComponentPlace, (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ S.nodeSupport2, β ∈ R) ∧
        ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, M.ev β u = ζ u) := by
    intro b
    by_cases hb : b.1 a = 1
    · obtain ⟨S, M, h1, h2, h3, h4⟩ := haSpec b hb
      exact ⟨S, M, h1.pre, h2, fun _ => ⟨h3, fun i => (h4 _).mpr ⟨i, rfl⟩⟩, Or.inl h3⟩
    · obtain ⟨b', hbPrime4, hbSpec⟩ := (hs b).resolve_left hb
      obtain ⟨γ, hγ⟩ := (k.hMoment3 h).conj C'.N b' b fun x hx => (hbSpec x hx).symm
      let j : SemilinearFieldIso Ω F F := ⟨C'.ρ γ, γ.toRingEquiv, fun c => C'.hFixed66 γ c⟩
      have hL : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c := fun c => by
        have hm : algebraMap L Ω c ∈ C'.N.1 :=
          C'.N.1.algebraMap_mem ⟨algebraMap L Ω c, IntermediateField.algebraMap_mem _ c⟩
        exact γ.commutes ⟨_, hm⟩
      have hpre := k.loc.move L Ω F t h X b' (S₀ b') (M₀ b') (hStep74 b').1.pre F j hL
      have hb1 : b'.1.comap j.τ.toRingHom = b.1 :=
        Valuation.ext fun x => by rw [Valuation.comap_apply]; exact (hγ x).symm
      have hSigmaFix : ∀ u ∈ Φ, j.σ u = u := fun u hu => hfix γ u hu
      refine ⟨S₀ b', (M₀ b').move j, hb1 ▸ hpre, fun u hu β => ?_, fun h' => absurd h' hb,
        Or.inr ⟨(R₀ b' : Set (S₀ b').ComponentPlace), fun i => ?_, fun β hβ => ?_, fun β hβ => ?_⟩⟩
      · rcases (hStep74 b').2 u hu β with h1 | h1
        · exact Or.inl (finite_atlas_exists.mem_localRing_move_of_fixed k _ j (hSigmaFix u hu) h1)
        · exact Or.inr (finite_atlas_exists.mem_localRing_move_of_fixed k _ j (by rw [map_inv₀, hSigmaFix u hu]) h1)
      · exact ⟨⟨i, (hNonempty b' i).some⟩, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hβ)
      · refine ⟨fun u => (M₀ b').ev β u, Finset.mem_biUnion.mpr
          ⟨b', hbPrime4, Finset.mem_image.mpr ⟨β, Finset.mem_coe.mp hβ, rfl⟩⟩, fun u hu => ?_⟩
        show β.2.val ((M₀ b').red β.1 (j.σ u)) = _
        rw [hSigmaFix u hu]
        rfl
  choose S M hM using key
  exact ⟨⟨S, M⟩, fun b => (hM b).1, fun b => (hM b).2.1, ⟨a, ha0, fun b hb => (hM b).2.2.1 hb⟩,
    ⟨Z, fun b => (hM b).2.2.2⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
