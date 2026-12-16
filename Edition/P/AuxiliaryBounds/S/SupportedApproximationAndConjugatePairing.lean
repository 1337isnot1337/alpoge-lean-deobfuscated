/- Reading edition
Approximates any element by finitely supported elements generated from adapted partitions,
then extends a Galois conjugate pairing identity from supported elements to all elements
of the dual cone.
-/

module
public import P.AuxiliaryBounds.G.GaloisActionOnFiltrations
public import P.Auxiliary.R.RenamingsAndPartitionEntropy
public import P.PrimeCoordinates.A.AgreementSetoidsAndGeneratedSupport
public import P.Auxiliary.F.FiltrationSupportAndDensity
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.ConjugatePairing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace SupportedApproximation

theorem generated_mono2 {R : Type} [CommRing R] {M : SubmoduleModel R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubmoduleModel.Generated U ι S) : SubmoduleModel.Generated V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem generated_app_of_maps_generators {R : Type} [CommRing R] {M N : SubmoduleModel R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubmoduleModel.Generated U ι S) : SubmoduleModel.Generated V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.mapComm]; exact .map t ha
  | comap t _ hb => rw [φ.comapComm]; exact .comap t hb

end SupportedApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem exists_close_supported_approx (y : h.W.M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset CoordSlot) (y' : h.W.M.F), dist y y' < ε ∧ h.isFiniteBasic y' ∧
      ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit (y'.step a) := by
  classical
  have hD := Filtration2.dense_finite_valued (L := h.W.M.Sub Unit) (𝒟 := {S | h.W.Generated S})
    (SubmoduleModel.Generated.gen h.W.top_mem_basicSubs) (SubmoduleModel.Generated.bot Unit) (fun _ ha _ hb => SubmoduleModel.Generated.sup ha hb)
    (fun a ε hε => by
      obtain ⟨b, hb, hd⟩ := h.dense Unit a ε hε
      exact ⟨b, hb, hd⟩)
  obtain ⟨y', ⟨hfin, hw⟩, hd⟩ := hD.exists_dist_lt y hε
  haveI := hfin.fintype
  have hon : ∀ S : Set.range y'.step, ∃ I, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit S.1 := fun S => by
    obtain ⟨a, ha⟩ := S.2
    exact exists_finite_support_generated (W := h.W) (ha ▸ hw a)
  choose J hIndexJ using hon
  refine ⟨Finset.univ.biUnion J, y', hd, ⟨hfin, hw⟩, fun a => ?_⟩
  exact SupportedApproximation.generated_mono2
    (supported_steps_mono (Finset.subset_biUnion_of_mem J (Finset.mem_univ ⟨y'.step a, a, rfl⟩)))
    (hIndexJ ⟨y'.step a, a, rfl⟩)

theorem conjugate_pairing_eq_of_supported
    (hip : ∀ (I J : Finset CoordSlot), Disjoint I J → ∀ (y u : h.W.M.F), h.isFiniteBasic y → h.isFiniteBasic u →
      (∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit (y.step a)) →
      (∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F J) Unit (u.step a)) →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, pairing2 y (h.galoisAction4 σ u) = Fintype.card h.D * y.mean2 * u.mean2)
    (p : h.W.M.F) (hp : GloballyFixed p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, pairing2 y (h.galoisAction4 σ p) = Fintype.card h.D * y.mean2 * p.mean2 := by
  classical
  let Φ : h.W.M.F × h.W.M.F → ℝ := fun q =>
    ∑ σ : L ≃ₐ[ℚ] L, pairing2 q.1 (h.galoisAction4 σ q.2) - Fintype.card h.D * q.1.mean2 * q.2.mean2
  have hΦ : Continuous Φ := by
    refine (continuous_finset_sum _ fun σ _ => ?_).sub ?_
    · exact MetricCone.continuous_inner2.comp
        (continuous_fst.prodMk ((Isometry.of_dist_eq (h.galoisAct_dist σ)).continuous.comp continuous_snd))
    · exact (continuous_const.mul (Filtration2.continuous_degree.comp continuous_fst)).mul
        (Filtration2.continuous_degree.comp continuous_snd)
  have hmem : (y, p) ∈ closure (Φ ⁻¹' {0}) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨I, y', hyy', hyStep, hyBound⟩ := exists_close_supported_approx h y hε
    obtain ⟨J, q, hpq, hqStep, hQBound⟩ := exists_close_supported_approx h p hε
    obtain ⟨I', g, hdisj, -, hf, ho⟩ := AuxiliaryTheory.PartitionRenaming.exists_disjoint_support_renaming (I ∪ J)
    have hStepMem : ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I') Unit ((g • q).step a) := fun a => by
      rw [smul_step]
      exact SupportedApproximation.generated_app_of_maps_generators _ (fun S hS => move_mem_supported_steps hf ho hS)
        (SupportedApproximation.generated_mono2 (supported_steps_mono Finset.subset_union_right) (hQBound a))
    have huF : h.isFiniteBasic (g • q) := by
      refine ⟨(hqStep.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨q.step a, ⟨a, rfl⟩, (smul_step g q a).symm⟩
      · rw [smul_step]
        exact (hqStep.2 a).act2 g
    have hDisjII : Disjoint I I' := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
    have hz := hip I I' hDisjII y' (g • q) hyStep huF hyBound hStepMem
    rw [finsum_eq_sum_of_fintype] at hz
    refine ⟨(y', g • q), ?_, ?_⟩
    · simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hz]
      ring
    · have hpu : dist p (g • q) = dist p q := by
        conv_lhs => rw [← hp g]
        exact dist_smul g p q
      rw [Prod.dist_eq]
      exact max_lt hyy' (hpu ▸ hpq)
  rw [(isClosed_singleton.preimage hΦ).closure_eq] at hmem
  simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff] at hmem
  rw [finsum_eq_sum_of_fintype]
  linarith

end ZeroEstimates.Field.ConjugatePairing
