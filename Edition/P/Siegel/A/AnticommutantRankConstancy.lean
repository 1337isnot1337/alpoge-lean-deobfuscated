/- Reading edition
Uses the projection a ↦ ½(a + JaJ) onto matrices anticommuting with J, expressing rank as
a trace, to show this rank inside a normalized subspace is constant along connected
families with J² = −1.
-/

import Mathlib
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

variable {g : ℕ}

private def anticommutingProjection (J : MatrixFamily g ℝ) : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ :=
  (1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ J ∘ₗ LinearMap.mulRight ℝ J)

private lemma anticommutingProjection_apply (J a : MatrixFamily g ℝ) :
    anticommutingProjection J a = (1 / 2 : ℝ) • (a + J * a * J) := by
  simp [anticommutingProjection, mul_assoc]

private lemma anticommutingProjection_mem {J : MatrixFamily g ℝ} {L : Submodule ℝ (MatrixFamily g ℝ)} (hIndexJ : J * J = -1)
    (hN : IsCommutatorStable J L) {a : MatrixFamily g ℝ} (ha : a ∈ L) : anticommutingProjection J a ∈ L := by
  have hc := hN _ (hN a ha)
  have h1 : J * J * a = -a := by rw [hIndexJ, neg_one_mul]
  have h2 : a * J * J = -a := by rw [mul_assoc, hIndexJ, mul_neg_one]
  have key : anticommutingProjection J a = (-(1 / 4 : ℝ)) • (J * (J * a - a * J) - (J * a - a * J) * J) := by
    rw [anticommutingProjection_apply]
    simp only [mul_sub, sub_mul, ← mul_assoc, h1, h2]
    module
  rw [key]
  exact L.smul_mem _ hc

private lemma anticommutingProjection_mem_anticommutant {J : MatrixFamily g ℝ} (hIndexJ : J * J = -1) (a : MatrixFamily g ℝ) :
    anticommutingProjection J a ∈ pp J := by
  have h3 : J * a * J * J = -(J * a) := by rw [mul_assoc, hIndexJ, mul_neg_one]
  have h4 : J * (J * a * J) = -(a * J) := by
    rw [← mul_assoc, ← mul_assoc, hIndexJ, neg_one_mul, neg_mul]
  simp only [pp, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, anticommutingProjection_apply, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    h3, h4]
  module

private lemma anticommutingProjection_of_mem {J a : MatrixFamily g ℝ} (hIndexJ : J * J = -1) (ha : a ∈ pp J) :
    anticommutingProjection J a = a := by
  have ha' : a * J + J * a = 0 := by simpa [pp] using ha
  have h : J * a * J = a := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left ha', mul_neg, ← mul_assoc, hIndexJ, neg_one_mul, neg_neg]
  rw [anticommutingProjection_apply, h]
  module

private lemma finrank_eq_trace_projection {J : MatrixFamily g ℝ} {L : Submodule ℝ (MatrixFamily g ℝ)} (hIndexJ : J * J = -1)
    (hN : IsCommutatorStable J L) :
    (Module.finrank ℝ ↥(L ⊓ pp J) : ℝ) =
      LinearMap.trace ℝ L ((anticommutingProjection J).restrict fun _ ha => anticommutingProjection_mem hIndexJ hN ha) := by
  have hp : LinearMap.IsProj ((L ⊓ pp J).comap L.subtype)
      ((anticommutingProjection J).restrict fun _ ha => anticommutingProjection_mem hIndexJ hN ha) :=
    { map_mem := fun x => ⟨anticommutingProjection_mem hIndexJ hN x.2, anticommutingProjection_mem_anticommutant hIndexJ x⟩
      map_id := fun x hx => Subtype.ext (anticommutingProjection_of_mem hIndexJ hx.2) }
  rw [hp.trace, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq]

private lemma trace_restrict_eq_sum_coord {J : MatrixFamily g ℝ} {L : Submodule ℝ (MatrixFamily g ℝ)} (π : MatrixFamily g ℝ →ₗ[ℝ] L)
    (hπ : ∀ a : L, π a = a) (hL : ∀ a ∈ L, anticommutingProjection J a ∈ L) :
    LinearMap.trace ℝ L ((anticommutingProjection J).restrict hL) =
      ∑ i, (Module.finBasis ℝ L).coord i (π (anticommutingProjection J (Module.finBasis ℝ L i))) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ L), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, ← hπ ((anticommutingProjection J).restrict hL _)]
  rfl

theorem finrank_anticommutant_constant_proof : ConstantFinrankOnConnected := by
  intro g X _ s J L hs hLSpec hIndexJ x hx y hy
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl L
  let π := Submodule.projectionOnto L q hq
  have hπ : ∀ a : L, π a = a := fun a => Submodule.projectionOnto_apply_left hq a
  let b := Module.finBasis ℝ L
  let f : X → ℝ := fun z => ∑ i, ((b.coord i).comp π) (anticommutingProjection (J z) (b i))
  have hf : ContinuousOn f s := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (LinearMap.continuous_of_finiteDimensional ((b.coord i).comp π)).comp_continuousOn ?_
    simp only [anticommutingProjection_apply]
    exact ((continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id)).const_smul (1 / 2 : ℝ)).comp_continuousOn hLSpec
  have key : ∀ z ∈ s, (Module.finrank ℝ ↥(L ⊓ pp (J z)) : ℝ) = f z := fun z hz => by
    rw [finrank_eq_trace_projection (hIndexJ z hz).1 (hIndexJ z hz).2, trace_restrict_eq_sum_coord π hπ]
    rfl
  have hc : ContinuousOn (fun z => Module.finrank ℝ ↥(L ⊓ pp (J z))) s := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun z hz => key z hz
  exact hs.constant hc hx hy

end Siegel2.AnalyticUniformization
