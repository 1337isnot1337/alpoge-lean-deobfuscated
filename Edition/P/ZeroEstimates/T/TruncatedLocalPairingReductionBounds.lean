/- Reading edition
Uses a dimension formula for pullback intersections, jet inclusions, and subobject
reduction compatibility to upper-bound truncated local pairings of saturated families and
filtrations by their reduced counterparts plus local defect terms.
-/

module

public import P.ZeroEstimates.I.IntegratedDefectProperties
public import P.ZeroEstimates.C.ChartMatrixAndSymPowMapIdentities
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfIntegerStepsAndJets
public import P.Auxiliary.S.SaturatedFamilyJetsAndTransformations
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.S.SaturatedFiltrationIntegrals
public import P.Auxiliary.M.MaximalFiltrationForDegreeFunctions
public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem dim_inf_comap {K : Type} [CommRing K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A : M.Sub ι) (L : M.Sub κ) :
    FiniteRankModel.size2 (A ⊓ L.comap2 t) = FiniteRankModel.size2 A - FiniteRankModel.size2 (A.map t) + FiniteRankModel.size2 (A.map t ⊓ L) := by
  have h1 := FiniteRankModel.dim_eq_map_add_ker t (A ⊓ L.comap2 t)
  have h2 := FiniteRankModel.dim_eq_map_add_ker t A
  rw [SubmoduleModel.Sub.map_inf_comap] at h1
  have h3 : A ⊓ L.comap2 t ⊓ SubmoduleModel.Sub.comap2 t ⊥ = A ⊓ SubmoduleModel.Sub.comap2 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (SubmoduleModel.Sub.comap_mono2 t bot_le)]
  rw [h3] at h1
  linarith

theorem map_trunc_inv_sym_pow_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (truncInvSymPow g q e) ≤ 𝔟.jets g q := by
  have hF : IsUnit (symPowMatrix g e).det := isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg e)
  have h1 : (symPowMatrix g e)⁻¹ * symPowMatrix g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : symPowMatrix g e * (symPowMatrix g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold truncInvSymPow
  rw [← SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_eq_comap_of_inverse h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).comap2 (symPowMatrix g e)).map (trunc K q e)) e

theorem det_toF_of_det_eq_one {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem red_inf_comap_le2 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : M.Sub κ)
    (L : M.Sub κ') : Z.red (A ⊓ L.comap2 (toF t)) ≤ Z.red A ⊓ (Z.red L).comap2 (t.map ι) := by
  refine le_inf (Z.red.mono inf_le_left) ((SubmoduleModel.Sub.gc_map_comap2 _).le_iff_le.1 ?_)
  refine (Z.red_shift_bounds t _).trans (Z.red.mono ?_)
  exact (SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans ((SubmoduleModel.Sub.gc_map_comap2 _).l_u_le L)

theorem family_truncatedLocalPairing_le {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x) {z : M.F} {n : ℕ} (hz : IsIntegerStep z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    𝔟.truncatedLocalPairing (toF g) z n ≤ (Z.reducedSaturatedFamily 𝔟).truncatedLocalPairing (chartMatrix x) (Z.restrictValue z) n + Z.localDefect2 𝔟 x q := by
  have hMatrixProperty := det_toF_of_det_eq_one (𝔽 := 𝔽) hg
  obtain ⟨-, hrk, -, -⟩ := Z.reduced_saturated_family_spec h
  have hL : Z.red (jetStepSpace z n) = jetStepSpace (Z.restrictValue z) n := (Z.jetStepSpace_reduce z n).symm
  have key : ∀ e, FiniteRankModel.size2 (𝔟.jets (toF g) (2 * n) ⊓ jetStepSpace z n) ≤
      FiniteRankModel.size2 (𝔟.jets (toF g) (2 * n)) +
        FiniteRankModel.size2 (M := R) ((Z.reducedSaturatedFamily 𝔟).jets (chartMatrix x) (2 * n) ⊓ jetStepSpace (Z.restrictValue z) n) -
        FiniteRankModel.size2 (M := R) ((Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix x) (2 * n) e)) := by
    intro e
    set t : Matrix (Fin (2 * n)) (Fin e) O := trunc O (2 * n) e * symPowMatrix g.adjugate e with ht
    have hj : truncInvSymPow (toF (𝔽 := 𝔽) g) (2 * n) e = toF t := truncInvSymPow_toF hg (2 * n) e
    have hMapEq : truncInvSymPow (chartMatrix x) (2 * n) e = t.map ι := by
      rw [← hgx]; exact truncInvSymPow_map ι hg (2 * n) e
    have e1 := dim_inf_comap (toF (𝔽 := 𝔽) t) (𝔟.b e) (jetStepSpace z n)
    have e2 : FiniteRankModel.size2 (𝔟.b e ⊓ (jetStepSpace z n).comap2 (toF t)) ≤
        FiniteRankModel.size2 (M := R) (Z.red (𝔟.b e) ⊓ (jetStepSpace (Z.restrictValue z) n).comap2 (t.map ι)) := by
      rw [← Z.dim_red (𝔟.b e ⊓ (jetStepSpace z n).comap2 (toF t)), ← hL]
      exact FiniteRankModel.dim_mono (Z.red_inf_comap_le2 t _ _)
    have hMapInfAux := dim_inf_comap (t.map ι) (Z.red (𝔟.b e)) (jetStepSpace (Z.restrictValue z) n)
    have hsub : (Z.red (𝔟.b e)).map (t.map ι) ≤ (Z.reducedSaturatedFamily 𝔟).jets (chartMatrix x) (2 * n) := by
      rw [← hMapEq]
      exact (le_iSup (fun e => (Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix x) (2 * n) e)) e).trans
        (Z.reduced_jet_space_le_saturated_jet_space h x (2 * n))
    have hInfDimensionLe : FiniteRankModel.size2 (M := R) ((Z.red (𝔟.b e)).map (t.map ι) ⊓ jetStepSpace (Z.restrictValue z) n) ≤
        FiniteRankModel.size2 (M := R) ((Z.reducedSaturatedFamily 𝔟).jets (chartMatrix x) (2 * n) ⊓ jetStepSpace (Z.restrictValue z) n) :=
      FiniteRankModel.dim_mono (inf_le_inf_right _ hsub)
    have hReductionAux := Z.dim_red (𝔟.b e)
    have hX : (𝔟.b e).map (toF t) ≤ 𝔟.jets (toF g) (2 * n) := by
      rw [← hj]; exact map_trunc_inv_sym_pow_le 𝔟 hMatrixProperty (2 * n) e
    have hm := FiniteRankModel.dim_sup_add_dim_inf ((𝔟.b e).map (toF t)) (𝔟.jets (toF g) (2 * n) ⊓ jetStepSpace z n)
    have h7 : (𝔟.b e).map (toF t) ⊓ (𝔟.jets (toF g) (2 * n) ⊓ jetStepSpace z n) =
        (𝔟.b e).map (toF t) ⊓ jetStepSpace z n := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have hSupDimensionLe : FiniteRankModel.size2 ((𝔟.b e).map (toF t) ⊔ (𝔟.jets (toF g) (2 * n) ⊓ jetStepSpace z n)) ≤
        FiniteRankModel.size2 (𝔟.jets (toF g) (2 * n)) := FiniteRankModel.dim_mono (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - FiniteRankModel.size2 (M := R) ((Z.red (𝔟.b e)).map (truncInvSymPow (chartMatrix x) (2 * n) e))
    rw [hMapEq]
    linarith
  have hlim := (Z.tendsto_dim_reduced_jet_image 𝔟 x (2 * n)).const_sub
    (FiniteRankModel.size2 (𝔟.jets (toF g) (2 * n)) +
      FiniteRankModel.size2 (M := R) ((Z.reducedSaturatedFamily 𝔟).jets (chartMatrix x) (2 * n) ⊓ jetStepSpace (Z.restrictValue z) n))
  have hLimitLe := ge_of_tendsto' hlim key
  have hDoubleNAux := SaturatedFamily.val_jet 𝔟 hMatrixProperty (2 * n)
  have hom : Z.localDefect2 𝔟 x (2 * n) ≤ Z.localDefect2 𝔟 x q := Z.local_defect_monotone h x hq
  unfold SaturatedFamily.truncatedLocalPairing
  unfold localDefect2 at hom
  rw [hrk]
  unfold localDefect2
  push_cast at hDoubleNAux hom ⊢
  linarith

theorem filtration_truncatedLocalPairing_le (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x) {z : M.F} {n : ℕ} (hz : IsIntegerStep z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.truncatedLocalPairing (toF g) z n ≤ (Z.reduceSaturatedFiltration c).truncatedLocalPairing (chartMatrix x) (Z.restrictValue z) n + Z.filtrationDefect c x q := by
  have hMatrixProperty := det_toF_of_det_eq_one (𝔽 := 𝔽) hg
  have hdx : (chartMatrix x).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have hz' := Z.isIntegerStep_reduce hz
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).truncatedLocalPairing (toF g) z n - if a < 0 then z.mean2 else 0 :=
    DataLemmas.integrable_step c (fun 𝔟 => 𝔟.truncatedLocalPairing (toF g) z n)
      (by rw [DataLemmas.truncated_local_pairing_const hMatrixProperty hz, FiltrationCost.gram_indicator_bot])
      (by rw [DataLemmas.truncated_local_pairing_const hMatrixProperty hz, Filtration2.inner_indicator_top])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.reduceSaturatedFiltration c).step a).truncatedLocalPairing (chartMatrix x) (Z.restrictValue z) n - if a < 0 then (Z.restrictValue z).mean2 else 0 :=
    DataLemmas.integrable_step (Z.reduceSaturatedFiltration c) (fun 𝔟 => 𝔟.truncatedLocalPairing (chartMatrix x) (Z.restrictValue z) n)
      (by rw [DataLemmas.truncated_local_pairing_const hdx hz', FiltrationCost.gram_indicator_bot])
      (by rw [DataLemmas.truncated_local_pairing_const hdx hz', Filtration2.inner_indicator_top])
  have hO := Z.integrable_jetDefect c x q
  have hm : (Z.restrictValue z).mean2 = z.mean2 := (Z.degree_reduce z).1
  have hStepSubLe : ∀ a, ((c.step a).truncatedLocalPairing (toF g) z n - if a < 0 then z.mean2 else 0) ≤
      (((Z.reduceSaturatedFiltration c).step a).truncatedLocalPairing (chartMatrix x) (Z.restrictValue z) n - if a < 0 then (Z.restrictValue z).mean2 else 0) +
        Z.localDefect2 (c.step a) x q := by
    intro a
    have hs := Z.family_truncatedLocalPairing_le (c.deg a) hg hgx hz hq
    have hst : (Z.reduceSaturatedFiltration c).step a = Z.reducedSaturatedFamily (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.truncatedLocalPairing (toF g) z n = ∫ a, ((c.step a).truncatedLocalPairing (toF g) z n - if a < 0 then z.mean2 else 0) := rfl
    _ ≤ ∫ a, ((((Z.reduceSaturatedFiltration c).step a).truncatedLocalPairing (chartMatrix x) (Z.restrictValue z) n -
          if a < 0 then (Z.restrictValue z).mean2 else 0) + Z.localDefect2 (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) hStepSubLe
    _ = (Z.reduceSaturatedFiltration c).truncatedLocalPairing (chartMatrix x) (Z.restrictValue z) n + Z.filtrationDefect c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end ReductionData6

end ZeroEstimates.Field
