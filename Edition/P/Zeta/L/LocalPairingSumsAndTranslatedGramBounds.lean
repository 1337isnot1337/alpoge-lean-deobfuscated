/- Reading edition
Sums truncated local pairings over generated families and bounds the resulting nonnegative
node contributions using Gram pairings of translated filtrations.
-/

module

public import P.Zeta.C.CyclicBinomialJetConstraints
import P.Auxiliary.G.GeneratedFamilyFromData
import P.Auxiliary.S.SaturatedFiltrationIntegrals
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.S.SaturatedFiltrationLocalPairing
import P.Auxiliary.O.OffsetEvaluationSlopeEstimates
import P.Auxiliary.I.IntegerStepCodimensionProfiles
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.Auxiliary.M.MaximalFiltrationForDegreeFunctions
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.R.RelativeSizeCalculusDimension
import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone MeasureTheory

private theorem sum_generated_truncatedLocalPairing {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ}
    (D : LocalModels.Data2 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}
    (hz : IsIntegerStep z R) (hRadiusLe7 : 1 ≤ D.degree2) :
    ∑ e ∈ Finset.range (2 * D.degree2), (D.generatedFamily (e + 1)).truncatedLocalPairing g z R = D.supportFiltration.truncatedLocalPairing g z R + D.degree2 * z.mean2 := by
  set f : ℝ → ℝ := fun a => (D.supportFiltration.step a).truncatedLocalPairing g z R - if a < 0 then z.mean2 else 0 with hf
  have hint : Integrable f :=
    DataLemmas.integrable_step D.supportFiltration (fun b => b.truncatedLocalPairing g z R)
      (by
        show (SaturatedFamily.const (⊥ : M.Sub Unit)).truncatedLocalPairing g z R = 0
        rw [DataLemmas.truncated_local_pairing_const hg hz]; exact FiltrationCost.gram_indicator_bot _)
      (by
        show (SaturatedFamily.const (⊤ : M.Sub Unit)).truncatedLocalPairing g z R = z.mean2
        rw [DataLemmas.truncated_local_pairing_const hg hz]; exact Filtration2.inner_indicator_top _)
  have hOneLeRadius2 : (1 : ℝ) ≤ D.degree2 := by exact_mod_cast hRadiusLe7
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((D.degree2 : ℝ) - j - 1) (D.degree2 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * D.degree2)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hidx : ∀ j a, a ∈ s j → D.stepIndex a = j + 1 := by
    intro j a ha
    simp only [hs, Set.mem_Ioc] at ha
    have hc : ⌈a⌉ = (D.degree2 : ℤ) - j := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    simp only [LocalModels.Data2.stepIndex, hc]; omega
  have hae : ∀ᵐ a : ℝ, a ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton 0
  have hIntegralEq : ∀ j, ∫ a in s j, f a = (D.generatedFamily (j + 1)).truncatedLocalPairing g z R - if D.degree2 ≤ j then z.mean2 else 0 := by
    intro j
    rw [setIntegral_congr_ae measurableSet_Ioc
      (g := fun _ => (D.generatedFamily (j + 1)).truncatedLocalPairing g z R - if D.degree2 ≤ j then z.mean2 else 0) ?_]
    · simp [setIntegral_const, Real.volume_real_Ioc]
    · filter_upwards [hae] with a ha0 ha
      have ha' := ha
      simp only [hs, Set.mem_Ioc] at ha'
      simp only [hf]
      rw [show D.supportFiltration.step a = D.generatedFamily (D.stepIndex a) from rfl, hidx j a ha]
      by_cases hj : D.degree2 ≤ j
      · have : (D.degree2 : ℝ) ≤ j := by exact_mod_cast hj
        rw [if_pos (lt_of_le_of_ne (by    linarith [ha'.2]) ha0), if_pos hj]
      · have : (j : ℝ) + 1 ≤ D.degree2 := by exact_mod_cast (Nat.lt_of_not_le hj)
        rw [if_neg (by linarith [ha'.1]),     if_neg hj]
  have hout : ∀ a, a ∉ ⋃ j ∈ Finset.range (2 * D.degree2), s j → f a = 0 := by
    intro a ha
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists, not_and] at ha
    simp only [hf]
    rw [show D.supportFiltration.step a = D.generatedFamily (D.stepIndex a) from rfl]
    by_cases hlo : a ≤ -(D.degree2 : ℝ)
    · have hc : ⌈a⌉ ≤ -(D.degree2 : ℤ) := Int.ceil_le.2 (by push_cast; exact hlo)
      have he : 2 * D.degree2 < D.stepIndex a := by simp only [LocalModels.Data2.stepIndex]; omega
      rw [DataLemmas.generatedFamily_eq_top_of_large D he, DataLemmas.truncated_local_pairing_const hg hz, Filtration2.inner_indicator_top,
        if_pos (by linarith), sub_self]
    · by_cases hhi : (D.degree2 : ℝ) < a
      · have hc : (D.degree2 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast hhi)
        have he : D.stepIndex a = 0 := by simp only [LocalModels.Data2.stepIndex]; omega
        rw [he, DataLemmas.generatedFamily_zero D, DataLemmas.truncated_local_pairing_const hg hz, FiltrationCost.gram_indicator_bot,
          if_neg (by linarith), sub_self]
      · exfalso
        rw [not_le] at hlo
        rw [not_lt] at hhi
        have hc1 : -(D.degree2 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact hlo)
        have hCeilLe : ⌈a⌉ ≤ (D.degree2 : ℤ) := Int.ceil_le.2 (by exact_mod_cast hhi)
        have hToNatEq : (((D.degree2 : ℤ) - ⌈a⌉).toNat : ℤ) = D.degree2 - ⌈a⌉ := by omega
        have hToNatCast : ((((D.degree2 : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = D.degree2 - ⌈a⌉ := by exact_mod_cast hToNatEq
        apply ha (((D.degree2 : ℤ) - ⌈a⌉).toNat) (by omega)
        simp only [hs, Set.mem_Ioc]
        rw [hToNatCast]
        constructor
        · linarith [Int.ceil_lt_add_one a]
        · linarith [Int.le_ceil a]
  have hU : ∫ a in ⋃ j ∈ Finset.range (2 * D.degree2), s j, f a = ∫ a, f a :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout
  have hsplit : ∫ a in ⋃ j ∈ Finset.range (2 * D.degree2), s j, f a =
      ∑ j ∈ Finset.range (2 * D.degree2), ∫ a in s j, f a :=
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn
  have hSumIf : ∑ j ∈ Finset.range (2 * D.degree2), (if D.degree2 ≤ j then z.mean2 else 0) = D.degree2 * z.mean2 := by
    rw [two_mul, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)]
    simp
  have hIntDef : D.supportFiltration.truncatedLocalPairing g z R = ∫ a, f a := rfl
  rw [hIntDef, ← hU, hsplit, Finset.sum_congr rfl fun j _ => hIntegralEq j, Finset.sum_sub_distrib, hSumIf]
  ring

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def nodeContribution (v : Fin k) (n : ℕ) : ℝ :=
  F.radius8 * (F.E.generatedFamily ((k * (2 * F.radius8)) - n)).growthRate + (F.E.generatedFamily ((k * (2 * F.radius8)) - n)).truncatedLocalPairing (F.E.g v) (F.E.z v) F.radius8

private theorem total_radius_eq_card_mul_radius : F.E.degree2 = k * F.radius8 := by
  simp only [LocalModels.Data2.degree2, F.radius_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem node_isIntegerStep (v : Fin k) : IsIntegerStep (F.E.z v) F.radius8 := by
  have h := F.E.int v
  rwa [F.radius_eq v] at h

private theorem unit_dim_eq_one : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := by
  rw [FiniteRankModel.lattice_unitDim_eq]; exact A.mass

private theorem node_pair_ne_zero (v : Fin k) : ((F.node v : ℚ), (1 : ℚ)) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.snd h)

theorem node_contribution_nonneg (v : Fin k) (n : ℕ) : 0 ≤ F.nodeContribution v n := by
  have h := FiniteRankModel.dim_nonneg (M := A.M)
    ((F.E.generatedFamily ((k * (2 * F.radius8)) - n)).jets (F.E.g v) (2 * F.radius8) ⊓ jetStepSpace (F.E.z v) F.radius8)
  simp only [nodeContribution, SaturatedFamily.truncatedLocalPairing]
  linarith

theorem sum_node_contribution_le_gram (v : Fin k) :
    ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n ≤ pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) := by
  have hRadiusLe7 := total_radius_eq_card_mul_radius F
  have hOneLeRadius : 1 ≤ F.E.degree2 := by rw [hRadiusLe7]; have := F.two_le; have := F.one_le_radius; nlinarith
  have hN : k * (2 * F.radius8) = 2 * F.E.degree2 := by rw [hRadiusLe7]; ring
  have hz := node_isIntegerStep F v
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  set G : ℕ → ℝ := fun e => (F.radius8 : ℝ) * (F.E.generatedFamily e).growthRate + (F.E.generatedFamily e).truncatedLocalPairing (F.E.g v) (F.E.z v) F.radius8
    with hG
  have hSumReindex : ∑ n : Fin (k * (2 * F.radius8)), F.nodeContribution v n = ∑ e ∈ Finset.range (2 * F.E.degree2), G (e + 1) := by
    rw [Fin.sum_univ_eq_sum_range (F.nodeContribution v), ← hN,
      ← Finset.sum_range_reflect (fun e => G (e + 1)) (k * (2 * F.radius8))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    show F.nodeContribution v j = G (k * (2 * F.radius8) - 1 - j + 1)
    rw [show k * (2 * F.radius8) - 1 - j + 1 = k * (2 * F.radius8) - j by omega]
    rfl
  have hrk : ∑ e ∈ Finset.range (2 * F.E.degree2), (F.E.generatedFamily (e + 1)).growthRate = F.E.degree2 + ∑ w, (F.E.z w).mean2 := by
    simp only [LocalModels.Data2.growthRate_generatedFamily]; exact AuxiliaryTheory.EvaluationDefects.sum_rho_eq_radius_add_first_moments F.E
  have hcon := sum_generated_truncatedLocalPairing F.E.toData2 hg hz hOneLeRadius
  have hNodePair : (-(F.E.g v 0 1), F.E.g v 0 0) = ((F.node v : ℚ), (1 : ℚ)) := by
    rw [F.E.cast v, F.mappedLift_eq v]; simp [shear6, intMatrixCast]
  have hMoment := (LocalModels.truncated_local_pairing_bounds hg F.E.supportFiltration (F.E.z v) F.radius8 hz).2
  rw [hNodePair] at hMoment
  have hImport := LocalModels.Data2.supportFiltration_degree_eq_sum F.E.toData2 (node_pair_ne_zero F v)
  rw [hSumReindex]
  simp only [hG, Finset.sum_add_distrib, ← Finset.mul_sum, hrk, hcon]
  unfold nodeFiltrationAtRadius
  rw [Filtration2.inner_translate_left, Filtration2.inner_translate_right, Filtration2.degree_translate, hImport, unit_dim_eq_one]
  linarith

theorem translated_node_gram_bounds (v : Fin k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) ≤
             norm2 (F.nodeFiltrationAtRadius v) * norm2 ((F.E.supportFiltration.eval2 p).translate2 F.E.degree2) ∧
      pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) ≤ (2 * F.radius8 : ℕ) * ((k * (2 * F.radius8)) : ℕ) := by
  have hRadiusLe7 := total_radius_eq_card_mul_radius F
  have hz := node_isIntegerStep F v
  have hp0 := node_pair_ne_zero F v
  have hnn : ∀ x : A.M.F, 0 ≤ norm2 x := fun x => dist_nonneg
  have hsq : ∀ (y : A.M.F) (c : ℝ), norm2 (y.translate2 c) ^ 2 = norm2 y ^ 2 + 2 * c * y.mean2 + c ^ 2 := by
    intro y c
    rw [← MetricCone.inner_self, ← MetricCone.inner_self, Filtration2.inner_translate_left, Filtration2.inner_translate_right, Filtration2.degree_translate,
      unit_dim_eq_one]
    ring
  have hSqLeImp : ∀ x b : ℝ, 0 ≤ x → 0 ≤ b → x ^ 2 ≤ b ^ 2 → x ≤ b := fun x b hx hb h => by nlinarith
  set genericPoint := F.E.supportFiltration.eval2 ((F.node v : ℚ), 1) with hErrorNonneg19
  have hNormSqEq : norm2 genericPoint ^ 2 = norm2 (F.E.supportFiltration.eval2 p) ^ 2 := by
    rw [← F.E.supportFiltration.generic_self_eq_fiber_norm_sq hp0, ← F.E.supportFiltration.generic_self_eq_fiber_norm_sq hp]
  have hm0 : genericPoint.mean2 = (F.E.supportFiltration.eval2 p).mean2 := by
    rw [LocalModels.Data2.supportFiltration_degree_eq_sum F.E.toData2 hp0, LocalModels.Data2.supportFiltration_degree_eq_sum F.E.toData2 hp]
  have hTranslateNorm : norm2 (genericPoint.translate2 F.E.degree2) = norm2 ((F.E.supportFiltration.eval2 p).translate2 F.E.degree2) := by
    rw [← Real.sqrt_sq (hnn (genericPoint.translate2 F.E.degree2)), ← Real.sqrt_sq (hnn ((F.E.supportFiltration.eval2 p).translate2 F.E.degree2)),
      hsq, hsq, hNormSqEq, hm0]
  have hip : pairing2 (F.nodeFiltrationAtRadius v) (genericPoint.translate2 F.E.degree2) ≤ norm2 (F.nodeFiltrationAtRadius v) * norm2 (genericPoint.translate2 F.E.degree2) :=
    (le_abs_self _).trans (MetricCone.abs_inner_le_norm_mul_norm _ _)
  refine ⟨by rw [← hTranslateNorm]; exact hip, ?_⟩
  have hCountNonneg : (0 : ℝ) ≤ F.radius8 := Nat.cast_nonneg _
  have hRadiusNonneg : (0 : ℝ) ≤ F.E.degree2 := Nat.cast_nonneg _
  have hHeights := FourPointHeights.norm_le_of_boundedBy hz
  have hz2 := abs_le.1 (FourPointHeights.abs_degree_le hz)
  have hf := LocalModels.Data2.supportFiltration_eval_boundedBy F.E.toData2 hp0
  rw [← hErrorNonneg19] at hf
  have hf1 := FourPointHeights.norm_le_of_boundedBy hf
  have hf2 := abs_le.1 (FourPointHeights.abs_degree_le hf)
  have hzs : norm2 (F.nodeFiltrationAtRadius v) ≤ 2 * F.radius8 := by
    refine hSqLeImp _ _ (hnn _) (by positivity) ?_
    rw [show F.nodeFiltrationAtRadius v = (F.E.z v).translate2 F.radius8 from rfl, hsq]
    nlinarith [mul_le_mul hHeights hHeights (hnn _) hCountNonneg, mul_le_mul_of_nonneg_left hz2.2 hCountNonneg]
  have hTranslateLe : norm2 (genericPoint.translate2 F.E.degree2) ≤ 2 * F.E.degree2 := by
    refine hSqLeImp _ _ (hnn _) (by positivity) ?_
    rw [hsq]
    nlinarith [mul_le_mul hf1 hf1 (hnn _) hRadiusNonneg, mul_le_mul_of_nonneg_left hf2.2 hRadiusNonneg]
  calc pairing2 (F.nodeFiltrationAtRadius v) (genericPoint.translate2 F.E.degree2) ≤ norm2 (F.nodeFiltrationAtRadius v) * norm2 (genericPoint.translate2 F.E.degree2) := hip
    _ ≤ (2 * F.radius8) * (2 * F.E.degree2) := mul_le_mul hzs hTranslateLe (hnn _) (by positivity)
    _ = ((2 * F.radius8 : ℕ) : ℝ) * ((k * (2 * F.radius8) : ℕ) : ℝ) := by rw [hRadiusLe7]; push_cast; ring

end UniformNodeData

end ZetaTheory.Probabilistic
