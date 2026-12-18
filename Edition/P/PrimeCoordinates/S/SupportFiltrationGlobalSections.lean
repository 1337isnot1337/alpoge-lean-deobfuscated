/- Reading edition
For D.g v = chartMatrix (b v), maps sections, shift spans, and saturated families (c
+ e ≤ D.totalRadius + 1) into gen b (stepSubmodule D) c. Over algebraically closed K,
characterizes (D.supportFiltration.eval2 (s, 1)).step c as its specializations at s.
-/

module

public import P.PrimeCoordinates.P.PolynomialTensorsAndSaturatedFamilies
public import P.Auxiliary.S.SupportFiltrationTransformations
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RationalSections
open LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

def stepSubmodule (D : Data2 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := toSubmodule2 ((D.z v).step a)

variable {D : Data2 M k} {b : Fin k → K}
theorem stepSubmodule_antitone (v : Fin k) : Antitone (stepSubmodule D v) := fun _ _ h => toSubmodule_mono ((D.z v).anti (Int.cast_le.2 h))
theorem stepSubmodule_eq_bot_of_gt (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : stepSubmodule D v a = ⊥ := by
  have h : (D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()

variable (hg : ∀ v, D.g v = chartMatrix (b v : OnePoint K))
include hg
theorem injective_chart_parameter : Function.Injective b := fun v w h => by_contra fun hNe => by
  simpa [hg, chartMatrix, h] using D.pairwise_first_rows_independent hNe
theorem productPolynomial_eq_nodePoly : D.denominatorPolynomial = nodePoly b fun v => 2 * D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, linearForm, chartMatrix, sub_eq_add_neg]
theorem mem_iff_forall_shifted_step {e : ℕ} {x : Fin e → M.W} : x ∈ (D.sectionSpace e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ stepSubmodule D v (D.R v - (j : ℕ))) ∧ matrixAction M.W (symPowMatrix (chartMatrix (b v : OnePoint K)) e) u = x := by
  rw [Data2.sectionSpace, ← Finset.inf_univ_eq_iInf, SubmoduleModel.Sub.mem_finset_inf]
  simp only [Finset.mem_univ, forall_const, SubmoduleModel.Sub.mem_map2, mem_productSub_iff, hg, stepSubmodule,
      mem_to_submodule_iff_const_mem, Int.cast_sub, Int.cast_natCast]

theorem globalSection_of_mem_sections {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.sectionSpace e).1) {c :
    ℤ} (hc : c + e ≤ D.totalRadius + 1) :
    IsGlobalSection b (stepSubmodule D) c ((polyToRatFunc (nodePoly b D.R))⁻¹ • polyTensor K e x) := by
  refine ⟨fun v => ?_, fun s hs => smul_mem_regularTensor (inv_mem_regularSubalgebra (eval_nodePoly_ne_zero _ hs))
      (mem_regularTensor_of_specializesTo (specializesTo_polyTensor_evalRow s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_iff_forall_shifted_step hg).1 hx v
    obtain ⟨q, hq, e⟩ := nodePoly_factor_at D.R (injective_chart_parameter hg) v
    rw [polyTensor_chartMatrix_symPow, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert tmul_mem_localLattice _ (inv_mem_regularSubalgebra hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, algebraMap_X_sub_C, neg_sub, zpow_sub₀ (xSubC_ne_zero _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [polyTensor_apply, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine tmul_mem_local_sections (X_zpow_mul_div_mem_infty c (nodePoly_ne_zero _ _) ?_) trivial
    rw [natDegree_X_pow, natDegree_nodePoly]
    have := j.2
    rw [Data2.totalRadius] at hc
    omega

theorem polyTensor_mem_gen_of_sections {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.sectionSpace e).1) {c :
    ℤ} (hc : c + e ≤ D.totalRadius + 1) :
    polyTensor K e x ∈ gen b (stepSubmodule D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (algebraMap_ne_zero2 (nodePoly_ne_zero b D.R)))).1
    (Submodule.subset_span (globalSection_of_mem_sections hg hx hc))

theorem polyTensor_mem_gen_of_shiftSpan {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.shiftSpan e e').1) {c : ℤ}
    (hc : c + e ≤ D.totalRadius + 1) : polyTensor K e' x ∈ gen b (stepSubmodule D) c := by
  have hComapLe : (D.shiftSpan e e').1 ≤ ((gen b (stepSubmodule D) c).restrictScalars K).comap (polyTensor K e') := by
    rw [Data2.shiftSpan, ← Finset.sup_univ_eq_iSup, SubmoduleModel.Sub.val_finset_sup]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, polyTensor_multMatrix hi]
    exact Submodule.smul_mem (gen b (stepSubmodule D) c) _ (polyTensor_mem_gen_of_sections hg hγ hc)
  exact hComapLe hx

theorem polyTensor_mem_gen_of_saturated {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.saturatedFamilyAt e e).1)
    {c : ℤ} (hc : c + e ≤ D.totalRadius + 1) :
    polyTensor K e y ∈ gen b (stepSubmodule D) c := by
  have h := polyTensor_mem_gen_of_shiftSpan hg (c := c) (by omega) (SubmoduleModel.Sub.mem_comap2.1 hy) (by omega)
  rw [productPolynomial_eq_nodePoly hg, polyTensor_multMatrix (by simp [natDegree_nodePoly, Data2.totalRadius, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (algebraMap_ne_zero2 (nodePoly_ne_zero _ _))).1 h

theorem coeff_mem_shiftedStep_of_nodePoly {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ filteredLocalSections (b v)
    (stepSubmodule D v))
    (h : ∑ j : Fin e, polyToRatFunc ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j =
        polyToRatFunc (nodePoly b D.R) • w) (j : Fin e) :
    u j ∈ stepSubmodule D v (D.R v - (j : ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := nodePoly_factor_at D.R (injective_chart_parameter hg) v
  have hr := xSubC_zpow_mul_co_mem_regular (stepSubmodule_antitone v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine coeff_eq_zero_of_X_sub_C_pow_dvd (c := b v) (fun j => φ (u j)) j
    (X_sub_C_pow_dvd_of_regular (mul_mem (algebraMap_mem_regularSubalgebra (b v) q) hr) ?_)
  have hu : xSubC (b v) ^ D.R v = xSubC (b v) ^ ((j : ℕ) + 1) * xSubC (b v) ^ ((D.R v : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (xSubC_ne_zero _)]
    congr 1; push_cast; ring
  rw [← co_sum_tmul, h, map_smul, e, map_mul, map_pow, algebraMap_X_sub_C, hu, smul_eq_mul]
  ring

variable [IsAlgClosed K]
theorem exists_mem_sections_of_globalSection {c : ℤ} {w} (hw : IsGlobalSection b (stepSubmodule D) c w) {e :
    ℕ} (he : (D.totalRadius : ℤ) < c + e) :
    ∃ x ∈ (D.sectionSpace e).1, polyTensor K e x = polyToRatFunc (nodePoly b D.R) • w := by
  have hP := algebraMap_ne_zero2 (nodePoly_ne_zero b D.R)
  obtain ⟨e', y, hy⟩ := exists_polynomial_of_regular_at_finite (w := polyToRatFunc (nodePoly b D.R) • w) fun s => by
    by_cases hs : ∀ v, s ≠ b v
    · exact smul_mem_regularTensor (algebraMap_mem_regularSubalgebra s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := nodePoly_factor_at D.R (injective_chart_parameter hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, algebraMap_X_sub_C]
      exact smul_mem_regularTensor (algebraMap_mem_regularSubalgebra _ q)
          (xSubC_pow_smul_mem_regularTensor  (stepSubmodule_eq_bot_of_gt v) (hw.node v))
  obtain ⟨x, hx⟩ := exists_polyTensor_degree_bound y (nodePoly_ne_zero b D.R) (c := c) (e := e) (by rwa [natDegree_nodePoly])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (mem_iff_forall_shifted_step hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd : IsUnit (symPowMatrix (chartMatrix (b v : OnePoint K)) e).det :=
    (det_symPowMatrix_ne_zero (by rw [det_chartMatrix]; exact one_ne_zero) e).isUnit
  have hu : matrixAction M.W (symPowMatrix (chartMatrix (b v : OnePoint K)) e)
      (matrixAction M.W (symPowMatrix (chartMatrix (b v : OnePoint K)) e)⁻¹ x) = x := by
    rw [matrixAction_comp_apply, Matrix.mul_nonsing_inv _ hd, matrixAction_one_apply]
  exact ⟨_, coeff_mem_shiftedStep_of_nodePoly hg v (hw.node v) (by rw [← polyTensor_chartMatrix_symPow, hu, hx, hy]), hu⟩

theorem mem_genericFiber_step_of_mem_gen {c : ℤ} {w} (hw : w ∈ gen b (stepSubmodule D) c) {s : K} {x : M.W} (hx : SpecializesTo s w x) :
    x ∈ toSubmodule2 ((D.supportFiltration.eval2 (s, 1)).step c) := by
  refine eval_mem_generic_fiber (D.generatedFamily (D.stepIndex c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := exists_mem_sections_of_globalSection hg hw (e := D.stepIndex c) (by rw [Data2.stepIndex, Int.ceil_intCast]; omega)
  exact ⟨_, nodePoly_ne_zero b D.R, _, y, D.sections_le_saturatedFamily le_rfl hy, e.symm⟩

theorem exists_mem_gen_specializesTo {c : ℤ} {s : K} {x : M.W} (hx : x ∈ toSubmodule2 ((D.supportFiltration.eval2 (s, 1)).step c)) :
    ∃ w ∈ gen b (stepSubmodule D) c, SpecializesTo s w x := by
  rw [D.supportFiltration_eval_step, D.eval_generatedFamily_eq_diagonal _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ specializesTo_polyTensor_evalRow s _ y⟩
  rcases le_or_gt (c + D.stepIndex c) (D.totalRadius + 1) with hc | hc
  · exact polyTensor_mem_gen_of_saturated hg hy hc
  · have h₀ : D.stepIndex c = 0 := by rw [Data2.stepIndex, Int.ceil_intCast] at hc ⊢; omega
    have : IsEmpty (Fin (D.stepIndex c)) := h₀ ▸ Fin.isEmpty
    simp [polyTensor_apply]

end AuxiliaryTheory.PrimeCoordinates.RationalSections
