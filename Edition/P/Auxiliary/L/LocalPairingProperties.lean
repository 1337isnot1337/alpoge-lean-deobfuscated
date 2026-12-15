/- Reading edition
Collects properties of local pairings for saturated families and filtrations, including
limit formulas via shifted jet filtrations, translation behavior, monotonicity,
change-of-basis invariance and scaling under Frobenius pullback.
-/

module
public import P.Auxiliary.S.SaturatedFiltrationInvariants
import P.Auxiliary.L.LocalPairingDiscretizationAndLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section EvaluationDefects
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 otherFamily4 : SaturatedFamily M) (c c' : SaturatedFiltration M)
theorem shiftedJetFiltration_box (z z' : M.F) (q : ℕ) : shiftedJetFiltration (z ⊞₂ z') q = shiftedJetFiltration z q ⊞₂ coordinateFiltration fun _ => z' := by
  rw [shiftedJetFiltration, shiftedJetFiltration, box_coordinateFiltration]; simp only [Filtration2.box_translate_left]
theorem dist_shiftedJetFiltration_sq (z z' : M.F) (q : ℕ) : dist (shiftedJetFiltration z q) (shiftedJetFiltration z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_shiftedJetFiltration, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
theorem shiftedJetFiltration_geodesic (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shiftedJetFiltration (interp z z' t) q = interp (shiftedJetFiltration z q) (shiftedJetFiltration z' q) t := by
  rw [shiftedJetFiltration, shiftedJetFiltration, shiftedJetFiltration, coordinateFiltration_interpolate _ _ ht]; congr 1; funext i
  exact isometry_map_geodesic (Filtration2.isometry_shift ((i : ℕ) : ℝ)) z z' ht
theorem SaturatedFiltration.genericFiber_measure_eq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.eval2 p).extendedGroupLaw = (c.eval2 p').extendedGroupLaw := by
  refine Filtration2.extendedGroupLaw_eq_of_tail _ fun a => ?_
  rw [Filtration2.distribution_Ici]
  show FiniteRankModel.size2 ((c.step a).eval2 p') = FiniteRankModel.size2 ((c.step a).eval2 p)
  rw [SaturatedFamily.dim_eval_eq_growthRate _ hp', SaturatedFamily.dim_eval_eq_growthRate _ hp]
theorem SaturatedFiltration.degree_nonneg : 0 ≤ c.degree4 := integral_nonneg fun a => (c.step a).degree_nonneg
include hg
theorem SaturatedFamily.tendsto_localPairing (z : M.F) : Tendsto (fun q : ℕ => (pairing2 (shiftedJetFiltration z q) (Filtration2.indicator2 (𝔟.jets g q)) -
    pairing2 (shiftedJetFiltration (0 : M.F) q) (Filtration2.indicator2 (𝔟.jets g q))) / q) atTop (𝓝 (𝔟.localPairing g z)) := 𝔟.tendsto_jetPairing_div hg z
theorem SaturatedFiltration.tendsto_localPairing (z : M.F) : Tendsto (fun q : ℕ => (pairing2 (shiftedJetFiltration z q) (c.jets g hg q) -
    pairing2 (shiftedJetFiltration (0 : M.F) q) (c.jets g hg q)) / q) atTop (𝓝 (c.localPairing g z)) :=
  (c.tendsto_normalized_jet_integral hg z).congr fun q => by rw [integral_div, ← (c.jetPairing_eq_integral hg z q).2]
theorem SaturatedFamily.localPairing_eq_truncated {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) : 𝔟.localPairing g z = 𝔟.truncatedLocalPairing g z R := 𝔟.localPairing_eq_truncated_of_integer hg hz
theorem SaturatedFiltration.localPairing_eq_truncated {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) : c.localPairing g z = c.truncatedLocalPairing g z R := by
  unfold SaturatedFiltration.localPairing SaturatedFiltration.truncatedLocalPairing; congr 1; funext a; rw [(c.step a).localPairing_eq_truncated_of_integer hg hz]
theorem SaturatedFamily.localPairing_eq_integral_discretize (z : M.F) :
    𝔟.localPairing g z = ∫ θ in (0 : ℝ)..1, 𝔟.localPairing g ((z.translate2 θ).discretize 1 0 one_pos) := 𝔟.localPairing_eq_discretized_average hg z
theorem SaturatedFamily.extension_zero : 𝔟.localPairing g 0 = 0 := 𝔟.localPairing_zero hg
theorem SaturatedFamily.extension_shift (z : M.F) (a : ℝ) : 𝔟.localPairing g (z.translate2 a) = 𝔟.localPairing g z + a * 𝔟.growthRate :=
  𝔟.localPairing_eq_add_of_jetEnergy hg hg (m := a * 𝔟.growthRate) fun q => by rw [𝔟.jetEnergy_translate hg]
theorem SaturatedFamily.localPairing_const (S : M.Sub Unit) (z : M.F) : (SaturatedFamily.const S).localPairing g z = pairing2 (Filtration2.indicator2 S) z := by
  simpa [SaturatedFamily.localPairing_zero _ hg] using SaturatedFamily.localPairing_eq_add_of_jetEnergy (SaturatedFamily.const S) (𝔠 := SaturatedFamily.const S) hg hg (z := 0) (z' := z)
    (m := pairing2 (Filtration2.indicator2 S) z) fun q => by rw [SaturatedFamily.jetEnergy_const hg, SaturatedFamily.jetPairing_zero, zero_add]
theorem SaturatedFamily.localPairing_mono2 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.localPairing g z ≤ 𝔟.localPairing g z' := 𝔟.localPairing_mono hg h
theorem SaturatedFamily.extension_sub_mono (hFamily14 : otherFamily4 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.localPairing g z - otherFamily4.localPairing g z ≤ 𝔟.localPairing g z' - otherFamily4.localPairing g z' := by
  have t := fun (𝔞 : SaturatedFamily M) (y : M.F) => 𝔞.tendsto_jetPairing_div hg y
  refine le_of_tendsto_of_tendsto' ((t 𝔟 z).sub (t otherFamily4 z)) ((t 𝔟 z').sub (t otherFamily4 z')) fun q => ?_
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [SaturatedFamily.jetEnergy_sub_le_of_le 𝔟 otherFamily4 (g := g) hFamily14 h q]) q.cast_nonneg
theorem SaturatedFamily.localPairing_eq_of_first_row_smul {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.localPairing g' z = 𝔟.localPairing g z := by
  simpa using 𝔟.localPairing_eq_add_of_jetEnergy hg hg' (m := 0) fun q => by simp [𝔟.jetEnergy_eq_of_first_row_proportional hg hg' h z q]
theorem SaturatedFamily.extension_of_step_window {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.localPairing g z = pairing2 (Filtration2.indicator2 (𝔟.eval2 (kernelVector g))) z := by
  have hp : kernelVector g ≠ 0 := fun h => hg (by
    simp only [kernelVector, Prod.mk_eq_zero, neg_eq_zero] at h; rw [Matrix.det_fin_two, h.1, h.2]; ring)
  obtain ⟨y, rfl⟩ : ∃ y : M.F, z = y.translate2 a :=
    ⟨z.translate2 (-a), by rw [Filtration2.translate2_translate2, neg_add_cancel, Filtration2.translate_zero]⟩
  simp only [Filtration2.step_translate, sub_self] at h₀ h₁
  rw [SaturatedFamily.extension_shift hg 𝔟, 𝔟.localPairing_eq_genericFiber_gram hg (fun b hb => top_unique (h₀.symm.le.trans (y.anti hb)))
    (fun b hb => by simpa using h₁ (b + a) (by linarith)), Filtration2.inner_translate_right, Filtration2.degree_indicator]
  show _ = _ + a * FiniteRankModel.size2 (𝔟.eval2 (kernelVector g)); rw [SaturatedFamily.dim_eval_eq_growthRate _ hp]
set_option linter.unusedSectionVars false in
theorem SaturatedFamily.local_pairing_change_coordinates (γ : GL (Fin 2) K) (z : M.F) : (𝔟.changeCoordinates γ).localPairing (g * γ) z = 𝔟.localPairing g z := by
  simp only [SaturatedFamily.localPairing, SaturatedFamily.jets_change_coordinates]
theorem SaturatedFamily.local_pairing_hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (z : M.F) :
    (𝔟.hom φ).localPairing g (FiniteRankModel.mapFiltration φ hφ z) = 𝔟.localPairing g z := by
  simpa using 𝔟.localPairing_eq_add_of_jetEnergy (𝔠 := 𝔟.hom φ) hg hg (m := 0) fun q => by simp [𝔟.jetEnergy_map_of_dim_preserving φ hφ z q]
omit hg in
theorem SaturatedFamily.local_pairing_frobenius_scaling (Λ : FrobeniusData K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).localPairing (chartMatrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.localPairing (chartMatrix (Λ.up 1 s)) z := by
  have hd : ∀ t : OnePoint K, (chartMatrix t).det ≠ 0 := fun t => by rw [det_chartMatrix]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_jetPairing_div (hd s) ((Λ.q : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m Λ.q_pos) tendsto_id))
    (((𝔟.tendsto_jetPairing_div (hd (Λ.up 1 s)) z).const_mul (Λ.q : ℝ)).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Function.comp_def, SaturatedFamily.jetEnergy_pull_frobenius]
  push_cast
  field_simp
end EvaluationDefects
end LocalModels
end AuxiliaryTheory
