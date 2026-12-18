/- Reading edition
Over algebraically closed K and bounded-step S, weight-projection step bounds equate
D'.supportFiltration at (s, 1) to (2*G) • S.pointFiltration (projectivePairEval f f'
s) ⊞₂ D.supportFiltration at (s, 1) under jet constraints and coprime f*y=f'*x.
-/

module

public import P.PrimeCoordinates.G.GradedSLTwoFiltrationBridge
public import P.PrimeCoordinates.S.SupportFiltrationGlobalSections
public import P.PrimeCoordinates.R.RationalSLTwoMatrixConstruction
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RationalSections
open LocalModels MetricCone
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteRankModel.{0} K} {m k : ℕ} {S : SL2GradedModel M} (hS : S.toIntegerGrading.boundedStepSet m)
  {D D' : Data2 M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = chartMatrix (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.IsStableUnderGradedShifts ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.pointFiltration (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : AffineCompatible b (fun v => weylOrUnipotent (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, RegularAt3 (s : OnePoint K) ((g * (diagonalTorus t * upperUnipotent β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonalTorus t * upperUnipotent β)) i j))
include hS hg hg' hy hz hc h₀

theorem map_proj_mem_shifted_generic_fiber_step {c : ℤ} {x : M.W} (hx : x ∈ toSubmodule2 ((D.supportFiltration.eval2 (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ toSubmodule2 ((D'.supportFiltration.eval2 (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := exists_ratFuncSL2Rep S hS
  obtain ⟨w, hw, hwMem⟩ := exists_mem_gen_specializesTo hg hx
  have hv' := R.specialization s _ g₀ h₀ _ _ (specializesTo_baseChange (R.π i) hwMem)
  have hw' := R.ratAction_mul_borel_mem_gen (z' := stepSubmodule D') hc (fun v a => hR ▸ stable_to_submodule S hS (hy v a))
    (fun v a j => hR ▸ stab_iff_unitSubmodule.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := mem_genericFiber_step_of_mem_gen (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, stepSubmodule, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact action_proj_mem_box_step S (weylOrUnipotent (l v)) (n v) (hy v a) j hu

theorem step_inf_le_modified_genericFiber_step (a a' : ℝ) : (((2 * G : ℕ) : ℝ≥0) • unitAction (S.ρ g₀) S.toIntegerGrading.filtration).step a ⊓ (D.supportFiltration.eval2 (s, 1)).step a' ≤
    (D'.supportFiltration.eval2 (s, 1)).step (a + a') := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine le_of_to_submodule_le fun x ⟨hx, hx'⟩ => ?_
  rw [← unitAction_smul, unitAction_step] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := mem_to_submodule_map_iff.1 hx
  have back : x₀ ∈ toSubmodule2 ((D.supportFiltration.eval2 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := stab_iff_unitSubmodule.1 ((endo_preserves_sections_and_fibers D (S.ρ g₀⁻¹).1 fun v a => S.stab_of_invariant (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.supportFiltration_eval_boundedBy hp).1]
  rw [← sum_Ico_proj_apply hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine toSubmodule_mono ((D'.supportFiltration.eval2 (s, 1)).anti ?_) (map_proj_mem_shifted_generic_fiber_step hS hg hg' hy hz hc h₀ back i)
    have := le_of_mem_scaled_filtration_step hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith

theorem genericFiber_eq_unitAction_box : D'.supportFiltration.eval2 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • unitAction (S.ρ g₀) S.toIntegerGrading.filtration ⊞₂ D.supportFiltration.eval2 (s, 1) := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (step_inf_le_modified_genericFiber_step hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.supportFiltration_degree_eq_sum hp, D.supportFiltration_degree_eq_sum hp, hz, Filtration2.firstMoment_box, Filtration2.firstMoment_smul, S.unit_action_eq_projective_filtration, firstMoment_pointFiltration, mul_zero, zero_add]

omit hc h₀ in
theorem genericFiber_eq_pointFiltration_box {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = finiteVanishingProduct n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (hProportional : f * y = f' * x) (s : K) :
    D'.supportFiltration.eval2 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.pointFiltration (projectivePairEval f f' s) ⊞₂ D.supportFiltration.eval2 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := exists_affineCompatible_of_jets (injective_chart_parameter hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := exists_triangular_factorization (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, hProportional]) s
  rw [genericFiber_eq_unitAction_box hS hg hg' hy hz hc h₀, S.unit_action_eq_projective_filtration, v₀, v₁]
  rfl

end AuxiliaryTheory.PrimeCoordinates.RationalSections
