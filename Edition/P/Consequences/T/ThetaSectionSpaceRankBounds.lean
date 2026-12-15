/- Reading edition
Uses the section zero bound to prove injectivity of derivative evaluation and derives
rank, analyticity, and multiplication properties for bivariate section spaces.
-/

module
public import P.Consequences.T.TorsionMultiplicityEstimateFramework

@[expose] public section

noncomputable section

namespace ArithmeticResults.EllipticTorsionTheory

namespace ThetaProductPropertiesOfThetaBounds

open TensorProduct

variable (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ)

def thetaSectionSpace (N : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | IsThetaSection Λ η N u}
  zero_mem' := ⟨differentiable_const 0, fun _ _ _ => by simp⟩
  add_mem' := fun {u v} hu hWitness => ⟨hu.1.add hWitness.1, fun ω hω z => by
    simp only [Pi.add_apply, hu.2 ω hω z, hWitness.2 ω hω z, mul_add]⟩
  smul_mem' := fun c u hu => ⟨hu.1.const_smul c, fun ω hω z => by
    simp only [Pi.smul_apply, smul_eq_mul, hu.2 ω hω z]; ring⟩

def jetAtZero (N : ℕ) : thetaSectionSpace Λ η N →ₗ[ℂ] Fin (2 * N + 1) → ℂ where
  toFun u k := iteratedDeriv k (u : ℂ → ℂ) 0
  map_add' u v := by
    ext k
    exact iteratedDeriv_add (u.2.1.contDiff.contDiffAt) (v.2.1.contDiff.contDiffAt)
  map_smul' c u := by
    ext k
    exact iteratedDeriv_const_smul_field c _

theorem section_derivative_eval_injective (hz : SectionZeroBound) {θ : ℂ → ℂ} (hθ : IsLatticeTheta Λ η θ) (N : ℕ) :
    Function.Injective (jetAtZero Λ η N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 : ∀ k < 2 * N + 1, iteratedDeriv k (u : ℂ → ℂ) 0 = 0 := fun k hk =>
    congrFun hu ⟨k, hk⟩
  rcases hz Λ η θ hθ N (2 * N + 1) u Unit (fun _ => 0) u.2 (fun _ _ _ => rfl)
    (fun _ k hk => h0 k hk) with h | h
  · exact Subtype.ext h
  · simp at h

theorem univariate_section_rank_le (hz : SectionZeroBound) {θ : ℂ → ℂ} (hθ : IsLatticeTheta Λ η θ) (N : ℕ) :
    Module.rank ℂ (thetaSectionSpace Λ η N) ≤ (2 * N + 1 : ℕ) := by
  simpa using (jetAtZero Λ η N).rank_le_of_injective (section_derivative_eval_injective Λ η hz hθ N)


def externalProduct (u v : ℂ → ℂ) (z : Fin 2 → ℂ) : ℂ := u (z 0) * v (z 1)

theorem separated_product_mem_entire {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (hWitness : Differentiable ℂ v) :
    externalProduct u v ∈ entireFunctions := fun z _ => by
  have h0 : AnalyticAt ℂ (u ∘ fun w : Fin 2 → ℂ => w 0) z :=
    (hu.analyticAt _).comp ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  have h1 : AnalyticAt ℂ (v ∘ fun w : Fin 2 → ℂ => w 1) z :=
    (hWitness.analyticAt _).comp ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  exact h0.mul h1

theorem is_theta_section_mul {N N' : ℕ} {u v : ℂ → ℂ} (hu : IsThetaSection Λ η N u) (hWitness : IsThetaSection Λ η N' v) :
    IsThetaSection Λ η (N + N') (u * v) := ⟨hu.1.mul hWitness.1, fun ω hω z => by
  simp only [Pi.mul_apply, hu.2 ω hω z, hWitness.2 ω hω z, Nat.cast_add, add_mul, Complex.exp_add]; ring⟩

theorem is_theta_section_update_of_mem {N : ℕ} {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ thetaProductSpace Λ η N) (z : Fin 2 → ℂ)
    (i : Fin 2) : IsThetaSection Λ η N fun t => f (Function.update z i t) := by
  change (fun t => f (Function.update z i t)) ∈ thetaSectionSpace Λ η N
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, v, hu, hWitness, rfl⟩ := hf
    fin_cases i
    · convert (thetaSectionSpace Λ η N).smul_mem (v (z 1)) hu using 1
      ext t
      simp [mul_comm]
    · convert (thetaSectionSpace Λ η N).smul_mem (u (z 0)) hWitness using 1
      ext t
      simp
  | zero => exact (thetaSectionSpace Λ η N).zero_mem
  | add f g _ _ hf hg => exact (thetaSectionSpace Λ η N).add_mem hf hg
  | smul c f _ hf => exact (thetaSectionSpace Λ η N).smul_mem c hf

theorem section_space_le_entire (N : ℕ) : thetaProductSpace Λ η N ≤ Subalgebra.toSubmodule entireFunctions := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, hWitness, rfl⟩
  exact separated_product_mem_entire hu.1 hWitness.1

theorem section_space_mul_le (N N' : ℕ) : thetaProductSpace Λ η N * thetaProductSpace Λ η N' ≤ thetaProductSpace Λ η (N + N') := by
  rw [thetaProductSpace, thetaProductSpace, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨u, v, hu, hWitness, rfl⟩, _, ⟨u', v', hu', hv', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨u * u', v * v', is_theta_section_mul Λ η hu hu', is_theta_section_mul Λ η hWitness hv', ?_⟩
  ext z
  simp only [Pi.mul_apply]
  ring

def sectionProductBilinear (N : ℕ) : thetaSectionSpace Λ η N →ₗ[ℂ] thetaSectionSpace Λ η N →ₗ[ℂ] (Fin 2 → ℂ) → ℂ :=
  LinearMap.mk₂ ℂ (fun u v => externalProduct u v) (fun u u' v => by ext z; simp [externalProduct, add_mul])
    (fun c u v => by ext z; simp [externalProduct, mul_assoc]) (fun u v v' => by ext z; simp [externalProduct, mul_add])
    (fun c u v => by ext z; simp [externalProduct]; ring)

theorem section_space_le_tensor_range (N : ℕ) :
    thetaProductSpace Λ η N ≤ LinearMap.range (TensorProduct.lift (sectionProductBilinear Λ η N)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, hWitness, rfl⟩
  exact ⟨(⟨u, hu⟩ : thetaSectionSpace Λ η N) ⊗ₜ (⟨v, hWitness⟩ : thetaSectionSpace Λ η N), by simp [sectionProductBilinear]; rfl⟩

theorem bivariate_section_rank_le (hz : SectionZeroBound) {θ : ℂ → ℂ} (hθ : IsLatticeTheta Λ η θ) (N : ℕ) :
    Module.rank ℂ (thetaProductSpace Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ) := by
  have h := univariate_section_rank_le Λ η hz hθ N
  calc Module.rank ℂ (thetaProductSpace Λ η N)
      ≤ Module.rank ℂ (LinearMap.range (TensorProduct.lift (sectionProductBilinear Λ η N))) :=
        Submodule.rank_mono (section_space_le_tensor_range Λ η N)
    _ ≤ Module.rank ℂ (thetaSectionSpace Λ η N ⊗[ℂ] thetaSectionSpace Λ η N) := rank_range_le _
    _ = Module.rank ℂ (thetaSectionSpace Λ η N) * Module.rank ℂ (thetaSectionSpace Λ η N) := rank_tensorProduct'
    _ ≤ ((2 * N + 1 : ℕ) : Cardinal) * ((2 * N + 1 : ℕ) : Cardinal) := mul_le_mul' h h
    _ = ((2 * N + 1) ^ 2 : ℕ) := by push_cast; ring

end ThetaProductPropertiesOfThetaBounds

theorem section_space_laws_of_zero_bound : ThetaProductPropertiesOfThetaBounds := by
  intro hz Λ η θ hθ N
  exact ⟨fun f hf => ⟨ThetaProductPropertiesOfThetaBounds.section_space_le_entire Λ η N hf, ThetaProductPropertiesOfThetaBounds.is_theta_section_update_of_mem Λ η hf⟩,
    ThetaProductPropertiesOfThetaBounds.section_space_mul_le Λ η N, ThetaProductPropertiesOfThetaBounds.bivariate_section_rank_le Λ η hz hθ N⟩

end ArithmeticResults.EllipticTorsionTheory
