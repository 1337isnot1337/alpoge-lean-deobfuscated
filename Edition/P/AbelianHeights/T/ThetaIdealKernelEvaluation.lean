/- Reading edition
Characterizes kernels of pointwise theta evaluation maps by vanishing of the
coefficient-mapped polynomial at all arguments, and uses this for a conjugation
compatibility statement about theta ideals.
-/

module
public import P.AbelianHeights.G.GaloisConjugationOfThetaConstants

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private lemma eval_two_hom_apply_eq_eval_map {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P z = eval (fun c => θ c z) (P.map f) := by
  rw [eval_map, coe_eval₂Hom]
  exact MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P

private lemma mem_ker_evaluation_iff {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ) ↔
      ∀ z, eval (fun c => θ c z) (P.map f) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  simp only [eval_two_hom_apply_eq_eval_map, Pi.zero_apply]

theorem theta_conjugation_compatibility : AutTransformationImpliesConjugateRealization := by
  intro hcyc hInput g M hM hconj τ hτ L _ _ i y hy hζ F _ _ ρ hρ s k hk hPhiZeta σ hσ
  obtain ⟨φ, hφ⟩ := hInput L i s
  obtain ⟨ζ₁, hζ₁⟩ := (hcyc M hM L i s hζ).1
  have hPhiGen : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k := by
    rw [← hζ₁, hφ, hPhiZeta ζ₁ hζ₁]
  obtain ⟨τ', κ', hτ', hKappa, hrel⟩ := hconj φ k hk hPhiGen σ hσ τ hτ
  obtain ⟨hyMem, hyEq⟩ := hy
  have hcomp : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  refine ⟨τ', κ' * φ hyMem, hτ', ?_, ?_⟩
  · ext P
    rw [hρ, thetaRelationIdeal, thetaRelationIdeal2, mem_ker_evaluation_iff,
      mem_ker_evaluation_iff, hrel, map_map, hcomp]
  · rw [hKappa, hyEq]
    funext c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ, mul_assoc]

end ArithmeticCore.AbelianHeights2
