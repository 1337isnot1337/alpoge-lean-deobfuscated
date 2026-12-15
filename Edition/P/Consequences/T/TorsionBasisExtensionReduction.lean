/- Reading edition
Combines auxiliary estimates and an extension hypothesis in a torsion basis argument,
using an elementary identity for two-component vectors over ℤ/pℤ.
-/

module
public import P.Consequences.T.ThetaOrbitCyclotomicAuxiliaryCriteria
public import P.Arithmetic.S.SubsetTensorActionAssembly
public import P.Arithmetic.W.WeilSumGaloisCompatibility
public import P.Arithmetic.F.FiniteThetaSumLocalOrderBound
public import P.Arithmetic.C.ConjugateBoundsForTensorActionSums
public import P.Arithmetic.W.WeilEntryConjugateBound
public import P.Arithmetic.F.FundamentalDomainEtaThetaBounds
public import P.Arithmetic.D.DiscriminantOrE4LowerBound
public import P.Arithmetic.T.ThetaEtaModularFormsFromQSeries
public import P.Arithmetic.C.ComplexEmbeddingAutomorphism
public import P.Arithmetic.S.SubsetTensorActionExpansion

@[expose] public section

namespace ArithmeticResults

open StatementData ArithmeticCore.ExtendedVars.HasNormalizerImage
open scoped MatrixGroups

private lemma fin_two_one_mul_eq {p : ℕ} (a : Fin 2 → ZMod p) : ![a 0, 1 * a 1] = a := by
  ext i
  fin_cases i <;> simp

theorem torsion_reduction_of_extension : ModularInputsToThetaAuxiliary := by
  intro hTLower hLocalIdeal hGaloisCompat hExtension F _ _ W p n s k _ κ ρ ι τ μ e f ζ H x hΔ hp hT hS hW hMinConjHeight he hf hζ hσ hH
    hx
  classical
  have hCombined : CyclotomicValueFromSubgroupSum :=
    theta_inputs_assembly weil_sum_galois_compatible tensor_action_sum_consequence finite_sum_order_bound_of_modular
      conjugate_bound_of_tensor_estimates theta_eta_forms_of_transformation embeddings_differ_by_automorphism weil_entries_conj_bounded
      fundamental_domain_eta_theta_bounds discriminant_or_E4_lower
  have hprim : IsPrimitiveRoot ζ p := NormalizerSumGaloisDescent.isPrimitiveRoot_of_map_stdAddChar ι ζ hζ
  refine hCombined hTLower hLocalIdeal hGaloisCompat hExtension F W p n s k κ ρ H ι τ μ f ζ hΔ hp hT hS hW hMinConjHeight hf hζ ?_ ?_
  · intro σ hSigmaFixesZeta
    obtain ⟨t, g, ht, hact, hGSpec⟩ := hσ σ
    obtain rfl : t = 1 := NormalizerSumGaloisDescent.exponent_eq_one_of_root_fixed hprim (by rw [← ht, hSigmaFixesZeta])
    refine ⟨g, hH σ g fun a => ?_, hGSpec⟩
    rw [hact a, fin_two_one_mul_eq]
  · intro h0
    apply hx
    have h1 : tensorActionSum ρ H (thetaComponent κ τ) =
        sumTensorActions ρ (Finset.univ.filter (· ∈ H)) (thetaComponent κ τ) := rfl
    rw [h1, h0]
    rfl

end ArithmeticResults
