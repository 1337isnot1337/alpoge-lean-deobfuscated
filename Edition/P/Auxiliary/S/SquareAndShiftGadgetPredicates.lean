/- Reading edition
Defines square and shift gadget predicates and shift encodings, derives square gadgets
from four-vertex representations, establishes existence of suitable encodings, and proves
monotonicity in the parameters.
-/

module
public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2
public import P.Auxiliary.A.AdmissibleParameterExistence
import P.Auxiliary.R.RowGadgetFromFourVertexRepresentation
import P.Auxiliary.T.TransitiveTemplateSizeAssembly

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def hasSquareGadget [Val] (D j : ℕ) (p : GadgetParams) (l s : ℕ) : Prop := ∃ A : SideFactorFamily (LatticeExpression l), IsEqualityFactorization D j p A ∧
  ∀ row st side, hasCubeInputSize s (A row st side) ∧ ∀ a, VarsInRange j (j + 1) (A row st side a) ∧ norm2 D (A row st side a) ≤ 2 ^ (2 * s)
def hasShiftGadget [Val] (D j : ℕ) (p : GadgetParams) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : TranslationFactorFamily (LatticeExpression l) H G β ld, IsPermutationFactorization D j p fl (· + q) A ∧
  ∀ st v, hasCubeInputSize s (A st v) ∧ ∀ a, VarsInRange j (j + 1) (A st v a) ∧ norm2 D (A st v a) ≤ 2 ^ (2 * s)

theorem hasSquareGadget_of_rows [Val] {D j l s : ℕ} {p : GadgetParams} (h : HasFourVertexRepresentation D j p 4 (2 ^ l) s) :
    hasSquareGadget D j p l (1000 * (s + 2 ^ l)) := by
  obtain ⟨A, hA, hW⟩ := exists_row_gadget h
  exact ⟨A, hA, hW⟩

def shiftEncoding {k d : ℕ} (g : Fin d → BinaryVector k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.Has2 j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → hasShiftGadget D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * size2 (2 ^ l)⟩ l
      (K * 2 ^ l * size2 (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem exists_shift_encoding (h : PermutationApproximationHypothesis) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → BinaryVector k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, shiftEncoding g β ld K C C' b n φ := by
  obtain ⟨baseBound, hR⟩ := h
  refine ⟨baseBound + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hDAux, hBetaAux, hg, hGAux, n₀, b, hN⟩ := hR ν k₀
  obtain ⟨n₁, hn₁⟩ := GroupTensor.exists_threshold_exp_bound b
  have hβ : 0 < β := lt_of_lt_of_le hd hBetaAux
  set K := GroupTensor.totalWidth (2 ^ k) d β ld with hKEq
  have hK0 : 0 < K := by simp only [hKEq, GroupTensor.totalWidth]; omega
  refine ⟨k, hk, d, g, β, ld, hd, hDAux, hβ, by nlinarith, n₀ + n₁ + 2 * K, b, K, hK0, fun C C' n hC hC' hn => ?_⟩
  have hS : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hOneLeCPrime : 1 ≤ C' := le_trans (by nlinarith) hC'
  have e := Nat.mul_le_mul_left (n₀ + n₁ + 2 * K) hS
  obtain ⟨φ, hφ, hA⟩ := GroupTensor.cayley_graph_tensor_realization (J := (C + C' + b) * n) hd hβ hg
    (hN C C' n hC hOneLeCPrime (by nlinarith) ) le_rfl hC hC' (by nlinarith) (hn₁ (C + C') n (by omega) (by nlinarith))
  exact ⟨φ, hφ, fun V D j l hV hD hm hl q => hA V D j l hV hD hm hl q⟩

lemma hasSquareGadget.mono [Val] {D j l s s' : ℕ} {p p' : GadgetParams} (h : hasSquareGadget D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : hasSquareGadget D j p' l s' := by
  obtain ⟨A, ⟨ψ, hψ, hA⟩, hW⟩ := h
  refine ⟨A, ⟨ψ, fun x => (hψ x).mono h1 h2 h3 h4, hA⟩, fun row st side => ⟨of_size_le (hW row st side).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW row st side).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
lemma hasShiftGadget.mono [Val] {D j l s s' β ld : ℕ} {p p' : GadgetParams} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : hasShiftGadget D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : hasShiftGadget D j p' l s' fl β ld := by
  intro q
  obtain ⟨A, hA, hW⟩ := h q
  refine ⟨A, fun x => (hA x).mono h1 h2 h3 h4, fun st v => ⟨of_size_le (hW st v).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW st v).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
