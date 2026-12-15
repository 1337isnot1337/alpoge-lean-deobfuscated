/- Reading edition
Repeats the rational specialization lemmas in a parallel namespace, describing how integer
polynomial evaluations behave under a ring homomorphism defined on a subring, with values
in a base field.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.H.HypersurfaceModelStatementsGeneric
import P.AdditionalResults.D.DerivationsAndAlgebraicMembership
import P.AdditionalResults.L.LiftingBoundedAlgebraicFamilies
import P.AdditionalResults.S.SeparableRelationFromPackedStages
import P.AdditionalResults.D.DerivationsOnTranscendenceBases
set_option autoImplicit false

namespace ValuationHeights3.RationalSpecialisation2
end ValuationHeights3.RationalSpecialisation2
namespace DynamicalHeightDescent.RationalSpecialisation2
open ValuationHeights3 ValuationHeights3.RationalSpecialisation2
variable [HeightEliminationData]
open MvPolynomial Set SupplementaryConsequences SupplementaryConsequences.B SupplementaryConsequences.B.Z DynamicalHeightDescent.M ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.SubstMap ArithmeticCore.HeightGrowth
open ArithmeticCore.V (RationalPoint2)
open Fintype (card)
theorem two_pow_le_tower2 (k : ℕ) : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem type_invariant_specialisation_transfer : TypeInvariantSpecialisationTransfer := fun ι K F _ _ _ _ _ _ g β b P t ⟨τ, κ, _, _, Y, c, hDegreeCond, h⟩ => by
  obtain ⟨μ, R, -, n, r, k⟩ := SupplementaryConsequences.exists_basis_rank_le_card_sq ι τ κ F g g Y b c hDegreeCond
  have x : ∀ {j}, Le j (T 0 g) g := .pairSub (self_le_T 0 g)
  have l : certificateBound g g ≤ T 8 g := by
    unfold certificateBound
    exact boostedConfig 8 0 (.pow (.add (.add x x) .discriminant_estimates_le_bound) (.mul .discriminant_estimates_le_bound (.pow (.add x .discriminant_estimates_le_bound) .discriminant_estimates_le_bound)))
  rw [h, h]
  exact k K β (fun o => n (t.1 μ o)) fun q m => t.2 q (bounded_mono183 (r q m).1 l) (r q m).2

variable {K σ : Type} [Field K] {z : RationalPoint2 K BaseField}
theorem evalCoeffs (a : z.A) : z.val a = z.φ a := dif_pos a.2
theorem val_zero10 : z.val 0 = 0 := (evalCoeffs 0).trans (map_zero _)
theorem nz {c : K} (m : c ∈ z.A) (m' : c⁻¹ ∈ z.A) (o : z.val c = 0) : c = 0 := by_contra fun n => by
  have := congrArg z.φ (Subtype.ext (mul_inv_cancel₀ n) : (⟨c, m⟩ : z.A) * ⟨_, m'⟩ = 1)
  rw [map_mul, (evalCoeffs ⟨c, m⟩).symm.trans o, zero_mul, map_one] at this
  exact zero_ne_one this
theorem aeval_mem_and_val_eq {x : σ → K} {b : σ → BaseField} (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = b i) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval b P := by
  let x' : σ → z.A := fun i => ⟨x i, (v i).1⟩
  have hAevalCoe : ((aeval x' P : z.A) : K) = aeval x P := aeval_mem_of_total_degree_le z.A.subtype x' P
  rw [← hAevalCoe, evalCoeffs, aeval_mem_of_total_degree_le]
  exact ⟨(aeval x' P).2, congrArg (aeval · P) (funext fun i => (evalCoeffs (x' i)).symm.trans (v i).2)⟩
theorem sub2 (x : σ → K) : ∃ (Ω : Type) (_ : Field Ω) (φ : Ω →+* K) (β : σ → Ω), φ ∘ β = x ∧ Subfield.closure (range β) = ⊤ := by
  let β : σ → Subfield.closure (range x) := fun i => ⟨x i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨_, inferInstance, Subfield.subtype _, β, rfl, top_unique fun a _ => ?_⟩
  obtain ⟨a', m, e⟩ := Subfield.closure_le (t := (Subfield.closure (range β)).map (Subfield.subtype _)).2
    (range_subset_iff.2 fun i => ⟨β i, Subfield.subset_closure ⟨i, rfl⟩, rfl⟩) a.2
  exact Subtype.ext e ▸ m
theorem exists_int_lift_of_reduction : ExistsGradedFamilySpecialisation := by
  intro ι _ b S k G hk hG a e
  classical
  have hTPos := self_le_T 2 k
  have hTLarge : 65536 ≤ T 2 k := large_T 2 k
  choose ρ hBound80 r d using fun i => Counting5.of_packed_stages BaseField S _ (b i) k (fun h => e (exceptional_mono3 h (le_tower3 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι → K) (z : RationalPoint2 K BaseField), InvMemOfValNeZero z ∧
      (∀ i, x i ∈ z.A ∧ z.val (x i) = b i) ∧ (∀ i ∉ S, aeval (fun o : Option S => o.elim (x i) fun t : S => x t) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : S => x t := by
    obtain ⟨K, _, c, x, z, lc, v, s, i⟩ := Z.lift (π := Empty) (Sum.elim b Empty.elim) ρ r d
    exact ⟨K, _, c, x ∘ .inl, z, lc, fun i => v (.inl i), s, i.comp Sum.inl Sum.inl_injective⟩
  have A : ∀ i, AlgOfSize2 (T 2 k) (fun t : S => x t) (x i) := fun i => if m : i ∈ S then exceptional_mono3 (alg_of_size_coordinate (fun t : S => x t) ⟨i, m⟩) (by omega) else
    ⟨ρ i, fun o => d i (by simp [o]), bounded_mono183 (hBound80 i) (boostedConfig 1 1 (Le.mul (j := 0) (.pairSub (two_pow_le_tower2 k)) (.pairSub (self_le_T 1 k)))), s i m⟩
  have c : card S + card ι ≤ T 2 k := by
    have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
    omega
  have ty : ∀ R, Bounded2 G R → aeval b R = 0 → aeval x R = 0 := fun R hBounded27 h => by_contra fun n => n (nz (aeval_mem_and_val_eq v R).1
    (mem_valuationRing_of_quotOfSize lc v (ε := Subtype.val) ⟨i, c.trans hG, fun i => exceptional_mono3 (A i) hG⟩ (fun h => e (exceptional_mono3 h (T_mono (by omega) le_rfl)))
      ⟨1, R, b1, hBounded27, n, by rw [map_one, mul_inv_cancel₀ n]⟩) ((aeval_mem_and_val_eq v R).2.trans h))
  obtain ⟨Ω, _, φ, β, rfl, top⟩ := sub2 x
  have := φ.charZero
  have tr : ∀ i (P : MvPolynomial _ ℤ), φ (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) P) =
      aeval (fun o : Option S => o.elim ((φ ∘ β) i) fun t : S => (φ ∘ β) t) P := fun i P => (aeval_mem_of_total_degree_le φ _ P).trans (by rw [comp_option_elim]; rfl)
  have hAlgIndep : AlgebraicIndependent ℚ fun t : S => β t := .of_comp φ.toRatAlgHom i
  have hRootProp : ∀ i, AlgOfSize2 (T 2 k) (fun t : S => β t) (β i) := fun i => (A i).imp fun H h => ⟨h.1, h.2.1, (map_eq_zero φ).1 ((tr i H).trans h.2.2)⟩
  refine ⟨Ω, inferInstance, this, β, top_unique fun a _ => Subfield.closure_le (t := (IntermediateField.adjoin ℚ (range β)).toSubfield).2
    (IntermediateField.subset_adjoin _ _) (top.ge (Subfield.mem_top a)), ⟨hAlgIndep, c, hRootProp⟩, fun f h => ?_,
    fun R hBounded27 h => (map_eq_zero φ).1 ((aeval_mem_of_total_degree_le φ β R).trans (ty R hBounded27 h))⟩
  · exact (aeval_mem_and_val_eq v f).2.symm.trans (by rw [← aeval_mem_of_total_degree_le, h, map_zero, val_zero10])

end DynamicalHeightDescent.RationalSpecialisation2
