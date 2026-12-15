/- Reading edition
Defines an action of the stabilizer subalgebra of an interval on its quotient system,
proves it is unital, multiplicative, additive and linear, compares quotient images, and
transfers coefficient evaluation identities.
-/

module

public import P.CoordinateModels.G.GradedTranslationSpaceExistence
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
import P.CoordinateModels.P.ProjectorBlockDecomposition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.IntervalAction
open FiniteRankModel SubmoduleModel

section GroupAction2
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def intervalAlgHom : intervalStabilizer b a →ₐ[K] (M.interval b a h).toSubmoduleModel.endomorphismAlgebra := (exists_interval_action_hom h).choose

open Classical in
def act2 (f : M.toSubmoduleModel.endomorphismAlgebra) : (M.interval b a h).toSubmoduleModel.endomorphismAlgebra :=
  if hf : f ∈ intervalStabilizer b a then intervalAlgHom h ⟨f, hf⟩ else 0

variable {h} {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem arithmetic_action_of_mem (hf : f ∈ intervalStabilizer b a) : act2 h f = intervalAlgHom h ⟨f, hf⟩ := dif_pos hf

theorem arithmeticAction_one_apply : act2 h 1 = 1 := (arithmetic_action_of_mem (one_mem _)).trans (map_one _)

theorem arithmeticAction_zero_apply : act2 h 0 = 0 := (arithmetic_action_of_mem (zero_mem _)).trans (map_zero _)

theorem arithmeticAction_mul_apply (hf : f ∈ intervalStabilizer b a) (hg : g ∈ intervalStabilizer b a) :
    act2 h (f * g) = act2 h f * act2 h g := by
  rw [arithmetic_action_of_mem hf, arithmetic_action_of_mem hg, arithmetic_action_of_mem (mul_mem hf hg), ← map_mul]; rfl

theorem arithmeticAction_add_apply (hf : f ∈ intervalStabilizer b a) (hg : g ∈ intervalStabilizer b a) :
    act2 h (f + g) = act2 h f + act2 h g := by
  rw [arithmetic_action_of_mem hf, arithmetic_action_of_mem hg, arithmetic_action_of_mem (add_mem hf hg), ← map_add]; rfl

theorem arithmeticAction_smul_apply (r : K) (hf : f ∈ intervalStabilizer b a) : act2 h (r • f) = r • act2 h f := by
  rw [arithmetic_action_of_mem hf, arithmetic_action_of_mem (Subalgebra.smul_mem _ hf r), ← map_smul]; rfl

theorem arithmetic_action_sum {ι : Type} (s : Finset ι) {F : ι → M.toSubmoduleModel.endomorphismAlgebra}
    (hF : ∀ i ∈ s, F i ∈ intervalStabilizer b a) :
    act2 h (∑ i ∈ s, F i) = ∑ i ∈ s, act2 h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [arithmeticAction_zero_apply]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert hi, Finset.sum_insert hi, arithmeticAction_add_apply hF.1 (Subalgebra.sum_mem _ hF.2),
      ih hF.2]

theorem interval_map_map_action (hf : f ∈ intervalStabilizer b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (intervalMap h Unit S).mapEnd (act2 h f) = intervalMap h Unit (S.mapEnd f) := by
  rw [arithmetic_action_of_mem hf]; exact (exists_interval_action_hom h).choose_spec.1 _ S hS

def intervalUnit2 (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (hu : u.1 ∈ intervalStabilizer b a) (hu' : u⁻¹.1 ∈ intervalStabilizer b a) :
    (M.interval b a h).toSubmoduleModel.endomorphismAlgebraˣ :=
  Units.mk (act2 h u.1) (act2 h u⁻¹.1) (by rw [← arithmeticAction_mul_apply hu hu', Units.mul_inv, arithmeticAction_one_apply])
    (by rw [← arithmeticAction_mul_apply hu' hu, Units.inv_mul, arithmeticAction_one_apply])

variable (h)
theorem quotient_image_le_iff {S T : M.Sub Unit} :
    intervalMap h Unit S ≤ intervalMap h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  simp only [quotient_le_iff, SubmoduleModel.Sub.pow_unit]

theorem quotient_image_top : intervalMap h Unit a = ⊤ := by
  obtain ⟨S, hS⟩ := quotient_surjective (ι := Unit) h ⊤
  rw [eq_top_iff, ← hS, quotient_image_le_iff, inf_idem]
  exact le_sup_of_le_left inf_le_right

theorem interval_map_inf_sup_eq (S : M.Sub Unit) : intervalMap h Unit (S ⊓ a ⊔ b) = intervalMap h Unit S :=
  le_antisymm ((quotient_image_le_iff h).2 inf_le_left)
    ((quotient_image_le_iff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem val_subquotientMap (S : M.Sub Unit) : size2 (intervalMap h Unit S) = size2 (S ⊓ a) - size2 (S ⊓ b) := by
  simp only [dimension_interval_map, SubmoduleModel.Sub.pow_unit]
end GroupAction2

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem map_coeff_mem_of_eval_mem {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A]
    (T : WittPolynomials.WittMultiIndex (slotLengths j) →₀ A) (V : Submodule (PrimeFieldClosure2 p) A)
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), evaluate2 T ξ ∈ V) (I : WittPolynomials.WittMultiIndex (slotLengths j)) :
    T I ∈ V :=
  TraceForm2.map_coeff_mem_of_eval_mem (p := p) (N := V) (x := T) LinearMap.id h I

omit [Fintype B] [DecidableEq B] in
theorem curve_param_sum {A ι : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A] (s : Finset ι)
    (T : ι → WittPolynomials.WittMultiIndex (slotLengths j) →₀ A) (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) :
    evaluate2 (∑ i ∈ s, T i) ξ = ∑ i ∈ s, evaluate2 (T i) ξ :=
  map_sum (TraceForm2.evalCoeffs ξ) T s

omit [Fintype B] [DecidableEq B] in
theorem curve_param_map_range_action {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {b a : M.Sub Unit} (h : b ≤ a)
    (T : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra)
    (hT : ∀ I, T I ∈ intervalStabilizer b a) (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) :
    evaluate2 (T.mapRange (act2 h) arithmeticAction_zero_apply) ξ = act2 h (evaluate2 T ξ) := by
  simp only [evaluate2, WittPolynomials.val]
  rw [Finsupp.sum_mapRange_index fun _ => smul_zero _, Finsupp.sum, Finsupp.sum,
    arithmetic_action_sum _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (arithmeticAction_smul_apply _ (hT I)).symm

theorem coeff_sandwich_of_eval {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A]
    {T T' : WittPolynomials.WittMultiIndex (slotLengths j) →₀ A} {x y : A}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), x * evaluate2 T ξ * y = evaluate2 T' ξ)
    (I : WittPolynomials.WittMultiIndex (slotLengths j)) : x * T I * y = T' I := by
  exact DFunLike.congr_fun (TraceForm2.ext_of_eval_coeffs_eq (p := p) (x := T.mapRange
    (LinearMap.mulRight (PrimeFieldClosure2 p) y ∘ₗ LinearMap.mulLeft (PrimeFieldClosure2 p) x) (map_zero _))
    fun ξ => by rw [← TraceForm2.map_eval_coeffs]; exact h ξ) I

theorem exists_coeffs_of_block_expansions {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {ι : Type} (G : respectsWeights M ι)
    (F : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) → M.toSubmoduleModel.endomorphismAlgebra)
    (Q : WittPolynomials.WittMultiIndex (slotLengths j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra,
      (∀ I ∈ co.support, Q I h h') ∧ ∀ ξ, G.π h' * F ξ * G.π h = evaluate2 co ξ) :
    ∃ co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra, (∀ ξ, F ξ = evaluate2 co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co hQ hWitness using hF
  have hb : ∀ k k' I, G.π k' * co k k' I * G.π k = co k k' I := fun k k' =>
    coeff_sandwich_of_eval fun ξ => by
      rw [← hWitness k k' ξ, ← mul_assoc, ← mul_assoc, G.idem, mul_assoc _ (G.π k), G.idem]
  refine ⟨∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h', fun ξ => ?_,
    fun I h h' hI => ?_⟩
  · rw [TraceForm2.eq_sum_block_entries G (F ξ), curve_param_sum]
    exact Finset.sum_congr rfl fun h' _ => by
      rw [curve_param_sum]; exact Finset.sum_congr rfl fun h _ => hWitness h h' ξ
  · contrapose! hI
    simp only [Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [← hb k k' I]
    by_cases hk' : h' = k'
    · by_cases hk : h = k
      · subst hk hk'; simp [Finsupp.notMem_support_iff.1 (mt (hQ h h' I) hI)]
      · simp [mul_assoc, G.trace_zero_on_real_span k h (Ne.symm hk)]
    · simp [← mul_assoc, G.trace_zero_on_real_span h' k' hk']
end Poly

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.IntervalAction
