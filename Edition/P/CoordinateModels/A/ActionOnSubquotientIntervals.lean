/- Reading edition
Zero-extends intervalAlgHom to all endomorphisms, proving algebra and unit laws on
intervalStabilizer b a plus intervalMap order and size formulas. Also proves evaluate2
linearity, action commuting, coefficient extraction, and block-expansion assembly.
-/

module

public import P.CoordinateModels.B.BoundedWittPolynomialTranslation
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.IntervalAction
open FiniteRankModel SubmoduleModel

section SubquotientAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def intervalAlgHom : intervalStabilizer b a →ₐ[K] (M.interval b a h).toSubmoduleModel.endomorphismAlgebra :=
    (exists_interval_action_hom h).choose

open Classical in
def intervalAction (f : M.toSubmoduleModel.endomorphismAlgebra) : (M.interval b a h).toSubmoduleModel.endomorphismAlgebra :=
    if hf : f ∈ intervalStabilizer b a then intervalAlgHom h ⟨f, hf⟩ else 0

variable {h} {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem intervalAction_of_mem (hf : f ∈ intervalStabilizer b a) : intervalAction h f = intervalAlgHom h ⟨f, hf⟩ := dite_eq_left hf

theorem intervalAction_one : intervalAction h 1 = 1 := (intervalAction_of_mem (one_mem _)).trans (map_one (intervalAlgHom h))

theorem intervalAction_zero : intervalAction h 0 = 0 := (intervalAction_of_mem (zero_mem _)).trans (map_zero (intervalAlgHom h))

theorem intervalAction_mul (hf : f ∈ intervalStabilizer b a) (hg : g ∈ intervalStabilizer b a) :
    intervalAction h (f * g) = intervalAction h f * intervalAction h g := by
  rw [intervalAction_of_mem hf, intervalAction_of_mem hg, intervalAction_of_mem (mul_mem hf hg), ← map_mul]
  rfl

theorem intervalAction_add (hf : f ∈ intervalStabilizer b a) (hg : g ∈ intervalStabilizer b a) :
    intervalAction h (f + g) = intervalAction h f + intervalAction h g := by
  rw [intervalAction_of_mem hf, intervalAction_of_mem hg, intervalAction_of_mem (add_mem hf hg), ← map_add]
  rfl

theorem intervalAction_smul (r : K) (hf : f ∈ intervalStabilizer b a) : intervalAction h (r • f) = r • intervalAction h f := by
  rw [intervalAction_of_mem hf, intervalAction_of_mem (Subalgebra.smul_mem _ hf r), ← map_smul]
  rfl

theorem intervalAction_sum {ι : Type} (s : Finset ι) {F : ι → M.toSubmoduleModel.endomorphismAlgebra} (hF :
    ∀ i ∈ s, F i ∈ intervalStabilizer b a) :
    intervalAction h (∑ i ∈ s, F i) = ∑ i ∈ s, intervalAction h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalAction_zero
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, F k ∈ intervalStabilizer b a := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, intervalAction_add (hF i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem interval_map_map_action (hf : f ∈ intervalStabilizer b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (intervalMap h Unit S).mapEnd (intervalAction h f) = intervalMap h Unit (S.mapEnd f) := by
  rw [intervalAction_of_mem hf]
  exact (exists_interval_action_hom h).choose_spec.1 ⟨f, hf⟩ S hS

def intervalUnit2 (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (hu : u.1 ∈ intervalStabilizer b a) (hu' :
    u⁻¹.1 ∈ intervalStabilizer b a) :
    (M.interval b a h).toSubmoduleModel.endomorphismAlgebraˣ :=
  Units.mk (intervalAction h u.1) (intervalAction h u⁻¹.1) (by rw [← intervalAction_mul hu hu', Units.mul_inv, intervalAction_one])
    (by rw [← intervalAction_mul hu' hu, Units.inv_mul, intervalAction_one])

variable (h)
theorem quotient_image_le_iff {S T : M.Sub Unit} : intervalMap h Unit S ≤ intervalMap h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  rw [quotient_le_iff, Sub.pow_unit, Sub.pow_unit]

theorem quotient_image_top : intervalMap h Unit a = ⊤ := by
  rw [← interval_map_top h Unit]
  exact le_antisymm ((intervalMap h Unit).mono le_top) ((quotient_image_le_iff h).2 (by simp))

theorem interval_map_inf_sup_eq (S : M.Sub Unit) : intervalMap h Unit (S ⊓ a ⊔ b) = intervalMap h Unit S :=
  le_antisymm ((quotient_image_le_iff h).2 inf_le_left)
    ((quotient_image_le_iff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem val_subquotientMap (S : M.Sub Unit) : relativeDimension (intervalMap h Unit S) = relativeDimension (S ⊓ a) - relativeDimension (S ⊓ b) := by
  rw [dimension_interval_map, Sub.pow_unit, Sub.pow_unit]
end SubquotientAction

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem map_coeff_mem_of_eval_mem {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A] (T :
    WittPolynomials.WittMultiIndex (slotLengths j) →₀ A) (V : Submodule (PrimeFieldClosure2 p) A)
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), evaluate2 T ξ ∈ V) (I :
        WittPolynomials.WittMultiIndex (slotLengths j)) : T I ∈ V :=
  (Submodule.span_le.2 (Set.range_subset_iff.2 h)) (coeff_mem_span_evaluations T I)

omit [Fintype B] [DecidableEq B] in
theorem evaluate2_finset_sum {A ι : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A] (s : Finset ι) (T : ι →
    WittPolynomials.WittMultiIndex (slotLengths j) →₀ A)
    (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : evaluate2 (∑ i ∈ s, T i) ξ = ∑ i ∈ s, evaluate2 (T i) ξ :=
  (Finsupp.sum_finsetSum_index (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

omit [Fintype B] [DecidableEq B] in
theorem evaluate2_mapRange_intervalAction {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {b a : M.Sub Unit} (h :
    b ≤ a) (T : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra)
    (hT : ∀ I, T I ∈ intervalStabilizer b a) (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) :
    evaluate2 (T.mapRange (intervalAction h) intervalAction_zero) ξ = intervalAction h (evaluate2 T ξ) := by
  rw [evaluate2, WittPolynomials.val, Finsupp.sum_mapRange_index fun _ => smul_zero _, evaluate2, WittPolynomials.val,
      Finsupp.sum, Finsupp.sum,
    intervalAction_sum _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (intervalAction_smul _ (hT I)).symm

theorem coeff_sandwich_of_eval {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A] {T T' :
    WittPolynomials.WittMultiIndex (slotLengths j) →₀ A} {x y : A}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), x * evaluate2 T ξ * y =
        evaluate2 T' ξ) (I : WittPolynomials.WittMultiIndex (slotLengths j)) : x * T I * y = T' I := by
  have h0 : x * 0 * y = 0 := by rw [mul_zero, zero_mul]
  have zero : T.mapRange (fun t => x * t * y) h0 - T' = 0 := coeffs_eq_zero_of_eval_eq_zero (p := p) _ fun ξ => by
    rw [Finsupp.sum_sub_index fun _ _ _ => smul_sub _ _ _, Finsupp.sum_mapRange_index fun _ => smul_zero _,
      sub_eq_zero]
    refine Eq.trans ?_ (h ξ)
    rw [evaluate2, WittPolynomials.val, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by rw [mul_smul_comm, smul_mul_assoc]
  simpa only [Finsupp.mapRange_apply] using DFunLike.congr_fun (sub_eq_zero.1 zero) I

theorem exists_coeffs_of_block_expansions {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {ι : Type} (G :
    ProjectorGrading M ι) (F : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) →
    M.toSubmoduleModel.endomorphismAlgebra)
    (Q : WittPolynomials.WittMultiIndex (slotLengths j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra,
        (∀ I ∈ co.support, Q I h h') ∧
      ∀ ξ, G.π h' * F ξ * G.π h = evaluate2 co ξ) :
    ∃ co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra, (∀ ξ, F ξ = evaluate2 co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co supp val using hF
  have total : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  have eq : ∀ ξ, F ξ = evaluate2 (∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h') ξ := fun ξ => by
    simp only [evaluate2_finset_sum, ← val, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul, mul_one]
  refine ⟨_, eq, fun I h h' ne => supp h h' I (Finsupp.mem_support_iff.2 ?_)⟩
  rwa [← coeff_sandwich_of_eval (fun ξ => by rw [← eq, val]) I]
end Poly

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.IntervalAction
