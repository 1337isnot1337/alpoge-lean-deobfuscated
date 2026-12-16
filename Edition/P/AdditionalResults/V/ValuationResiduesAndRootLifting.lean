/- Reading edition
Establishes compatibility of valuation residues with arithmetic and polynomial evaluation,
then lifts roots of nonzero residue polynomials in algebraically closed fields.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.E.EffectiveAlgebraicBoundStatements
import P.AdditionalResults.B.BoundedPolynomialExceptionalSets
set_option autoImplicit false
open ArithmeticBackground SupportingFramework SupplementaryContext EffectiveAlgebra.Vojta
open MvPolynomial (aeval optionEquivLeft)
open SupplementaryConsequences.B.Z (bounded_mono183 bounded_coeff_optionEquiv eval_optionEquivLeft_eq_aeval2)
noncomputable section

namespace BoundConditions.ValuationModel
variable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] {O : ValuationSubring Ω} {u u' : Ω} {c c' : AlgNumbers} {p : Polynomial Ω} {p' : Polynomial AlgNumbers}
def SpecializesTo2 (O : ValuationSubring Ω) (u : Ω) (c : AlgNumbers) : Prop := O.valuation (u - algebraMap AlgNumbers Ω c) < 1
omit [Algebra AlgNumbers Ω] in
theorem scaleChain (h : O.valuation u < 1) (h' : O.valuation u' ≤ 1) : O.valuation (u * u') < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' h').trans_lt h
omit [Algebra AlgNumbers Ω] in
theorem scaleParameter (p0 : p ≠ 0) (h : ∀ i ∈ p.support, O.valuation (p.coeff i) = 1) (e : p.eval u = 0) (u0 : u ≠ 0) :
    O.valuation u = 1 := by_contra fun n => by
  have v0 : 0 < O.valuation u := (Valuation.pos_iff _).2 u0
  obtain ⟨j, hj, m⟩ := p.support.exists_max_image (fun i => O.valuation u ^ i) (Polynomial.support_nonempty.2 p0)
  have t : ∀ i ∈ p.support, O.valuation (p.coeff i * u ^ i) = O.valuation u ^ i := fun i s => by rw [map_mul, map_pow, h i s, one_mul]
  have := O.valuation.map_sum_eq_of_lt (f := fun i => p.coeff i * u ^ i) hj fun i s => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 s
    rw [t i a, t j hj]
    exact (m i a).lt_of_ne fun q => b (Finset.mem_singleton.2 (pow_right_injective₀ v0 n q))
  rw [Polynomial.eval_eq_sum, Polynomial.sum] at e
  rw [e, t j hj, map_zero] at this
  exact (pow_pos v0 j).ne this
omit [Algebra AlgNumbers Ω] in
theorem valuation_eval_le_of_roots_far (sp : p.Splits) (h : ∀ z ∈ p.roots, 1 ≤ O.valuation (u - z)) (l : O.valuation (u' - u) ≤ 1) :
    O.valuation (p.eval u') ≤ O.valuation (p.eval u) := by
  rw [sp.eval_eq_prod_roots, sp.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  refine mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun z m => ?_)
  have := O.valuation.map_add_le (l.trans (h z m)) le_rfl
  rwa [sub_add_sub_cancel] at this
theorem add (h : SpecializesTo2 O u c) (h' : SpecializesTo2 O u' c') : SpecializesTo2 O (u + u') (c + c') := by
  unfold SpecializesTo2; rw [map_add, add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem self (c : AlgNumbers) : SpecializesTo2 O (algebraMap AlgNumbers Ω c) c := by simp [SpecializesTo2]
theorem valuation_eval_sub_map_eval_lt_one (h : ∀ i, SpecializesTo2 O (p.coeff i) (p'.coeff i)) (l : O.valuation u ≤ 1) :
    O.valuation (p.eval u - (p'.map (algebraMap AlgNumbers Ω)).eval u) < 1 := by
  rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
  exact O.valuation.map_sum_lt one_ne_zero fun i _ => scaleChain (by rw [Polynomial.coeff_sub, Polynomial.coeff_map]; exact h i)
    (by rw [map_pow]; exact pow_le_one' l i)
theorem eval_map_algebra_map (c : AlgNumbers) : (p'.map (algebraMap AlgNumbers Ω)).eval (algebraMap AlgNumbers Ω c) = algebraMap AlgNumbers Ω (p'.eval c) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
section
variable (constantLift : ∀ c, algebraMap AlgNumbers Ω c ∈ O)
include constantLift
theorem valuation_algebra_map_le_one15 (c : AlgNumbers) : O.valuation (algebraMap AlgNumbers Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (constantLift c)
theorem valuation_algebra_map_eq_one_of_ne_zero5 (h : c ≠ 0) : O.valuation (algebraMap AlgNumbers Ω c) = 1 := (valuation_algebra_map_le_one15 constantLift c).antisymm (not_lt.1 fun l => by
  have := scaleChain l (valuation_algebra_map_le_one15 constantLift c⁻¹)
  rw [← map_mul, mul_inv_cancel₀ h, map_one, map_one] at this
  exact this.false)
theorem le (h : SpecializesTo2 O u c) : O.valuation u ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (valuation_algebra_map_le_one15 constantLift c)
  rwa [sub_add_cancel] at this
theorem one2 (h : SpecializesTo2 O u c) (n : c ≠ 0) : O.valuation u = 1 :=
  (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h (valuation_algebra_map_eq_one_of_ne_zero5 constantLift n).symm)).trans (valuation_algebra_map_eq_one_of_ne_zero5 constantLift n)
theorem mul (h : SpecializesTo2 O u c) (h' : SpecializesTo2 O u' c') : SpecializesTo2 O (u * u') (c * c') := by
  unfold SpecializesTo2
  rw [show u * u' - algebraMap AlgNumbers Ω (c * c') = (u - algebraMap AlgNumbers Ω c) * u' + (u' - algebraMap AlgNumbers Ω c') * algebraMap AlgNumbers Ω c by
    rw [map_mul]; ring]
  exact O.valuation.map_add_lt (scaleChain h (le constantLift h')) (scaleChain h' (valuation_algebra_map_le_one15 constantLift c))
theorem specializes_inv_of_ne_zero (h : SpecializesTo2 O u c) (n : c ≠ 0) : SpecializesTo2 O u⁻¹ c⁻¹ := by
  have e := one2 constantLift h n
  have u0 : u ≠ 0 := by rintro rfl; simp at e
  have c0 := (map_ne_zero (algebraMap AlgNumbers Ω)).2 n
  unfold SpecializesTo2
  rw [show u⁻¹ - algebraMap AlgNumbers Ω c⁻¹ = (u - algebraMap AlgNumbers Ω c) * -(u⁻¹ * algebraMap AlgNumbers Ω c⁻¹) by rw [map_inv₀]; field_simp; ring]
  exact scaleChain h (by rw [Valuation.map_neg, map_mul, map_inv₀, e, inv_one, one_mul]; exact valuation_algebra_map_le_one15 constantLift _)
theorem map26 {R κ : Type} [CommRing R] {_ : Algebra R AlgNumbers} {_ : Algebra R Ω} (e : ∀ a, algebraMap R Ω a = algebraMap AlgNumbers Ω (algebraMap R AlgNumbers a))
    {w : κ → Ω} {ξ : κ → AlgNumbers} (h : ∀ l, SpecializesTo2 O (w l) (ξ l)) (P : MvPolynomial κ R) : SpecializesTo2 O (aeval w P) (aeval ξ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, e]; exact self _
  | add p q hp hq => rw [map_add, map_add]; exact add hp hq
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact mul constantLift hp (h i)
theorem specializes_aeval_int {κ : Type} {_ : Algebra ℤ AlgNumbers} {_ : Algebra ℤ Ω} {w : κ → Ω} {ξ : κ → AlgNumbers} (h : ∀ l, SpecializesTo2 O (w l) (ξ l)) (P : MvPolynomial κ ℤ) :
    SpecializesTo2 O (aeval w P) (aeval ξ P) := map26 constantLift (fun a => by rw [eq_intCast, eq_intCast, map_intCast]) h P
theorem specializes_eval_of_coeff (h : ∀ i, SpecializesTo2 O (p.coeff i) (p'.coeff i)) (c : AlgNumbers) : SpecializesTo2 O (p.eval (algebraMap AlgNumbers Ω c)) (p'.eval c) := by
  have := valuation_eval_sub_map_eval_lt_one h (valuation_algebra_map_le_one15 constantLift c)
  rwa [eval_map_algebra_map] at this
theorem exists_root_of_pow_eq (h : ∀ i, SpecializesTo2 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p.eval u = 0) (l : O.valuation u ≤ 1) : ∃ c, SpecializesTo2 O u c :=
  by_contra fun m => by
  obtain ⟨c, hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := valuation_eval_sub_map_eval_lt_one h l
  have b := valuation_eval_le_of_roots_far (O := O) (u := u) ((IsAlgClosed.splits p').map (algebraMap AlgNumbers Ω)) (fun z s => by
    rw [(IsAlgClosed.splits p').roots_map] at s
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 s
    exact not_lt.1 fun v => m ⟨c, v⟩) (O.valuation.map_sub_le (valuation_algebra_map_le_one15 constantLift c) l)
  rw [e, zero_sub, Valuation.map_neg] at a
  rw [eval_map_algebra_map, valuation_algebra_map_eq_one_of_ne_zero5 constantLift hc] at b
  exact a.not_ge b
theorem lift [IsAlgClosed Ω] (h : ∀ i, SpecializesTo2 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p'.eval c = 0) : ∃ z, p.eval z = 0 ∧ SpecializesTo2 O z c :=
  by_contra fun m => by
  obtain ⟨c', hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := specializes_eval_of_coeff constantLift h c
  have b := valuation_eval_le_of_roots_far (O := O) (IsAlgClosed.splits p) (fun z s => not_lt.1 fun v => m ⟨z, Polynomial.isRoot_of_mem_roots s,
    (O.valuation.map_sub_swap _ _).trans_lt v⟩) (O.valuation.map_sub_le (valuation_algebra_map_le_one15 constantLift c') (valuation_algebra_map_le_one15 constantLift c))
  rw [SpecializesTo2, e, map_zero, sub_zero] at a
  rw [one2 constantLift (specializes_eval_of_coeff constantLift h c') hc] at b
  exact a.not_ge b
end

theorem val : SpecializationAndRootLifting := fun Ω τ _ _ _ _ G M => by
  have k : ∀ {u c}, SpecializesTo2 M.O u c → M.HasSpecialization u ∧ M.val u = c := fun h => by
    obtain rfl := M.spec _ _ h
    exact ⟨h, rfl⟩
  refine ⟨fun g u l ⟨_, H, h0, hb, he⟩ => ?_, fun κ w h => ⟨fun P => k (map26 M.constantLift (fun _ => rfl) h P), fun P => k (specializes_aeval_int M.constantLift h P)⟩,
    fun u h n => k (specializes_inv_of_ne_zero M.constantLift h n), fun p p' c h n e => (lift M.constantLift (fun i => (h i).2 ▸ (h i).1) n e).imp fun z v => ⟨v.1, k v.2⟩⟩
  obtain rfl | u0 := eq_or_ne u 0
  · exact ⟨(k (c := 0) (by simp [SpecializesTo2])).1, fun _ => rfl⟩
  rw [← eval_optionEquivLeft_eq_aeval2, Polynomial.eval₂_eq_eval_map] at he
  replace h0 := Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0)
  replace hb := fun j => bounded_mono183 (bounded_coeff_optionEquiv hb j) l
  generalize optionEquivLeft ℤ τ H = q at he h0 hb
  have ne : ∀ j, q.coeff j ≠ 0 → aeval (fun t => M.val (M.y t)) (q.coeff j) ≠ 0 := fun j n e => M.gen ⟨_, n, hb j, e⟩
  have un : ∀ j, q.coeff j ≠ 0 → M.O.valuation (aeval M.y (q.coeff j)) = 1 := fun j n => one2 M.constantLift (specializes_aeval_int M.constantLift M.pt _) (ne j n)
  have v := scaleParameter (O := M.O) (fun e => by
    have a := un _ h0
    have b : aeval M.y (q.coeff q.natDegree) = 0 := (Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e)
    rw [b, map_zero] at a
    exact zero_ne_one a) (fun i s => (congrArg _ (Polynomial.coeff_map _ _)).trans
      (un i (Polynomial.mem_support_iff.1 (Polynomial.support_map_subset _ _ s)))) he u0
  obtain ⟨c, hc⟩ := exists_root_of_pow_eq (p' := q.map (aeval (fun t => M.val (M.y t)) : _ →ₐ[ℤ] AlgNumbers)) M.constantLift (fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact specializes_aeval_int M.constantLift M.pt _)
    (fun e => ne _ h0 ((Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e))) he v.le
  refine ⟨(k hc).1, fun e => ?_⟩
  rw [SpecializesTo2, ← (k hc).2, e, map_zero, sub_zero, v] at hc
  exact hc.false.elim
end BoundConditions.ValuationModel
