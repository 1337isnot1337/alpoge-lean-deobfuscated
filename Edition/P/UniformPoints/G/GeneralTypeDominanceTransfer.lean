/- Reading edition
Combines bounded rational presentations, polynomial relation transfer and general type
comparison to transport dominance between parameterized algebraic sets with explicit
complexity bounds.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.E.EffectiveIrreducibleComponentCovers
import P.UniformPoints.G.GenericPointsInLargeFields
import P.UniformPoints.B.BoundedPolynomialRelationTransfer
import P.UniformPoints.G.GeneralTypeAcrossFieldExtensions

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace UniformPoints2.UniformTransfer.Y
open MvPolynomial Set IntermediateField
open ImportedFramework (productCoeff Condition U le_U uniform_comp_le)
open BoundContext (defectIdeal)
open Coordinates4 (Qbar)
open UniformPoints2.S (lastGeneratorDegree)
open UniformPoints2.W (Control)
open Fintype (card)
open scoped Classical

theorem general_type_of_relation_specialization (general_type_specialization_of_inputs : UniformPoints2.Y.GeneralTypeFromSpecialization) (down : UniformBounds2.GeneralTypeDescends) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) {K W W' σ : Type} [Field K] [Field W] [Field W'] [Algebra Qbar K]
    [Algebra K W] [Algebra K W'] [Fintype σ] {M : Finset (Option σ →₀ ℕ)} {r r' : M → K} {w : Option σ → W} {w' : Option σ → W'}
    (t : adjoin K (range w) = ⊤) (t' : adjoin K (range w') = ⊤) (i : AlgebraicIndependent K (w ∘ some))
    (i' : AlgebraicIndependent K (w' ∘ some)) (le : defectIdeal Qbar r' ≤ defectIdeal Qbar r) (z : aeval w (bracket2 r) = 0) (z' : aeval w' (bracket2 r') = 0)
    (n : bracket2 r ≠ 0) (d : ∀ m ∈ M, m none ≤ lastGeneratorDegree K w) (gt : GT.GeneralType2 K W) : GT.GeneralType2 K W' := by
  obtain ⟨F, _, _, j, p, hpGen, rfl⟩ := gen (k := Qbar) r
  obtain ⟨F', _, _, j', p', tp', rfl⟩ := gen (k := Qbar) r'
  rw [defect_ideal_le_comp, defect_ideal_le_comp] at le
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap Qbar F').injective
  let _ : Algebra F K := j.toRingHom.toAlgebra
  let _ : Algebra F' K := j'.toRingHom.toAlgebra
  let _ : Algebra F W := ((algebraMap K W).comp (algebraMap F K)).toAlgebra
  let _ : Algebra F' W' := ((algebraMap K W').comp (algebraMap F' K)).toAlgebra
  have : IsScalarTower F K W := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' K W' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨E, _, _, a, v, totalVariationDistance, rfl⟩ := gen (k := F) w
  obtain ⟨E', _, _, a', v', hGenSpec6, rfl⟩ := gen (k := F') w'
  let _ : Algebra Qbar E' := ((algebraMap F' E').comp (algebraMap Qbar F')).toAlgebra
  have : IsScalarTower Qbar F' E' := .of_algebraMap_eq fun _ => rfl
  have e : bracket2 (j ∘ p) = MvPolynomial.map (algebraMap F K) (bracket2 p) := (map_monomial_sum (algebraMap F K) p).symm
  have e' : bracket2 (j' ∘ p') = MvPolynomial.map (algebraMap F' K) (bracket2 p') := (map_monomial_sum (algebraMap F' K) p').symm
  rw [e] at z n
  rw [e'] at z'
  obtain ⟨n1, d1, g1⟩ := down2 down totalVariationDistance t i z n gt
  refine up sub t' (general_type_specialization_of_inputs Qbar F' E' F E M σ (bracket2 X) p' p v' v tp' hpGen le hGenSpec6 totalVariationDistance (low i' z').1 (low i z).1 ?_ ?_ ?_
    ((degree_of_monomial_sum_le _ d).trans d1) g1)
  · rw [map_aeval_monomial_sum_vars]
    exact (low i' z').2
  · rw [map_aeval_monomial_sum_vars]
    exact (low i z).2
  · rwa [map_aeval_monomial_sum_vars]

def auxiliaryDegreeBound5 (s : ℕ) : ℕ := (s + 2) ^ 2 ^ (s + 16)
def scaleK (s : ℕ) : ℕ := U 9 s + (s + 1) * (auxiliaryDegreeBound5 s + 2) ^ s + auxiliaryDegreeBound5 s + s
def hMax2 (s : ℕ) : ℕ := (scaleK s + 1) ^ (s + 1)
def dominanceTransferBound (s : ℕ) : ℕ := (scaleK s + 9) * (hMax2 s + s)

theorem bound (s : ℕ) : U 35 (U 20 (U 9 (U 9 (U 3 (99 * (dominanceTransferBound s + 1)))))) ≤ UniformPoints2.W.ackIterate 7 (100 ^ 3) s := by
  have c : Control 7 4 s (auxiliaryDegreeBound5 s) := .pow (.succ_of_scale_by_q .pairSub) (.pow .discriminant_estimates_le_bound (.add .pairSub .discriminant_estimates_le_bound))
  have u : Control 7 203 s (U 9 s) := Control.mono (UniformPoints2.EffectiveAlgebraicCharts.W.uniform_bound_le_ack_iterate 9 s)
  have c1 : Control 7 200 s (auxiliaryDegreeBound5 s) := c.mono
  have c2 : Control 7 204 s (auxiliaryDegreeBound5 s) := c.mono
  have b : Control 7 206 s (scaleK s) := .add (.add (.add u (.mul (.succ_of_scale_by_q .pairSub) (.pow (.succ_of_scale_by_q c1) .pairSub))) c2) .pairSub
  have m : Control 7 208 s (hMax2 s) := .pow (.succ_of_scale_by_q b) (.succ_of_scale_by_q .pairSub)
  have hMonoBound : Control 7 208 s (scaleK s) := b.mono
  have p : Control 7 210 s (dominanceTransferBound s) := .mul (.add hMonoBound .discriminant_estimates_le_bound) (.add m .pairSub)
  have g : Control 7 212 s (99 * (dominanceTransferBound s + 1)) := .mul .discriminant_estimates_le_bound (.succ_of_scale_by_q p)
  generalize 99 * (dominanceTransferBound s + 1) = x at g
  have h : U 35 (U 20 (U 9 (U 9 (U 3 x)))) ≤ U 76 x :=
    uniform_comp_le (b := 41) (uniform_comp_le (b := 21) (uniform_comp_le (b := 12) (uniform_comp_le (b := 3) le_rfl)))
  exact Control.mono (Control.map_mem2 (h.trans (UniformPoints2.EffectiveAlgebraicCharts.W.uniform_bound_le_ack_iterate 76 x)) g)

theorem presentation_and_transfer_bound_estimates (s : ℕ) : s ≤ auxiliaryDegreeBound5 s ∧ scaleK s < hMax2 s ∧ (U 9 s + 1) ^ s ≤ hMax2 s ∧ U 9 s * ((U 9 s + 1) ^ s + s) ≤ dominanceTransferBound s ∧ hMax2 s + s ≤ dominanceTransferBound s ∧
    (s + 2) * hMax2 s ≤ dominanceTransferBound s ∧ U 9 s + (s + 1) * (auxiliaryDegreeBound5 s + 2) ^ s + auxiliaryDegreeBound5 s + s = scaleK s := by
  have e : U 9 s + (s + 1) * (auxiliaryDegreeBound5 s + 2) ^ s + auxiliaryDegreeBound5 s + s = scaleK s := rfl
  have a : (U 9 s + 1) ^ s ≤ hMax2 s := (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))
  exact ⟨(Nat.le_add_right s 2).trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _), Nat.le_self_pow (Nat.succ_ne_zero s) _, a,
    Nat.mul_le_mul (by omega) (by omega), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by omega), e⟩

theorem first (hStepS : UniformPoints2.S.boundedRationalTranscendenceBasis) (hStepT : UniformPoints2.S.minimalRelationDegreeBound) (va : UniformPoints2.CertificateWiring.generalTypeRatiosGenerate) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {N s c B e : ℕ} {X : Set (Fin N → K)} (cut : UniformBounds2.GeneralPosition2.CutOutInWeight2 s X) (h : UniformBounds2.GeneralPosition2.Dominates2 e X) (hcGe : (s + 2) ^ 2 ^ (N + 16) ≤ c)
    (n1 : s ≤ c) (degreeBound4 : c ≤ B) (hPowLe76 : (N + 1) * (c + 2) ^ N ≤ B) :
    ∃ (L W : Type) (_ : Field L) (_ : Field W) (_ : Algebra K L) (_ : Algebra K W) (ξ : Fin N → L) (d : ℕ) (w : Option (Fin d) → W)
      (M : Finset (Fin N →₀ ℕ)) (M' : Finset (Option (Fin d) →₀ ℕ)) (co : Option (Option (Fin d)) → M → K) (r : M' → K),
      d ≤ N ∧ Nonempty (Fin d) ∧ (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ m ∈ M, m.degree ≤ B) ∧ (∀ m ∈ M', m.degree ≤ B) ∧
      aeval ξ (bracket2 (co none)) ≠ 0 ∧ (AlgebraicIndependent K fun o => aeval ξ (bracket2 (co (some (some o)))) / aeval ξ (bracket2 (co none))) ∧
      aeval (fun o => aeval ξ (bracket2 (co (some o))) / aeval ξ (bracket2 (co none))) (bracket2 r) = 0 ∧ adjoin K (range w) = ⊤ ∧
      AlgebraicIndependent K (w ∘ some) ∧ aeval w (bracket2 r) = 0 ∧ bracket2 r ≠ 0 ∧ (∀ m ∈ M', m none ≤ lastGeneratorDegree K w) ∧ GT.GeneralType2 K W := by
  obtain ⟨L, _, _, ξ₁, a₁, b₁, W, hXiSpec, -, -, hW, hWSpec, gt⟩ := h
  obtain ⟨L₀, _, _, j₀, ξ, hXiGen, rfl⟩ := gen (k := K) ξ₁
  have hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P =>
    (SetLike.ext_iff.1 (defect_ideal_le_comp j₀ ξ) P).symm.trans (hXiSpec P)
  have le : W ≤ j₀.fieldRange := hW.trans_le (adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact div_mem ⟨_, comp_aeval_apply ξ j₀ _⟩ ⟨_, comp_aeval_apply ξ j₀ _⟩))
  have j : W →ₐ[K] L₀ := ((AlgEquiv.ofInjectiveField j₀).symm : j₀.range →ₐ[K] L₀).comp (inclusion le)
  obtain ⟨d, hd, w, hwSpec, hWitness41, hw⟩ := hStepS va K L₀ N s _ ξ cut hξ hXiGen W gt ⟨j⟩
  obtain ⟨a, b, ha, hb, base_specialization, hab⟩ := hw j
  have hCompEq : j ∘ w = fun o => aeval ξ (a o) / aeval ξ b := _root_.funext hab
  have ind : AlgebraicIndependent K ((j ∘ w) ∘ some) := hwSpec.1.map' j.injective
  have dp : ¬ AlgebraicIndependent K (j ∘ w) := fun i => exceptional_of_dependent hwSpec (.of_comp j i)
  obtain ⟨R, hR, hDegreeNone, hDegreeBound⟩ : ∃ R, defectIdeal K (j ∘ w) = Ideal.span {R} ∧ R.degreeOf none = lastGeneratorDegree K (j ∘ w) ∧
      R.totalDegree ≤ (N + 1) * (c + 2) ^ N := by
    rw [hCompEq] at ind dp ⊢
    exact hStepT K L₀ N s _ ξ cut hξ hXiGen c n1 (Fin d) a b (fun o => (ha o).trans hcGe) (hb.trans hcGe) ind dp
  have hRNe13 : R ≠ 0 := fun z => dp (algebraicIndependent_iff.2 fun P hP => by
    have : P ∈ Ideal.span {R} := hR.le hP
    rwa [z, Ideal.mem_span_singleton, zero_dvd_iff] at this)
  have hRMem15 : R ∈ defectIdeal K (j ∘ w) := hR.ge (Ideal.mem_span_singleton_self R)
  obtain ⟨M, co, hMBound17, hDigitExpansion⟩ := box (B := B) (fun o : Option (Option (Fin d)) => o.elim b a) fun o => by
    cases o with
    | none => exact (hb.trans hcGe).trans degreeBound4
    | some o => exact ((ha o).trans hcGe).trans degreeBound4
  obtain ⟨M', digits, hMatrixSpec8, eval_eq2⟩ := box (B := B) (fun _ : Unit => R) fun _ => hDegreeBound.trans hPowLe76
  have hDegLeW : ∀ m ∈ M', m none ≤ lastGeneratorDegree K w := fun m hm =>
    ((hMatrixSpec8 m hm).2.elim fun _ h => monomial_le_degreeOf none h).trans (hDegreeNone.trans_le (minpoly_degree_le_of_base_change j hwSpec))
  have otherBound : aeval w R = 0 := (defect_ideal_le_comp j w).le hRMem15
  rw [hCompEq] at ind hRMem15
  have e1 : bracket2 (co none) = b := hDigitExpansion none
  have e2 : ∀ o, bracket2 (co (some o)) = a o := fun o => hDigitExpansion (some o)
  have hDigitsEqR : bracket2 (digits ()) = R := eval_eq2 ()
  refine ⟨L₀, W, inferInstance, inferInstance, inferInstance, inferInstance, ξ, d, w, M, M', co, digits (), hd, nonempty_of_isTranscendenceBasis_of_ne_bot hWSpec hwSpec, hξ,
    fun m hm => (hMBound17 m hm).1, fun m hm => (hMatrixSpec8 m hm).1, ?_⟩
  simp only [e1, e2, hDigitsEqR]
  exact ⟨base_specialization, ind, hRMem15, hWitness41, hwSpec.1, otherBound, hRNe13, hDegLeW, gt⟩

theorem exists_dominating_embedding {K L : Type} [Field K] [Field L] [Algebra K L] {N d : ℕ} {X : Set (Fin N → K)} {ξ : Fin N → L}
    (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (A : Option (Option (Fin d)) → MvPolynomial (Fin N) K) (o : Fin d)
    {R : MvPolynomial (Option (Fin d)) K} (ind : AlgebraicIndependent K fun o => aeval ξ (A (some (some o))) / aeval ξ (A none))
    (hR : aeval (fun o => aeval ξ (A (some o)) / aeval ξ (A none)) R = 0)
    (H : ∀ (W : Type) [Field W] [Algebra K W] (v : Option (Fin d) → W), adjoin K (range v) = ⊤ → AlgebraicIndependent K (v ∘ some) →
      aeval v R = 0 → GT.GeneralType2 K W) : ∃ e, UniformBounds2.GeneralPosition2.Dominates2 e X := by
  obtain ⟨f, hf⟩ := exists_surjective_fin_to_option_of_lt d (d + 1 + ∑ o, (A o).totalDegree) (by omega)
  have dA : ∀ o, (A o).totalDegree ≤ d + 1 + ∑ o, (A o).totalDegree := fun o =>
    (Finset.single_le_sum (f := fun o => (A o).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Nat.le_add_left _ _)
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin d) → L, u = fun o => aeval ξ (A (some o)) / aeval ξ (A none) := ⟨_, rfl⟩
  have e0 : adjoin K (range u) = adjoin K (range fun i => aeval ξ (A (some (f i))) / aeval ξ (A none)) := by
    rw [← hf.range_comp u, hu]
    rfl
  have hIndep13 : AlgebraicIndependent K (u ∘ some) := by
    rw [hu]
    exact ind
  rw [← hu] at hR
  obtain ⟨v, totalVariationDistance, hValEq⟩ := top (k := K) u rfl
  have e1 : (adjoin K (range u)).val ∘ v = u := _root_.funext hValEq
  refine ⟨_, L, inferInstance, inferInstance, ξ, fun i => A (some (f i)), A none, adjoin K (range u), hξ, fun i => dA _, dA _, e0,
    fun h => ?_, H _ v totalVariationDistance (.of_comp (adjoin K (range u)).val ?_) ((defect_ideal_le_comp (adjoin K (range u)).val v).le ?_)⟩
  · obtain ⟨x, hx⟩ := mem_bot.1 (h.le (subset_adjoin _ _ ⟨some o, rfl⟩))
    exact hIndep13.transcendental o (by
      have := isAlgebraic_algebraMap (A := L) x
      rwa [hx] at this)
  · rw [← Function.comp_assoc, e1]
    exact hIndep13
  · rw [e1]
    exact hR

set_option maxHeartbeats 400000 in
theorem mid (hStepS : UniformPoints2.S.boundedRationalTranscendenceBasis) (hStepT : UniformPoints2.S.minimalRelationDegreeBound) (general_type_specialization_of_inputs : UniformPoints2.Y.GeneralTypeFromSpecialization) (down : UniformBounds2.GeneralTypeDescends) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (right_base_of_compatible_forms : ImportedFramework.polynomialClosureProperties) (hEquivExt2 : ImportedFramework.equivalenceExtension)
    (hFiberBounds2 : ImportedFramework.fiberIdealAndSubspaceBounds) (cmp : ImportedFramework.HolomorphicCoordinateHeightComparison) (hClosureBounds : ImportedFramework.tupleAndIdealClosureBounds) (va : UniformPoints2.CertificateWiring.generalTypeRatiosGenerate) {K ι : Type} [Field K] [Algebra Qbar K]
    [IsAlgClosed K] [Uncountable K] [Fintype ι] {N s c B m g e : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) Qbar)} {κ η : ι → K}
    (hs : card ι + N ≤ s) (hT : ∀ A ∈ T, productCoeff s A) (hη : ImportedFramework.BoundedDefectTuple s η) (hκ : ImportedFramework.FrameworkConditions (U 35 (U 20 (U 9 (U 9 (U 3 g))))) (defectIdeal Qbar η) κ)
    (h : UniformBounds2.GeneralPosition2.Dominates2 e (UniformPoints2.Y.parameterFiber T κ)) (hm : (B + 1) ^ (s + 1) ≤ m) (hgGe : 9 * ((s + 2) * m + m + s + B) + 9 ≤ g)
    (n : (s + 2) ^ 2 ^ (N + 16) ≤ c ∧ s ≤ c ∧ c ≤ B ∧ (N + 1) * (c + 2) ^ N ≤ B ∧
      9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) : ∃ e, UniformBounds2.GeneralPosition2.Dominates2 e (UniformPoints2.Y.parameterFiber T η) := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Countable Qbar := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  have cut : UniformBounds2.GeneralPosition2.CutOutInWeight2 s (UniformPoints2.Y.parameterFiber T κ) := ⟨ev κ '' T, by
    rintro _ ⟨A, a, rfl⟩
    exact (total_degree_partial_eval_le κ A).trans (hT A a).1, Set.ext fun x => by
      simp only [UniformPoints2.Y.parameterFiber, mem_setOf_eq, forall_mem_image, eval_partial_eval2]⟩
  obtain ⟨L, W, _, _, _, _, ξ, d, w, M, M', co, r, hd, ⟨o⟩, hξ, hMBound17, hMatrixSpec8, base_specialization, ind, hRMem15, hWitness41, hwRelation, otherBound, hRNe13, hDegLeW, gt⟩ :=
    first hStepS hStepT va cut h n.1 n.2.1 n.2.2.1 n.2.2.2.1
  have pr := vanishing_ideal_prime_of_parameter_transfer right_base_of_compatible_forms hEquivExt2 hFiberBounds2 (g := g) (X := UniformPoints2.Y.parameterFiber T κ) (κ := κ) (η := η) (by simpa using hs) hT n.2.2.2.2
    ((hκ.scaleChain (ImportedFramework.FrameworkConditions.self η)).lower_left_trace_eq_zero ((le_U 20 _).trans (le_U 35 _))) (fun _ => Iff.rfl) hξ
  clear n
  have g1 : g ≤ U 9 (U 9 (U 3 g)) := (le_U 3 g).trans ((le_U 9 _).trans (le_U 9 _))
  have hCardM : card M ≤ m := (card_monomials_le_of_degree_le hMBound17).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  have cM' : card M' ≤ m := (card_monomials_le_of_degree_le hMatrixSpec8).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  clear hm
  have hCardSum : card (Option (Option (Fin d)) × M ⊕ M') ≤ (s + 2) * m + m := by
    rw [Fintype.card_sum, Fintype.card_prod]
    exact add_le_add (Nat.mul_le_mul (by simp; omega) hCardM) cM'
  generalize (s + 2) * m = q at hgGe hCardSum
  obtain ⟨c', scaleChain, le'⟩ := algebraMap_mem_center cmp hClosureBounds (fun k E _ _ _ _ _ _ => UniformPoints2.ValuationDerivation.Y.copyIndex k K E)
    (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r) (by omega) (hη.mono (by omega)) hκ
  obtain ⟨L', _, _, genericPoint, hIdealAux5, -⟩ := fourPermutations (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0})
  have hVanishIff : ∀ P, aeval genericPoint P = 0 ↔ ∀ x ∈ UniformPoints2.Y.parameterFiber T η, eval x P = 0 := fun P => (SetLike.ext_iff.1 hIdealAux5 P).trans (by
    simp only [mem_vanishingIdeal_iff, aeval_eq_eval, UniformPoints2.Y.parameterFiber])
  have c0 : card (ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) = card ι + card (Option (Option (Fin d)) × M ⊕ M') := Fintype.card_sum
  have c1 : card (Fin N) = N := Fintype.card_fin N
  have c2 : card (Fin d) = d := Fintype.card_fin d
  obtain ⟨hIndep13, hR'⟩ := translateWitt right_base_of_compatible_forms hEquivExt2 (τ := ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) (M := M) (M' := M') (g := g) (T := T)
    (X := UniformPoints2.Y.parameterFiber T κ) (X' := UniformPoints2.Y.parameterFiber T η) (ξ := ξ) (genericPoint := genericPoint)
    (z := Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) (z' := Sum.elim η c')
    Sum.inl (fun o m => Sum.inr (Sum.inl (o, m))) (fun m => Sum.inr (Sum.inr m))
    (fun A h => (hT A h).mono (by omega)) (fun m hm => (hMBound17 m hm).trans_lt (by omega))
    (fun m hm => (hMatrixSpec8 m hm).trans_lt (by omega)) (by omega) scaleChain (fun _ => Iff.rfl) hξ (fun _ => Iff.rfl) hVanishIff base_specialization ind hRMem15
  refine exists_dominating_embedding hVanishIff (fun o => bracket2 (Sum.elim η c' ∘ fun m : M => Sum.inr (Sum.inl (o, m)))) o hIndep13 hR' fun W' _ _ v totalVariationDistance hvSpec hvRelation =>
    general_type_of_relation_specialization general_type_specialization_of_inputs down sub (r := r) (r' := Sum.elim η c' ∘ fun m : M' => Sum.inr (Sum.inr m)) hWitness41 totalVariationDistance hwRelation hvSpec (fun P hP => ?_) otherBound hvRelation hRNe13 hDegLeW gt
  exact (aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) P).symm.trans
    (le' ((aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim η c') P).trans hP))

theorem uniform_dominance_transfer (hStepS : UniformPoints2.S.boundedRationalTranscendenceBasis) (hStepT : UniformPoints2.S.minimalRelationDegreeBound) (general_type_specialization_of_inputs : UniformPoints2.Y.GeneralTypeFromSpecialization) (down : UniformBounds2.GeneralTypeDescends) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (right_base_of_compatible_forms : ImportedFramework.polynomialClosureProperties) (hEquivExt2 : ImportedFramework.equivalenceExtension)
    (hFiberBounds2 : ImportedFramework.fiberIdealAndSubspaceBounds) (cmp : ImportedFramework.HolomorphicCoordinateHeightComparison) (hClosureBounds : ImportedFramework.tupleAndIdealClosureBounds) : UniformPoints2.Y.DominanceTransferToParameters := by
  intro va
  refine ⟨fun s => U 35 (U 20 (U 9 (U 9 (U 3 (99 * (dominanceTransferBound s + 1)))))), bound, ?_⟩
  intro s K ι _ _ _ _ _ N T κ hs hT η hη hκ h
  obtain ⟨e, h⟩ := h
  obtain ⟨n1, degreeBound4, hPowLe76, hgGe, hCoordBound, hCompositionBound, hFinalBound⟩ := presentation_and_transfer_bound_estimates s
  have hNLeS : N ≤ s := (Nat.le_add_left N _).trans hs
  have hMulPowLe : (N + 1) * (auxiliaryDegreeBound5 s + 2) ^ N ≤ (s + 1) * (auxiliaryDegreeBound5 s + 2) ^ s :=
    Nat.mul_le_mul (Nat.succ_le_succ hNLeS) (Nat.pow_le_pow_right (Nat.succ_pos _) hNLeS)
  have hPowLeTags : (s + 2) ^ 2 ^ (N + 16) ≤ auxiliaryDegreeBound5 s :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hNLeS 16))
  refine mid hStepS hStepT general_type_specialization_of_inputs down sub right_base_of_compatible_forms hEquivExt2 hFiberBounds2 cmp hClosureBounds va (c := auxiliaryDegreeBound5 s) (B := scaleK s) (m := hMax2 s) (g := 99 * (dominanceTransferBound s + 1)) hs hT hη hκ h
    le_rfl ?_ ⟨hPowLeTags, n1, ?_, hMulPowLe.trans ?_, ?_⟩
  all_goals
    clear hMulPowLe hPowLeTags hκ
    omega

end UniformPoints2.UniformTransfer.Y
