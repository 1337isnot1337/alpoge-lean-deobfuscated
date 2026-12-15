/- Reading edition
Shows the zero-locus condition is stable under nonzero scaling, bounds a relating constant
through valuations of canonical forms, and assembles structural axioms into integrality of
controlled coordinate moves.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.P.ProjectiveRatioIntegrality
import P.Varieties.I.IdentityMinorFramesOverValuationRings
import P.Varieties.S.ScaledMoveInvariance
import P.Varieties.V.ValuationScalingControl
set_option autoImplicit false

noncomputable section
open MvPolynomial SmoothHypersurfaces2
namespace ProjectiveVarieties2.ValuationScalingControl
variable {N n d a b e e' : ℕ} {L : Type} [Field L] {I I' : Ideal (Poly2 N L)}

theorem on_smul_of_ne_zero {k : Type} [Field k] (h : importedIsModel n d a b I) {φ : L →+* k} {x : Fin N → k} (o : On2 I φ x) {s : k} (z : s ≠ 0) : On2 I φ (s • x) := by
  refine ⟨smul_ne_zero z o.1, fun f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 o.1
  obtain ⟨e, he⟩ := (h.cut f).1 hf l
  have : Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} ≤ RingHom.ker (eval₂Hom φ (s • x)) := Ideal.span_le.2 fun g q => by
    show eval₂ φ (s • x) g = 0
    rw [LocalReduction3.eval_smul_of_isHomogeneous20 φ s x q.2, o.2 g q.1, mul_zero]
  have q : eval₂ φ (s • x) (X l ^ e * f) = 0 := this he
  rw [eval₂_mul, eval₂_pow, eval₂_X] at q
  exact (mul_eq_zero.1 q).resolve_left (pow_ne_zero _ (mul_ne_zero z hl))

theorem valuation_le_of_canonical_pair (vb : ValLaws) {O : ValuationSubring L} {γ γ' : ChartPolynomialFamily N n a L} {D₁ D₂ c₀ : L} {M : Matrix (Fin N) (Fin N) O}
    (can : DeterminantChartData n a b e I γ) (canonical4 : DeterminantChartData n a b e' I' γ') (hBound84 : importedIsModel n d a b I') (hγ : ∀ l S α, (γ l S).coeff α ∈ O)
    (h1 : ChartValuationBound n a b O D₁ I) (h2 : ∀ (L' : Type) [Field L'] (φ : L →+* L') (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O → On2 I' φ x →
      (∀ i, x i ∈ O') → (∃ i, O'.valuation (x i) = 1) → ∃ l S, O'.valuation (φ D₂) ≤ O'.valuation (eval₂ φ x (γ' l S)))
    (u : ∃ i j, IsUnit (M i j)) (r : TransportsChartData e e' I I' γ γ' (RingHom.id L) (M.map O.subtype) c₀) :
    O.valuation (D₂ * D₁ ^ (a * (n + 1) + b)) ≤ O.valuation c₀ := by
  obtain ⟨i, j, u⟩ := u
  obtain ⟨k, _, φ, O', x, hO, o, hx, h1⟩ := h1.2 (fun j => M i j) (fun j => (M i j).2) ⟨j, (O.valuation_eq_one_iff _).1 u⟩
  have mem : ∀ z ∈ O, φ z ∈ O' := fun z h => ValuationSubring.mem_comap.1 (by rw [hO]; exact h)
  obtain ⟨w₀, _, li, sp, -⟩ := can.2 k φ x o.1 o.2
  obtain ⟨w, S, hS, hw⟩ := basis9.exists_integral_reduced_basis O' li
  obtain ⟨hS', hFrame⟩ := basis9.map_identity_minor_lin_indep O'.subtype hS
  have fr : IsAdaptedBasis2 I φ x fun i j => O'.subtype (w i j) := ⟨hFrame, by rw [basis9.span_eq_of_linearIndependent_subset hFrame hw]; exact sp⟩
  obtain ⟨c, -, v⟩ := ((vb N n a e L k γ φ x _).2.2 b I can).2 o fr
  replace r := r k φ x fun i j => O'.subtype (w i j)
  rw [RingHom.comp_id] at r
  obtain ⟨hValuation11, -, v1⟩ := r o fr
  refine valuation_le_of_comap_eq hO ?_
  rw [map_mul φ, map_pow φ]
  refine low vb O' canonical4 (v1 c v) (fun i j => ?_) (up vb O' can (fun l S α => mem _ (hγ l S α)) o.1 hx hS' v) hValuation11.1 i h1
    fun s z => h2 k φ O' _ hO (on_smul_of_ne_zero hBound84 hValuation11 z)
  show ∑ t, φ (M j t) * (w i t : k) ∈ O'
  exact sum_mem fun t _ => mul_mem (mem _ (M j t).2) (w i t).2

open Reduction23 in
theorem holds_of_laws (specializeParams4 : SubstitutionLaws) (st : SaturationLaws) (mv : MoveLaws) (transfer17 : CanonicalMoveTransfer) (vb : ValLaws) (canonical3 : CanonicalRatioExists) : ControlledMoveIntegrality := by
  intro N n d a b L _ O D I g hgMem hD m' n' hMoveData
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e, γ, can, hγ, lo⟩ := hMoveData.1
  obtain ⟨e', γ', canonical4, hγ', lo'⟩ := n'.1
  obtain ⟨t, M, hM, hIntegral⟩ := exists_unit_smul_integral_matrix O l g
  obtain ⟨t', M', hM', hIntegralInv⟩ := exists_unit_smul_integral_matrix O l g⁻¹
  have m : importedIsModel n d a b (move g I) := (transfer17 N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := canonical3 N n d a b e e' L L (RingHom.id L) _ I γ γ' (unitSmulGL t g) can canonical4 (by rwa [saturation_map_id_eq st m])
    (by rw [saturation_map_id_eq st m, saturation_map_id_eq st m', move_scale_eq specializeParams4 mv m'])
  obtain ⟨c₁, r'⟩ := canonical3 N n d a b e' e L L (RingHom.id L) I _ γ' γ (unitSmulGL t' g⁻¹) canonical4 can (by rwa [saturation_map_id_eq st m']) (by
    rw [saturation_map_id_eq st m, saturation_map_id_eq st m', move_scale_eq specializeParams4 mv m, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  have h0 := valuation_le_of_canonical_pair vb can canonical4 m' hγ hMoveData lo' hIntegral (hM ▸ r)
  have h1 := valuation_le_of_canonical_pair vb canonical4 can m hγ' n' lo hIntegralInv (hM' ▸ r')
  have pr : (unitSmulGL t' g⁻¹).val * (unitSmulGL t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [unitSmulGL, smul_smul, mul_comm]
  have la : (t' : L) * t ∈ O := by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := exists_field_point_of_canonical st m l
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  replace r := r k φ
  replace r' := r' k φ
  rw [RingHom.comp_id] at r r'
  obtain ⟨hValuation11, f1, v1⟩ := r x w o ⟨li, sp⟩
  obtain ⟨step, f2, v2⟩ := r' _ _ hValuation11 f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((unitSmulGL t' g⁻¹).val.map φ).mulVec (((unitSmulGL t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hVal := ((vb N n a e L k γ _ x w).2.2 b _ can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e L k γ φ _ _).2.1 step.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using hVal)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  replace q := φ.injective q
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hgMem.ne'
  obtain ⟨z₀, h0⟩ := (O.valuation_le_iff _ _).1 h0
  obtain ⟨z₁, h1⟩ := (O.valuation_le_iff _ _).1 h1
  rw [one_mul] at h0
  rw [one_pow, mul_one] at h1
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t' : L) * (g⁻¹).val i j = M' i j := (congrFun (congrFun hM' i) j).symm
  have hDPowEq : D ^ (a * (n + 1) + b.succ + 1) * (t : L)⁻¹ = z₀ * z₁ * ((t' : L) * t) ^ b * t' := by
    rw [mul_inv_eq_iff_eq_mul₀ t.ne_zero, pow_succ, ← h0]
    rw [pow_succ] at q
    linear_combination (z₀ : L) * z₁ * q - (z₀ : L) * c₀ * h1
  rw [e1, hDPowEq, mul_assoc, e2]
  exact ⟨(M i j).2, mul_mem (mul_mem (mul_mem z₀.2 z₁.2) (pow_mem la b)) (M' i j).2⟩

end ProjectiveVarieties2.ValuationScalingControl

namespace ProjectiveVarieties2

theorem controlled_move_integrality : DirectionsIncluded → ControlledMoveIntegrality := fun o => ValuationScalingControl.holds_of_laws o.subst o.sat o.move o.hEquationTransfer o.derivationBase o.ratio

end ProjectiveVarieties2
