/- Reading edition
Shows that rational derivations kill algebraic constants, upgrades them to derivations
over the algebraic closure of ℚ and establishes the logarithmic Jacobian condition.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
import P.AdditionalResults.D.DerivationEstimateInScalingLimits
import P.AdditionalResults.D.DerivationHeightBoundsViaPartialDerivatives
set_option autoImplicit false

namespace DerivationHeights.CoordPolynomial
open BoundContext ArithmeticBackground IntermediateField Filter ENNReal

noncomputable section

theorem derivation_eq_zero_of_isAlgebraic3 {L : Type} [Field L] [CharZero L] (d : Derivation ℚ L L) {a : L} (ha : IsAlgebraic ℚ a) :
    d a = 0 := by
  have hi := ha.isIntegral
  have h := d.map_aeval (minpoly ℚ a) a
  rw [minpoly.aeval, map_zero] at h
  have hs : (minpoly ℚ a).Separable := (minpoly.irreducible hi).separable
  exact (smul_eq_zero.1 h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ a))

def toQBarDerivation {L : Type} [Field L] [CharZero L] [Algebra Qbar L]
    (hq : ∀ c : Qbar, IsAlgebraic ℚ (algebraMap Qbar L c)) (d : Derivation ℚ L L) : Derivation Qbar L L :=
  Derivation.mk' ⟨⟨d, fun x y => d.map_add x y⟩, fun c x => by
    show d (c • x) = c • d x
    rw [Algebra.smul_def, d.leibniz, derivation_eq_zero_of_isAlgebraic3 d (hq c), smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]⟩
    fun a b => d.leibniz a b

theorem exists_eventually_rational_subfield (σ : InfiniteDepthScaling) : ∃ R : Subfield σ.Q, ∀ a, a ∈ R ↔ firstRadius a := by
  refine ⟨{ carrier := {a | firstRadius a}
            mul_mem' := fun {a b} (ha : firstRadius a) (hb : firstRadius b) => show firstRadius (a * b) by
              filter_upwards [ha, hb, σ.represents_real_smul a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p * q, by rw [h, hp, hq, Rat.cast_mul]⟩
            one_mem' := show firstRadius (1 : σ.Q) by
              filter_upwards [σ.eventually_rep_one] with i h
              exact ⟨1, by rw [h, Rat.cast_one]⟩
            add_mem' := fun {a b} (ha : firstRadius a) (hb : firstRadius b) => show firstRadius (a + b) by
              filter_upwards [ha, hb, σ.represents_add a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p + q, by rw [h, hp, hq, Rat.cast_add]⟩
            zero_mem' := show firstRadius (0 : σ.Q) by
              filter_upwards [σ.zero_represents_zero] with i h
              exact ⟨0, by rw [h, Rat.cast_zero]⟩
            neg_mem' := fun {a} (ha : firstRadius a) => show firstRadius (-a) by
              filter_upwards [ha, σ.eventually_rep_eq_of_eq_coe (f := -σ.rep a) (by rw [Germ.coe_neg, InfiniteDepthScaling.coe_rep])] with i ⟨p, hp⟩ h
              exact ⟨-p, by rw [h, Pi.neg_apply, hp, Rat.cast_neg]⟩
            inv_mem' := fun a (ha : firstRadius a) => show firstRadius a⁻¹ by
              filter_upwards [ha, σ.eventually_rep_inv a] with i ⟨p, hp⟩ h
              exact ⟨p⁻¹, by rw [h, hp, Rat.cast_inv]⟩ }, fun _ => Iff.rfl⟩

theorem finite_height_log_jacobian : FiniteHeightLogJacobianCondition := by
  intro σ T hT L _ _ _ e n D y U hc hy hU
  letI : Algebra Qbar L := (IsAlgClosed.lift : Qbar →ₐ[ℚ] L).toRingHom.toAlgebra
  have hq : ∀ c : Qbar, IsAlgebraic ℚ (algebraMap Qbar L c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic c).algHom (IsAlgClosed.lift : Qbar →ₐ[ℚ] L)
  let D' : Fin n → Derivation Qbar L L := fun a => toQBarDerivation hq (D a)
  let u' : U → Fin n → L := fun β => β.1
  have hy' : ∀ a b, D' a (y b) = if a = b then 1 else 0 := hc.dual
  have hu : ∀ β, logJacobianDet2 D' (u' β) ≠ 0 := fun β => (hU β.1 β.2).1
  have alg : ∀ β i, IsAlgebraic (adjoin Qbar (Set.range y)) (u' β i) := fun β i => by
    have h1 := hc.tb.isAlgebraic_field.isAlgebraic (u' β i)
    have hle : (adjoin ℚ (Set.range y)).toSubalgebra ≤ ((adjoin Qbar (Set.range y)).restrictScalars ℚ).toSubalgebra :=
      fun x hx => (adjoin_le_iff.2 (subset_adjoin Qbar (Set.range y)) :
        adjoin ℚ (Set.range y) ≤ (adjoin Qbar (Set.range y)).restrictScalars ℚ) hx
    exact IsAlgebraic.tower_top_of_subalgebra_le hle h1
  obtain ⟨R, hR⟩ := exists_eventually_rational_subfield σ
  let z : ArithmeticCore.V.RationalPoint2 L σ.Q := ⟨⊤, e.comp (Subring.subtype ⊤)⟩
  have hzVal : ∀ g : L, z.val g = e g := fun g => dif_pos trivial
  have hp2 : ∀ s, σ.indicatorWeight ![1, e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)] ≠ ⊤ := by
    rintro (b | p)
    · exact (hT _ (hy b)).2
    · exact (hT _ ((hU p.1.1 p.1.2).2 p.2)).2
  have hp1 : ∀ o, e (frameCoords y u' o) ∈ R := by
    rintro (_ | b | p)
    · show e 1 ∈ R
      rw [map_one]; exact R.one_mem
    · exact (hR _).2 (hT _ (hy b)).1
    · exact (hR _).2 (hT _ ((hU p.1.1 p.1.2).2 p.2)).1
  have hClosureLe : Subfield.closure (Set.range (frameCoords y u')) ≤ R.comap e :=
    Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => hp1 o)
  let K0 : HeightElimination := HeightElimination.gen (fun _ : Fin 0 => (0 : Qbar))
  have hK0Const : SupplementaryConditions.ShiftChainCondition σ (fun _ => K0) := fun C => by
    have := σ.mul_ultralimit_le_of_eventually_le_add (f := fun _ : σ.I => (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) *
        (1 + Real.log |(NumberField.discr K0.F : ℝ)|)) (g := fun _ => 0) (p := 1) (q := 0)
      (C := (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr K0.F : ℝ)|))
      zero_le_one le_rfl (.of_forall fun _ => le_of_eq (by ring))
    rw [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
    exact this
  have hNotTop : σ.indicatorWeight (fun o => z.val (frameCoords y u' o)) ≠ ⊤ := by
    have e1 : (fun o => z.val (frameCoords y u' o)) =
        fun o : Option _ => o.elim 1 (fun s => e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)) := by
      funext o
      rw [hzVal]
      rcases o with _ | s
      · exact map_one e
      · rfl
    rw [e1]
    exact σ.ultraHeight_ne_top_of_coords _ hp2
  have key : σ.HasUltraPlaceBound (fun β : U => z.val (logJacobianDet2 D' (u' β))) (fun β i => z.val (u' β i)) 0 :=
    σ.hasUltraPlaceBound_zero_of_forall_eps hNotTop fun ε hε => by
      obtain ⟨G, hG, h⟩ := SupplementaryConditions.LinearVojtaBound.limit_bound_of_derivation_estimate SupplementaryConditions.LinearVojtaBound.derivation_height_bound D' y hy' u' hu alg ε hε
      exact h σ z (fun _ => K0) hK0Const (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
        have hegMem : e g ∈ R := hClosureLe (hG g hg)
        rw [hzVal]
        exact ((hR _).1 hegMem).mono fun i ⟨q, hq⟩ => hq ▸ SubfieldClass.ratCast_mem K0.F q)
  have hSysZero : σ.HasUltraPlaceBound (fun β : U => e (logJacobianDet2 D' (u' β))) (fun β i => e (u' β i)) 0 := by
    simpa only [hzVal] using key
  exact hSysZero

end

end DerivationHeights.CoordPolynomial
