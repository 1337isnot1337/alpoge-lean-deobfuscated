/- Reading edition
Lifts a function field with a normalized derivation to the algebraic closure of ℚ. It
shows that finite bases of m-canonical differentials exist, with (2m−1)(g−1) elements when
m ≥ 2 and g ≥ 2.
-/

import P.SurfaceInequalities.D.DerivationChartsAndLatticeInputs
import P.SurfaceInequalities.D.DerivationUniquenessAndTowerEstimates
import P.SurfaceInequalities.G.GaloisActionOnPushoutField
import P.SurfaceInequalities.P.PlaceOrdersAndPluriformTransfer
import P.SurfaceInequalities.P.PluriformDimensionViaGaloisInvariance
import P.SurfaceInequalities.S.SchemeInputsFinalAssembly
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open Module NumberField KaehlerDifferential SmoothCurveData
open Scheme (IsRegular3)
open scoped ENNReal NNReal
open Coordinates4 ValuedFunctionFields
namespace differential_basis_exists2
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {d : Derivation E K K} {t : K}
theorem lift (k : GaloisBasis) (hK : IsFunctionField2 E K) (d1 : d t = 1) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E Qbar)
    (_ : Algebra K Ω) (_ : Algebra Qbar Ω) (_ : Algebra E Ω) (_ : IsScalarTower E K Ω) (_ : IsScalarTower E Qbar Ω)
    (_ : IsCurveFunctionField Qbar Ω) (X : Frame Qbar Ω), IntermediateField.adjoin Qbar (Set.range (algebraMap K Ω)) = ⊤ ∧
      X.x ∈ Set.range (algebraMap K Ω) ∧ ∀ a, X.D (algebraMap K Ω a) = algebraMap K Ω (d a) := by
  obtain ⟨Ω, hOneLeI, hAlphaLePow, _, hOneLeConst, hScaledConstLe, _, hCubicLeBlock, _, hBlockDvdPow, hScaledBlockLe, _, _, hScaledLeD, X, -, -, hadj, hx, hD, -⟩ :=
    Scheme.tower_estimate_reduction_proof k.saturated_of_lift_base k.toSchemeInputs E E K K (RingHom.id K) t d d hK hK (fun _ => rfl) (by simp) d1 d1
  exact ⟨Ω, hOneLeI, hAlphaLePow, hScaledConstLe, hOneLeConst, hCubicLeBlock, hBlockDvdPow, hScaledBlockLe, hScaledLeD, X, hadj, ⟨t, hx.symm⟩, hD⟩
theorem differential_bases_exist (k : GaloisBasis) (hK : IsFunctionField2 E K) (d1 : d t = 1) :
    (∀ m, ∃ (n : ℕ) (s : Fin n → K), IsSectionBasis d m s) ∧ ∀ (g : ℕ) (s : Fin g → K), IsSectionBasis d 1 s → 2 ≤ g →
      ∀ m ≥ 2, ∃ e : Fin ((2 * m - 1) * (g - 1)) → K, IsSectionBasis d m e := by
  obtain ⟨Ω, _, _, _, _, _, _, _, _, X, hadj, hx, hD⟩ := lift k hK d1
  have hG := Scheme.frame_descent_reduction_proof k.toSchemeInputs
  have hR := Scheme.pluriform_transfer_reduction_proof k.saturated_of_lift_base k.toSchemeInputs
  have hind := (hG E K hK Ω X d hadj hx hD).2.2
  have hB := Scheme.pluriform_dimension_reduction_proof k.saturated_of_lift_base hG hR E K hK Ω X d hadj hx hD
  refine ⟨fun w => ?_, fun g s hs hg m hm => ?_⟩
  · let S : Submodule E K := ((X.R w 0).restrictScalars E).comap (IsScalarTower.toAlgHom E K Ω).toLinearMap
    have hS : ∀ φ, IsRegular3 d w φ ↔ φ ∈ S := hR E K hK Ω X d hadj hx hD w
    have : FiniteDimensional Qbar (X.R w 0) := k.saturated_of_lift_base.finiteDim Qbar Ω _
    have hfin : FiniteDimensional E S := by
      by_contra hinf
      obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (R := E) (M := S) (n := finrank Qbar (X.R w 0) + 1)
        ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun h => hinf (Module.rank_lt_aleph0_iff.1 h)))
      have hi := hind _ _ (he.map' S.subtype S.ker_subtype)
      have hLinIndep : LinearIndependent Qbar fun i => (⟨algebraMap K Ω (e i), (e i).2⟩ : X.R w 0) :=
        LinearIndependent.of_comp (X.R w 0).subtype hi
      simpa using hLinIndep.fintype_card_le_finrank
    let b := Module.finBasis E S
    refine ⟨_, S.subtype ∘ b, b.linearIndependent.map' S.subtype S.ker_subtype, fun φ => ?_⟩
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top, hS]
  · have hSpanEq : {φ | IsRegular3 d 1 φ} = (Submodule.span E (Set.range s) : Set K) := Set.ext hs.2
    have h1 := (hB 1).1
    rw [Nat.cast_one] at h1
    obtain rfl : g = genus2 Qbar Ω := by
      rw [← (hB 1).2.1, h1, hSpanEq, Scheme.scheme_inputs_assembly.span_image_span_eq_span_image, ← Set.range_comp, finrank_span_eq_card (hind _ s hs.1),
        Fintype.card_fin]
    exact (hB m).2.2 hm hg
end differential_basis_exists2
theorem differential_basis_exists2 : LatticeBasisInput := fun k _ _ _ _ _ _ hK _ _ m _ d1 _ _ => (differential_basis_exists2.differential_bases_exist k hK d1).1 m
end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
