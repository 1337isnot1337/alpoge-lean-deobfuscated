/- Reading edition
Proves algebraic identities for row-shear matrices conjugated by Teichmüller diagonals and
shows coordinate shear updates preserve nondegeneracy, establishing Teichmüller row-shear
invariance for frame transport.
-/

module

public import P.Zeta.T.TeichmullerShearAndPrincipalUnitLaws
public import P.Zeta.C.CoordinateShiftViaRowShears
public import P.Zeta.L.LeftInvarianceOfTransportProof
public import P.Zeta.T.TeichmullerDiagonalOfTransport
public import P.Zeta.T.TeichmullerDiagonalSymmetryProof
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.CoordinateModels (ControlledApprox unitAction2 GradingRep)

namespace TeichmullerShearBaseOfTransport

variable {p : ℕ} [Fact p.Prime]

open FrameRowShearOfShearBase

theorem row_shear_matrix_zero {σ : Type} [DecidableEq σ] (α γ : σ) : rowShear3 α γ (0 : WittRing2 p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [rowShear3, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [rowShear3, Matrix.updateRow_ne hk]

theorem row_shear_mul_teichmuller_diagonal {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    rowShear3 α γ ((p : WittRing2 p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))) *
        rowShear3 α γ ((p : WittRing2 p) ^ i * WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [rowShear3, h, mul_comm]
    · simp [rowShear3, Pi.single_apply, hl, h]
  · simp [rowShear3, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem map_int_cast_row_shear_matrix_pow {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (rowShear3 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittRing2 p) = rowShear3 α γ ((p : WittRing2 p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [rowShear3, Pi.single_apply]
  · simp [rowShear3, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem row_shear_matrix_sum_eq_update {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → SampleDomain → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((rowShear3 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [rowShear3, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [rowShear3, Matrix.one_apply, hk]

theorem nondegenerate_update_add_mul3 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → SampleDomain → ZMod q}
    (hE : Uniform2 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    Uniform2 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k => E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (PrimeCoordinates.uniform_fibers_equiv f)

end TeichmullerShearBaseOfTransport

open TeichmullerShearBaseOfTransport FrameRowShearOfShearBase in
theorem teichmuller_shear_base_of_transport : TeichmullerShearBaseOfTransport := by
  intro lim hSqrtBound hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t hPowNeZero hE hComp
  show ξ E (rowShear3 α γ ((p : WittRing2 p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : WittRing2 p, HasIndependentResidueRows (rowShear3 α γ c) := fun c =>
    FrameLeftInvarianceOfBaseInvariance.is_frame_of_is_unit_det5 _ (by rw [det_row_shear hPowNeZero]; exact isUnit_one)
  have hU := nondegenerate_update_add_mul3 hE hPowNeZero ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := row_shear_matrix_sum_eq_update (p := p) hPowNeZero i E
  have int : ξ E (rowShear3 α γ ((p : WittRing2 p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → SampleDomain → ZMod (p ^ n) => Uniform2 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (rowShear3 α γ ((p : ℤ) ^ i)) 1 a hE hU' (FrameLeftInvarianceOfBaseInvariance.is_frame_of_is_unit_det5 1 (by simp))
    have e : 1 * (rowShear3 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittRing2 p) = rowShear3 α γ ((p : WittRing2 p) ^ i) := by
      rw [Matrix.one_mul, map_int_cast_row_shear_matrix_pow]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.shearMatrix E a α γ i 1 hPowNeZero hE hComp)
  by_cases ht : t = 0
  · subst ht
    have e : rowShear3 α γ ((p : WittRing2 p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, row_shear_matrix_zero]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (PrimeCoordinates.PrimeFieldClosure p)ˣ := Units.mk0 t ht
  have hTeichEq : WittVector.teichmuller p t = WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p) := rfl
  have diag : ∀ E' : σ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p)))) a = ζ E' a := by
    intro E' hEPrime
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) γ u) hEPrime
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) γ u k : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := hSqrtBound lim p W n ζ ξ κ hn hp hex hR hT _ a (TeichmullerDiagonalLabelSymmetry.is_unit_det_teichmuller_diagonal γ u) diag E _ hE
    (frame ((p : WittRing2 p) ^ i * WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p))) *
      rowShear3 α γ ((p : WittRing2 p) ^ i * WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p)) =
      scaleTeichmullerColumn γ u (rowShear3 α γ ((p : WittRing2 p) ^ i)) := by
    rw [← row_shear_mul_teichmuller_diagonal hPowNeZero i u, TeichmullerDiagonalLabelSymmetry.mul_teichmuller_diagonal_eq_scale_column]
  obtain ⟨N, keep, tor⟩ := hR.limit_spec E γ hE
  have h := tor (rowShear3 α γ ((p : WittRing2 p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [hTeichEq]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| TeichmullerDiagonalBaseOfTransport.eq_of_torus_geometric_approximation lim N (keep a) _ h

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
