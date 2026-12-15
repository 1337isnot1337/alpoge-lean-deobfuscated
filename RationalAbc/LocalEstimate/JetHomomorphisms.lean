import RationalAbc.LocalEstimate.JetLimits
import RationalAbc.LocalEstimate.ValuedActions

/-!
# Transport between two jet limits in native coordinates

P.M12300:108–111. Assume both jet limit formulas with kernel ⊥,
identity lift, common field K, scale q > 1 and parameter changes σ.
The valued spaces M and M′ and targets Y and Y′ may differ.
At each stage f a map preserving length on M.Sub Unit commutes
with scaling by q^f, truncation and rounding. It also commutes
with the finite joins, meets, matrix images and preimages in the
jet output. The resulting equality of steps passes to the limit
because the induced map on filtrations is an isometry.

-/

open Filter Topology RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K Y Y' : Type} [Field K]
    {M M' : ValuedSpace.{0} K}
    {φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel}

namespace JetSteps
variable {ι α : Type} [Fintype ι] [Fintype α]

private theorem app_finite_iInf (f : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (A : α → M.Sub ι) : f.app ι (⨅ i, A i) = ⨅ i, f.app ι (A i) := by
  simpa [Finset.inf_eq_iInf] using f.app_finset_inf Finset.univ A

private theorem app_finite_iSup (f : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (A : α → M.Sub ι) : f.app ι (⨆ i, A i) = ⨆ i, f.app ι (A i) := by
  simpa [Finset.sup_eq_iSup] using f.app_finset_sup Finset.univ A

private theorem productSpace_hom (f : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    {e : ℕ} (A : Fin e → M.Sub Unit) :
    f.app (Fin e) (productSpace (M := M) A) =
      productSpace (M := M') (fun j => f.app Unit (A j)) := by
  rw [productSpace, productSpace, app_finite_iInf]
  apply iInf_congr
  intro j
  exact f.comapComm (fun (_ : Unit) i => if i = j then 1 else 0) (A j)

theorem output_hom (f : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (N : Finset (OnePoint K)) (σ : OnePoint K → OnePoint K) (r : ℕ)
    (z : OnePoint K → ℝ → M.Sub Unit) (s : OnePoint K) (a : ℝ) :
    f.app Unit (output N σ r ⊥ z s a) =
      output N σ r ⊥ (fun v b => f.app Unit (z v b)) s a := by
  simp only [output, coefficients, span, constraints, productSpace_hom, SubmoduleModel.Sub.pow_bot,
    sup_bot_eq, f.mapComm, f.comapComm, app_finite_iInf, app_finite_iSup]

end JetSteps

variable [MetricSpace Y] [MetricCone Y] [MetricSpace Y'] [MetricCone Y']
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    {I : ProjectiveInterpolation K (LatticeFiltration (M'.Sub Unit)) Y'}
    {q : ℕ} {σ : ℕ → OnePoint K → OnePoint K}

private theorem step_integerInput_hom
    (h : ∀ A : M.Sub Unit, subspaceLength (M := M') (φ.app Unit A) = subspaceLength A)
    (hq : 1 < q) (f : ℕ) (x : M.UnitFiltration) (a : ℝ) :
    φ.app Unit ((integerInput q f x).step a) =
      (integerInput q f (mapUnitFiltration φ h x)).step a := by
  have pos : 0 < (q : ℝ≥0) ^ f := pow_pos (Nat.cast_pos.2 (zero_lt_one.trans hq)) f
  simp only [integerInput, clipRound, step_discretize, step_truncate,
    step_smul_of_ne_zero pos.ne', step_mapUnitFiltration]
  split_ifs <;> simp

theorem HasJetLimits.mapUnit (limits : J.HasJetLimits (M := M) ⊥ id q σ)
    (other : I.HasJetLimits (M := M') ⊥ id q σ) (hq : 1 < q)
    (h : ∀ A : M.Sub Unit, subspaceLength (M := M') (φ.app Unit A) = subspaceLength A)
    (N : Finset (OnePoint K)) (z : OnePoint K → M.UnitFiltration) (s : OnePoint K) :
    I.interpolate N (fun v => mapUnitFiltration φ h (z v)) s =
      mapUnitFiltration φ h (J.interpolate N z s) := by
  obtain ⟨x, hx, sx⟩ := limits N z s
  obtain ⟨y, hy, sy⟩ := other N (fun v => mapUnitFiltration φ h (z v)) s
  have same : y = fun f => mapUnitFiltration φ h (x f) := by
    funext f
    apply LatticeFiltration.ext
    funext a
    have left := sy f a
    have right := sx f a
    simp only [id_eq] at left right
    rw [left, step_mapUnitFiltration, right, JetSteps.output_hom]
    simp only [step_integerInput_hom h hq]
  rw [same] at hy
  exact tendsto_nhds_unique hy (((isometry_mapUnitFiltration φ h).continuous.tendsto _).comp hx)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
