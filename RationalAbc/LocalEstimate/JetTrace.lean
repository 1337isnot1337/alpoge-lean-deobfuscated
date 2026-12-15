import RationalAbc.LocalEstimate.JetLimits
import RationalAbc.LocalEstimate.TraceInterval

/-!
# The finite matrix output lifts from a genuine quotient

Compute the constraints and coefficient spaces in the quotient by O,
using [O, ⊤]. Lift the final evaluated subspace into the ambient space. This
agrees exactly with adding the appropriate kernel at each matrix
image, as in JetSteps. The proof uses the trace–lift adjunction for
meets and joins, including empty meets and joins.

This is a bridge between the interval presentation and the ordinary
quotient by O, built for the argument in project 11, P.M66984 and P.M91655.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace SubmoduleModel Subquotients
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} (O : M.Sub Unit)
  {ι κ : Type} [Fintype ι] [Fintype κ] {J : Type}

-- New adjunction using P.M21307 lines 22–26 and 36–43.
private theorem trace_gc (ι : Type) [Fintype ι] :
    GaloisConnection (traceTo (M := M) (a := ⊤) (b := O) le_top ι) liftFromQuotient := by
  intro S T
  rw [← liftFromQuotient_le_iff, liftFromQuotient_traceTo, Sub.pow_top, inf_top_eq,
    sup_le_iff, and_iff_left (pow_le_liftFromQuotient T)]

private theorem lift_inf (f : J → (M.subquotient O ⊤ le_top).Sub ι) :
    liftFromQuotient (⨅ i, f i) = ⨅ i, liftFromQuotient (f i) :=
  (trace_gc O ι).u_iInf

private theorem lift_sup (f : J → (M.subquotient O ⊤ le_top).Sub ι) :
    liftFromQuotient (⨆ i, f i) = (⨆ i, liftFromQuotient (f i)) ⊔ O.pow ι := by
  have h := (trace_gc O ι).l_iSup (f := fun i => liftFromQuotient (f i))
  simp only [trace_lift] at h
  rw [← h, liftFromQuotient_traceTo, Sub.pow_top, inf_top_eq]

private theorem lift_preimage (t : Matrix κ ι K) (U : (M.subquotient O ⊤ le_top).Sub κ) :
    liftFromQuotient (U.comap2 t : (M.subquotient O ⊤ le_top).Sub ι) =
      (liftFromQuotient U).comap2 t := by
  rw [liftFromQuotient_comap, Sub.pow_top, inf_top_eq]

private theorem lift_shifts (U : (M.subquotient O ⊤ le_top).Sub ι)
    (t : J → Matrix κ ι K) :
    liftFromQuotient (⨆ i, (U.map (t i) : (M.subquotient O ⊤ le_top).Sub κ)) =
      (⨆ i, (liftFromQuotient U).map (t i) : M.Sub κ) ⊔ O.pow κ := by
  rw [lift_sup]
  simp only [liftFromQuotient_map]
  exact le_antisymm
    (sup_le (iSup_le fun i => sup_le ((le_iSup (fun j => ((liftFromQuotient U).map (t j) : M.Sub κ)) i).trans le_sup_left) le_sup_right) le_sup_right)
    (sup_le_sup (iSup_mono fun _ => le_sup_left) le_rfl)

private theorem lift_product {e : ℕ} (A : Fin e → (M.subquotient O ⊤ le_top).Sub Unit) :
    liftFromQuotient (productSpace A) = productSpace (M := M) (fun j => liftFromQuotient (A j)) := by
  unfold productSpace
  rw [lift_inf]
  refine iInf_congr fun j => ?_
  exact lift_preimage O (fun (_ : Unit) (i : Fin e) => if i = j then 1 else 0) (A j)

variable (N : Finset (OnePoint K)) (σ : OnePoint K → OnePoint K) (R : ℕ)
  (z : OnePoint K → ℝ → (M.subquotient O ⊤ le_top).Sub Unit)

-- New lift lemmas for the operations defined in P.M91655 lines 28–33.
private theorem lift_constraints (e : ℕ) :
    liftFromQuotient (constraints N σ R ⊥ z e) =
      constraints N σ R O (fun v b => liftFromQuotient (z v b)) e := by
  simp only [constraints, Sub.pow_bot, sup_bot_eq, lift_inf, liftFromQuotient_map,
    lift_product]

private theorem lift_span (e e' : ℕ) :
    liftFromQuotient (span N σ R ⊥ z e e') =
      span N σ R O (fun v b => liftFromQuotient (z v b)) e e' := by
  simp only [span, Sub.pow_bot, sup_bot_eq, lift_shifts, lift_constraints]

private theorem lift_coefficients (e : ℕ) :
    liftFromQuotient (coefficients N σ R ⊥ z e) =
      coefficients N σ R O (fun v b => liftFromQuotient (z v b)) e := by
  simp only [coefficients, lift_preimage, lift_span]

-- New lift identity supporting the order argument in P.M66984 lines 52–61.
/-- Compare the actual subquotient computation with its expression
in ambient coordinates, at a common radius and every real level. -/
theorem lift_output (s : OnePoint K) (a : ℝ) :
    liftFromQuotient (output N σ R ⊥ z s a) =
      output N σ R O (fun v b => liftFromQuotient (z v b)) s a := by
  simp only [output, sup_bot_eq, liftFromQuotient_map, lift_coefficients, Sub.pow_unit]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
