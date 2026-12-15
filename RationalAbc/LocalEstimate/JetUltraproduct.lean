import RationalAbc.LocalEstimate.ValuedUltraproduct
import RationalAbc.LocalEstimate.JetSteps

/-!
# Jet calculations commute with an ultraproduct

For a fixed radius and threshold the number of coefficients, nodes
and shifts is finite. The maps, inverse images, sums and intersections
therefore all pass through the class map. No infinite meet is moved
through that map.

This gives the coefficient-space calculation used in P.M68778:44–54
for the zero quotient, directly with a common indexing of the nodes.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I}
  {M : I → ValuedSpace.{0} K} {A : ValuedSpace.{0} K}
  (U : ValuedSpace.Ultraproduct 𝒰 M A) {ι α : Type} [Fintype ι] [Fintype α]

private theorem class_finite_inf (x : ∀ i, α → (M i).Sub ι) :
    U.subspaceClass (fun i => ⨅ a, x i a) = ⨅ a, U.subspaceClass (fun i => x i a) := by
  classical
  suffices h : ∀ s : Finset α, U.subspaceClass (fun i => s.inf (x i)) =
      s.inf (fun a => U.subspaceClass (fun i => x i a)) by
    simpa [Finset.inf_eq_iInf] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact U.class_top
  | @insert a s _ ih =>
    simp only [Finset.inf_insert]
    exact (U.class_inf (fun i => x i a) (fun i => s.inf (x i))).trans
      (congrArg (fun S => U.subspaceClass (fun i => x i a) ⊓ S) ih)

private theorem class_finite_sup (x : ∀ i, α → (M i).Sub ι) :
    U.subspaceClass (fun i => ⨆ a, x i a) = ⨆ a, U.subspaceClass (fun i => x i a) := by
  classical
  suffices h : ∀ s : Finset α, U.subspaceClass (fun i => s.sup (x i)) =
      s.sup (fun a => U.subspaceClass (fun i => x i a)) by
    simpa [Finset.sup_eq_iSup] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact U.class_bot
  | @insert a s _ ih =>
    simp only [Finset.sup_insert]
    exact (U.class_sup (fun i => x i a) (fun i => s.sup (x i))).trans
      (congrArg (fun S => U.subspaceClass (fun i => x i a) ⊔ S) ih)

private theorem class_productSpace {e : ℕ} (x : ∀ i, Fin e → (M i).Sub Unit) :
    U.subspaceClass (fun i => productSpace (M := M i) (x i)) =
      productSpace (M := A) (fun j => U.subspaceClass (fun i => x i j)) := by
  simp only [productSpace, class_finite_inf]
  apply iInf_congr
  intro j
  exact U.class_comap (fun (_ : Unit) i => if i = j then 1 else 0) (fun i => x i j)

theorem class_output (N : Finset (OnePoint K)) (σ : OnePoint K → OnePoint K)
    (R : ℕ) (z : ∀ i, OnePoint K → ℝ → (M i).Sub Unit) (s : OnePoint K) (a : ℝ) :
    U.subspaceClass (fun i => output N σ R ⊥ (z i) s a) =
      output N σ R ⊥ (fun v b => U.subspaceClass fun i => z i v b) s a := by
  simp only [output, coefficients, span, constraints, class_productSpace, Sub.pow_bot, sup_bot_eq,
    U.class_map, U.class_comap, class_finite_sup, class_finite_inf]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
