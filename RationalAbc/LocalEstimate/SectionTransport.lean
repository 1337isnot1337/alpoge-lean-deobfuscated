import RationalAbc.LocalEstimate.SectionTranslated
import RationalAbc.LocalEstimate.CongruenceReduction

/-!
# Passing the affine coefficient estimate to a prime

Project 11, P.M66005:10–40. At q = −n the local basis consists of
the powers of X+n. Use the full-node derivative estimate at shift ik
over ℚ, then transport its image through an integral change of basis.
This route never assumes the stronger estimate with shift i(k−2).
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.SubmoduleModel
open Preliminary.Exchange.ProjectiveInterpolation
open JetSteps

variable {G : ValuedSpace.{0} ℚ} {M : SubmoduleModel.{0} ℤ} {k ρ : ℕ} {N : Fin k → ℤ}

theorem translate_origin (n e : ℕ) :
    (translate n e).map (Int.castRingHom ℚ) =
      changeMatrix (nodeMatrix (((-(n : ℤ) : ℤ) : ℚ) : OnePoint ℚ)) e := by
  rw [translate_cast]
  simp [nodeMatrix]

theorem translated_integral (R : Reduction G M) (n : ℕ) (E : AffineJet G N ρ (-(n : ℤ)))
    (inj : Function.Injective (fun a => (N a : ℚ)))
    (away : ∀ a, ((-(n : ℤ) : ℤ) : ℚ) ≠ (N a : ℚ)) (j : ℕ) :
    R.lower (j + 1) ((cutBox N ρ E.z).comap2 ((rows N ρ (j + 1)).map (Int.castRingHom ℚ))) ≤
      (coefficientBox (M := M) fun i : Fin (j + 1) =>
        R.single (E.x.step (((k * ρ : ℕ) : ℝ) - j - (i : ℕ) * k))).map (translate n (j + 1)) := by
  let g := translate n (j + 1)
  let t := g.map (Int.castRingHom ℚ)
  let X := (cutBox N ρ E.z).comap2 ((rows N ρ (j + 1)).map (Int.castRingHom ℚ))
  have unit : IsUnit g.det := by rw [show g.det = 1 from translate_det _ _]; exact isUnit_one
  have bound : X.comap2 t ≤ productSpace (M := G) fun i : Fin (j + 1) =>
      E.x.step (((k * ρ : ℕ) : ℝ) - j - (i : ℕ) * k) := by
    rw [show t = _ from translate_origin n (j + 1)]
    exact E.translated_step inj away j
  have onto : (⊤ : G.Sub (Fin (j + 1))).map t = ⊤ := by
    rw [show t = _ from translate_origin n (j + 1)]
    exact Sub.map_top_of_rightInverse (local_inverse (K := ℚ) (-(n : ℤ)) (j + 1)).2
  have split := R.split g unit (X.comap2 t)
  change R.lower _ ((X.comap2 t).map t) ≤ _ at split
  rw [Sub.map_comap_eq2, onto, top_inf_eq] at split
  exact split.trans (Sub.map_mono2 _ (((R.lower _).monotone bound).trans (R.box _)))

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
