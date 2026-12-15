import RationalAbc.LocalEstimate.CongruenceTransport

/-!
# Two coefficient inclusions from monotonicity and the image inequality

At a fixed prime, reduction is monotone and the image of a reduction
lies in the reduction of the image for any integral matrix. Coordinate
projections give the inclusion for coefficient boxes. For an integral
change of basis with unit determinant, use the same law on its inverse.

This specializes the argument of project 11 P.M50779:71–86 to the
directions needed in P.M66005. The input is P.M32461:33,40–41.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.SubmoduleModel
open Preliminary.Exchange.ProjectiveInterpolation
namespace PrimeCosts.Congruence

variable {N : ValuedSpace.{0} ℚ} {M : SubmoduleModel.{0} ℤ}

def Reduction.of_maps
    (lower : ∀ (ι : Type) [Fintype ι], N.Sub ι →o M.Sub ι)
    (image : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (X : N.Sub ι),
      (lower ι X).map g ≤ lower κ (X.map (g.map (Int.castRingHom ℚ)))) :
    Reduction N M where
  lower e := lower (Fin e)
  single := lower Unit
  box := by
    intro e V
    refine Finset.le_inf fun i _ => Sub.map_le_iff_le_comap2.mp ?_
    let f : Unit → Fin e := fun _ => i
    apply (image (coordinateMatrix ℤ f) (JetSteps.productSpace (M := N) V)).trans
    rw [coordinateMatrix_map]
    apply (lower Unit).monotone
    apply Sub.map_le_iff_le_comap2.mpr
    have row : coordinateMatrix ℚ f = (fun (_ : Unit) (j : Fin e) => if j = i then 1 else 0) := by
      funext a j
      by_cases h : j = i <;> simp [coordinateMatrix, f, h]
    rw [row]
    exact iInf_le (fun j : Fin e => (V j).comap2
      (fun (_ : Unit) (r : Fin e) => if r = j then 1 else 0)) i
  split := by
    intro e g unit X
    have inv : (g⁻¹).map (Int.castRingHom ℚ) * g.map (Int.castRingHom ℚ) = 1 := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ unit]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have back := image g⁻¹ (X.map (g.map (Int.castRingHom ℚ)))
    rw [Sub.map_map, inv, Sub.map_one2] at back
    have h := Sub.map_mono2 g back
    rw [Sub.map_map, Matrix.mul_nonsing_inv _ unit, Sub.map_one2] at h
    exact h

end PrimeCosts.Congruence
end RationalAbcReading.LocalGeometry
