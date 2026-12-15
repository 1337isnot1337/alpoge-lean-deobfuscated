/- Reading edition
Proves that p-derivations extend along standard étale algebras with prescribed values on
generators, using an auxiliary twisted Witt ring construction.
-/

module
public import P.AbelianHeights.E.ExtensionReductionStatements
import P.AbelianHeights.F.FormallySmoothTwistedDerivationLift
import P.AbelianHeights.T.TwistedLengthTwoWittRing
import P.AbelianHeights.W.WittCarryPolynomialIdentities

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.extensionImpliesReduction
open MvPolynomial SlotRelation

public theorem etale_derivation_extends : EtaleDerivationExtends := by
  intro p _ σ S _ _ P x ξ
  have ring := exists_twisted_witt_ring floor_mismatch_properties
  obtain ⟨V, _, first, second, hj, hb⟩ := ring p S 1
  choose v hWitness using fun j => hb.2 (x (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)), ξ j)
  let h := eval₂Hom (Int.castRingHom V) v
  have e : ∀ a, first (h a) = x.comp (algebraMap _ P.Ring) a := fun a => RingHom.congr_fun (f := first.comp h)
    (MvPolynomial.ringHom_ext (fun r => by simp) fun j => by simpa [h] using congrArg Prod.fst (hWitness j)) a
  obtain ⟨δ, h₁, h₂⟩ := twisted_derivation_extends_formally_smooth ring p (MvPolynomial σ ℤ) P.Ring S x 1 (fun a => second (h a))
    ⟨fun a b => by rw [map_add, hj.map_add, e, e], fun a b => by rw [map_mul, hj.map_mul, e, e]⟩
  exact ⟨δ, h₁, fun j => by simpa [h, h₂] using congrArg Prod.snd (hWitness j)⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.extensionImpliesReduction
