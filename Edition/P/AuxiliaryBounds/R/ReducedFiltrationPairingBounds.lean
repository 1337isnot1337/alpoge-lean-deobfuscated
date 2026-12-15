/- Reading edition
Bounds truncated local pairings of a saturated filtration, evaluated at infinity or at a
shift, by Gram pairings with reduced filtrations plus endomorphism-order correction terms.
-/

module

public import P.AuxiliaryBounds.R.ReducedJetSpacesAndLocalPairings
public import P.AuxiliaryBounds.S.ShiftedValueGramBound
public import P.Auxiliary.S.SaturatedFiltrationIntegrals
public import P.Auxiliary.S.SaturatedFiltrationApproximation
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.M.MaximalFiltrationForDegreeFunctions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels MeasureTheory

variable {A : ArithmeticModel} (P : Nat.Primes)

theorem truncPairing_infty_le_gram (c : SaturatedFiltration A.M) {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) (q : ℕ) {p : algClosureZMod P × algClosureZMod P}
    (hp : p ≠ 0) :
    c.truncatedLocalPairing (chartMatrix OnePoint.infty) y R - c.degree4 + ∑ v : ZMod P, filtrationDefect P c v q ≤ pairing2 (filtrationFiber P c p) (A.restrictValue P y) := by
  have hg : (chartMatrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have hF : Integrable fun a => (c.step a).truncatedLocalPairing (chartMatrix OnePoint.infty) y R - if a < 0 then y.mean2 else 0 :=
    DataLemmas.integrable_step c (fun 𝔟 => 𝔟.truncatedLocalPairing (chartMatrix OnePoint.infty) y R)
      (by rw [DataLemmas.truncated_local_pairing_const hg hy, FiltrationCost.gram_indicator_bot])
      (by rw [DataLemmas.truncated_local_pairing_const hg hy, Filtration2.inner_indicator_top])
  have hD : Integrable fun a => (c.step a).degree4 := StepIntegrability.integrable_step_degree c
  have hO : ∀ v : ZMod P, Integrable fun a => localDefect2 P (c.step a) v q := fun v => integrable_jetDefect P c v q
  obtain ⟨hG, hip⟩ := DataLemmas.inner_eq_integral_centered_step (filtrationFiber P c p) (A.restrictValue P y)
  have hm : (A.restrictValue P y).mean2 = y.mean2 := (AuxiliaryTheory.PrimeCoordinates.degree_reduce P y).1
  have hCoeffBound15 : ∀ a, ((c.step a).truncatedLocalPairing (chartMatrix OnePoint.infty) y R - if a < 0 then y.mean2 else 0) -
      (c.step a).degree4 + ∑ v : ZMod P, localDefect2 P (c.step a) v q ≤
      pairing2 (Filtration2.indicator2 ((filtrationFiber P c p).step a)) (A.restrictValue P y) - if a < 0 then (A.restrictValue P y).mean2 else 0 := by
    intro a
    have h := local_pairing_add_orders_le_gram P (c.deg a) hy q hp
    rw [reducedFiltration_step P c hp a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ v : ZMod P, localDefect2 P (c.step a) v q = ∑ v : ZMod P, filtrationDefect P c v q :=
    integral_finset_sum _ fun v _ => hO v
  calc c.truncatedLocalPairing (chartMatrix OnePoint.infty) y R - c.degree4 + ∑ v : ZMod P, filtrationDefect P c v q
      = ∫ a, (((c.step a).truncatedLocalPairing (chartMatrix OnePoint.infty) y R - if a < 0 then y.mean2 else 0) -
          (c.step a).degree4 + ∑ v : ZMod P, localDefect2 P (c.step a) v q) := by
        have e1 := integral_add (hF.sub hD) (integrable_finset_sum Finset.univ fun v _ => hO v)
        have e2 := integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have hPairingIntegral : c.truncatedLocalPairing (chartMatrix OnePoint.infty) y R =
            ∫ a, ((c.step a).truncatedLocalPairing (chartMatrix OnePoint.infty) y R - if a < 0 then y.mean2 else 0) := rfl
        have hDegreeIntegral : c.degree4 = ∫ a, (c.step a).degree4 := rfl
        rw [e1, e2, hsum, hPairingIntegral, hDegreeIntegral]
    _ ≤ ∫ a, (pairing2 (Filtration2.indicator2 ((filtrationFiber P c p).step a)) (A.restrictValue P y) - if a < 0 then (A.restrictValue P y).mean2 else 0) :=
        integral_mono ((hF.sub hD).add (integrable_finset_sum _ fun v _ => hO v)) hG hCoeffBound15
    _ = pairing2 (filtrationFiber P c p) (A.restrictValue P y) := hip.symm

theorem truncPairing_shift_le_gram (c : SaturatedFiltration A.M) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : IsIntegerStep x R) {q : ℕ} (hq : 2 * R ≤ q) :
    c.truncatedLocalPairing (shear6 u) x R ≤ pairing2 (filtrationFiber P c (zmodToAlgClosure P (u : ZMod P), 1)) (A.restrictValue P x) + filtrationDefect P c (u : ZMod P) q := by
  have hg : (shear6 u).det ≠ 0 := by simp [shear6, Matrix.det_fin_two]
  have hp : ((zmodToAlgClosure P (u : ZMod P), 1) : algClosureZMod P × algClosureZMod P) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Prod.snd h)
  have hF : Integrable fun a => (c.step a).truncatedLocalPairing (shear6 u) x R - if a < 0 then x.mean2 else 0 :=
    DataLemmas.integrable_step c (fun 𝔟 => 𝔟.truncatedLocalPairing (shear6 u) x R)
      (by rw [DataLemmas.truncated_local_pairing_const hg hx, FiltrationCost.gram_indicator_bot])
      (by rw [DataLemmas.truncated_local_pairing_const hg hx, Filtration2.inner_indicator_top])
  have hO : Integrable fun a => localDefect2 P (c.step a) (u : ZMod P) q := integrable_jetDefect P c _ q
  obtain ⟨hG, hip⟩ := DataLemmas.inner_eq_integral_centered_step (filtrationFiber P c (zmodToAlgClosure P (u : ZMod P), 1)) (A.restrictValue P x)
  have hm : (A.restrictValue P x).mean2 = x.mean2 := (AuxiliaryTheory.PrimeCoordinates.degree_reduce P x).1
  have hCoeffBound15 : ∀ a, ((c.step a).truncatedLocalPairing (shear6 u) x R - if a < 0 then x.mean2 else 0) ≤
      (pairing2 (Filtration2.indicator2 ((filtrationFiber P c (zmodToAlgClosure P (u : ZMod P), 1)).step a)) (A.restrictValue P x) -
        if a < 0 then (A.restrictValue P x).mean2 else 0) + localDefect2 P (c.step a) (u : ZMod P) q := by
    intro a
    have h := shifted_value_le_gram_add_error P (c.deg a) u hx hq
    rw [reducedFiltration_step P c hp a, hm]
    split_ifs <;> linarith
  calc c.truncatedLocalPairing (shear6 u) x R
      = ∫ a, ((c.step a).truncatedLocalPairing (shear6 u) x R - if a < 0 then x.mean2 else 0) := rfl
    _ ≤ ∫ a, ((pairing2 (Filtration2.indicator2 ((filtrationFiber P c (zmodToAlgClosure P (u : ZMod P), 1)).step a)) (A.restrictValue P x) -
          if a < 0 then (A.restrictValue P x).mean2 else 0) + localDefect2 P (c.step a) (u : ZMod P) q) :=
        integral_mono hF (hG.add hO) hCoeffBound15
    _ = pairing2 (filtrationFiber P c (zmodToAlgClosure P (u : ZMod P), 1)) (A.restrictValue P x) + filtrationDefect P c (u : ZMod P) q := by
        rw [integral_add hG hO, ← hip]; rfl

end ZeroEstimates
