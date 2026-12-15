/- Reading edition
Bounds a shifted value of a supported element under a basis-like datum by a gram pairing
involving a generic fiber plus an error term, when q is at least twice R.
-/

module

public import P.AuxiliaryBounds.J.JetDefectsUnderChartMatrices
public import P.AuxiliaryBounds.T.TruncatedSymmetricPowerShearMatrices

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

theorem shifted_value_le_gram_add_error {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : IsIntegerStep x R) {q : ℕ}
    (hq : 2 * R ≤ q) :
    𝔟.truncatedLocalPairing (shear6 u) x R ≤
      pairing2 (Filtration2.indicator2 ((reducedSaturatedFamily P 𝔟).eval2 (zmodToAlgClosure P (u : ZMod P), 1))) (A.restrictValue P x) + localDefect2 P 𝔟 (u : ZMod P) q := by
  set v : ZMod P := (u : ZMod P) with hWitness
  have hDetNeZero : (shear6 u).det ≠ 0 := by simp [shear6, Matrix.det_fin_two]
  have hdet' : (chartMatrix (selectedOnePoint P v)).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  obtain ⟨hfin, hrk, -, -⟩ := reducedSaturated_finiteDegree P h
  have hL : A.red P (jetStepSpace x R) = jetStepSpace (A.restrictValue P x) R := by
    unfold jetStepSpace
    rw [ArithmeticModel.red_sigmaTensor]
    congr 1
  have key : ∀ e, FiniteRankModel.size2 (𝔟.jets (shear6 u) (2 * R) ⊓ jetStepSpace x R) ≤
      FiniteRankModel.size2 (𝔟.jets (shear6 u) (2 * R)) + FiniteRankModel.size2 ((reducedSaturatedFamily P 𝔟).jets (chartMatrix (selectedOnePoint P v)) (2 * R) ⊓
        jetStepSpace (A.restrictValue P x) R) - FiniteRankModel.size2 ((reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) (2 * R) e)) := by
    intro e
    have hj := truncInvSymPow_shiftSplit_eq_cast u (2 * R) e
    have hTruncInvSymPowAux := truncInvSymPow_chart_eq_cast P u (2 * R) e
    have e1 := dim_inf_comap_eq (truncInvSymPow (shear6 u) (2 * R) e) (𝔟.b e) (jetStepSpace x R)
    have hRedInfLe : A.red P (𝔟.b e ⊓ (jetStepSpace x R).comap2 (truncInvSymPow (shear6 u) (2 * R) e)) ≤
        A.red P (𝔟.b e) ⊓ (jetStepSpace (A.restrictValue P x) R).comap2 (truncInvSymPow (chartMatrix (selectedOnePoint P v)) (2 * R) e) := by
      rw [hj, hTruncInvSymPowAux, ← hL]
      exact ArithmeticModel.red_inf_comap_le P _ _ _
    have e2 : FiniteRankModel.size2 (𝔟.b e ⊓ (jetStepSpace x R).comap2 (truncInvSymPow (shear6 u) (2 * R) e)) ≤
        FiniteRankModel.size2 (A.red P (𝔟.b e) ⊓ (jetStepSpace (A.restrictValue P x) R).comap2 (truncInvSymPow (chartMatrix (selectedOnePoint P v)) (2 * R) e)) := by
      rw [← A.dim_red P (𝔟.b e ⊓ (jetStepSpace x R).comap2 (truncInvSymPow (shear6 u) (2 * R) e))]
      exact FiniteRankModel.dim_mono hRedInfLe
    have hReducedJetMapAux := dim_inf_comap_eq (truncInvSymPow (chartMatrix (selectedOnePoint P v)) (2 * R) e) (A.red P (𝔟.b e)) (jetStepSpace (A.restrictValue P x) R)
    have hsub : (A.red P (𝔟.b e)).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) (2 * R) e) ≤
        (reducedSaturatedFamily P 𝔟).jets (chartMatrix (selectedOnePoint P v)) (2 * R) :=
      (le_iSup (fun e => (reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) (2 * R) e)) e).trans
        (jetSpanSup_le_jets P h v (2 * R))
    have hReducedMapInfDimLe : FiniteRankModel.size2 ((A.red P (𝔟.b e)).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) (2 * R) e) ⊓ jetStepSpace (A.restrictValue P x) R) ≤
        FiniteRankModel.size2 ((reducedSaturatedFamily P 𝔟).jets (chartMatrix (selectedOnePoint P v)) (2 * R) ⊓ jetStepSpace (A.restrictValue P x) R) :=
      FiniteRankModel.dim_mono (inf_le_inf_right _ hsub)
    have hRedBasisAux := A.dim_red P (𝔟.b e)
    have hX := map_truncInvSymPow_le_jets 𝔟 hDetNeZero (2 * R) e
    have hm := FiniteRankModel.dim_sup_add_dim_inf ((𝔟.b e).map (truncInvSymPow (shear6 u) (2 * R) e)) (𝔟.jets (shear6 u) (2 * R) ⊓ jetStepSpace x R)
    have h7 : (𝔟.b e).map (truncInvSymPow (shear6 u) (2 * R) e) ⊓ (𝔟.jets (shear6 u) (2 * R) ⊓ jetStepSpace x R) =
        (𝔟.b e).map (truncInvSymPow (shear6 u) (2 * R) e) ⊓ jetStepSpace x R := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have hMapSupInfDimLe : FiniteRankModel.size2 ((𝔟.b e).map (truncInvSymPow (shear6 u) (2 * R) e) ⊔ (𝔟.jets (shear6 u) (2 * R) ⊓ jetStepSpace x R)) ≤
        FiniteRankModel.size2 (𝔟.jets (shear6 u) (2 * R)) := FiniteRankModel.dim_mono (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - FiniteRankModel.size2 ((A.red P (𝔟.b e)).map (truncInvSymPow (chartMatrix (selectedOnePoint P v)) (2 * R) e))
    linarith
  have hlim := (tendsto_dim_mapped_jets P 𝔟 v (2 * R)).const_sub
    (FiniteRankModel.size2 (𝔟.jets (shear6 u) (2 * R)) + FiniteRankModel.size2 ((reducedSaturatedFamily P 𝔟).jets (chartMatrix (selectedOnePoint P v)) (2 * R) ⊓
      jetStepSpace (A.restrictValue P x) R))
  have hLimitLe := ge_of_tendsto' hlim key
  have hValJet := SaturatedFamily.val_jet 𝔟 hDetNeZero (2 * R)
  have hb := truncatedLocalPairing_le_gram hfin hdet' (ArithmeticModel.bounded_by_reduce P hx)
  have hz := kernelVector_chartMatrix P v
  simp only [kernelVector] at hz
  rw [hz] at hb
  have hom : localDefect2 P 𝔟 v (2 * R) ≤ localDefect2 P 𝔟 v q := monotone_jetDefect P h v hq
  unfold SaturatedFamily.truncatedLocalPairing at hb ⊢
  unfold localDefect2 at hom
  rw [hrk] at hb
  push_cast at hValJet hom ⊢
  unfold localDefect2
  linarith

end ZeroEstimates
