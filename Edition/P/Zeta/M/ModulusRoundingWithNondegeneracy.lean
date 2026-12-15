/- Reading edition
Replaces a family of modulus q by one of modulus N⌊q/N⌋ while preserving joint
nondegeneracy with a fixed map and bounding coordinate disagreement.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.M.ModularVectorCouplingsAndTranslations
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ModulusRounding
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_nondegenerate_rounded_modulus (w : Setup2 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' N : ℕ} [NeZero q] [NeZero q']
    [NeZero (N * (q / N))] (hNLeQ : N ≤ q) (X : SampleDomain → ResidueVector w.D q') (inputFamily : κ → SampleDomain → ResidueVector w.D q)
    (hU : Uniform2 (pair2 X fun o k => inputFamily k o)) :
    ∃ reducedPair : κ → SampleDomain → ResidueVector w.D (N * (q / N)), Uniform2 (pair2 X fun o k => reducedPair k o) ∧
      prob (fun o => ∃ k j, ((reducedPair k o j).val : ℕ) ≠ (inputFamily k o j).val) ≤
        Fintype.card κ * Fintype.card w.D * (N : ℝ) / q := by
  classical
  have hNNeZero : N ≠ 0 := fun h => NeZero.ne (N * (q / N)) (by simp [h])
  have hMulDivLeQ : N * (q / N) ≤ q := Nat.mul_div_le q N
  obtain ⟨Θ, hΘ, hThetaAux, f, hf⟩ := RealizationSystem.exists_smaller_modulus_coupling_map (D := κ × w.D) hMulDivLeQ
  let Y : SampleDomain → ResidueVector (κ × w.D) q := fun o p => inputFamily p.1 o p.2
  let pairXY : SampleDomain → ResidueVector w.D q' × ResidueVector (κ × w.D) q := fun o => (X o, Y o)
  have hPairNondegenerate : Uniform2 pairXY :=
    Locality.nondegenerate_comp_equiv hU (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod q)).symm)
  obtain ⟨W, hW, hWAux⟩ := RealizationSystem.exists_nondegenerate_indep_family (σ := Unit) (fun _ => pairXY) (fun _ => hPairNondegenerate.1) Θ
  have hE : Uniform2 (fun o (_ : Unit) => pairXY o) :=
    Locality.nondegenerate_comp_equiv hPairNondegenerate (Equiv.funUnique Unit (ResidueVector w.D q' × ResidueVector (κ × w.D) q)).symm
  have hJointAux := AuxiliaryTheory.PrimeCoordinates.TowerApproximation.nondegenerate_pair_linear_forms hE hW hWAux
  let e2 : (Unit → ResidueVector w.D q' × ResidueVector (κ × w.D) q) × Θ ≃ (ResidueVector (κ × w.D) q × Θ) × ResidueVector w.D q' :=
    { toFun := fun a => (((a.1 ()).2, a.2), (a.1 ()).1)
      invFun := fun b => (fun _ => (b.2, b.1.1), b.1.2)
      left_inv := fun a => Prod.ext (funext fun u => by cases u; rfl) rfl
      right_inv := fun b => rfl }
  have hYW : Uniform2 (pair2 (pair2 Y W) X) := Locality.nondegenerate_comp_equiv hJointAux e2
  obtain ⟨hu, hpr⟩ := hf Y W X hYW
  refine ⟨fun k o j => f (Y o) (W o) (k, j), ?_, ?_⟩
  · exact Locality.nondegenerate_comp_equiv hu ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod (N * (q / N))))))
  · have hMismatchEventEq : (fun o => ∃ k j, ((f (Y o) (W o) (k, j)).val : ℕ) ≠ (inputFamily k o j).val) =
        (fun o => ∃ p : κ × w.D, (f (Y o) (W o) p).val ≠ (Y o p).val) := by
      funext o
      exact propext ⟨fun ⟨k, j, h⟩ => ⟨(k, j), h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
    rw [hMismatchEventEq]
    refine hpr.trans ?_
    rw [Fintype.card_prod]
    have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hRemainderLeN : (q : ℝ) - (N : ℝ) * ((q / N : ℕ) : ℝ) ≤ N := by
      have h1 : q % N + N * (q / N) = q := Nat.mod_add_div q N
      have h2 : q % N < N := Nat.mod_lt q (Nat.pos_of_ne_zero hNNeZero)
      have h3 : ((q % N : ℕ) : ℝ) + (N : ℝ) * ((q / N : ℕ) : ℝ) = q := by exact_mod_cast h1
      have h4 : ((q % N : ℕ) : ℝ) ≤ N := by exact_mod_cast h2.le
      linarith
    push_cast
    refine div_le_div_of_nonneg_right ?_ hQPos.le
    exact mul_le_mul_of_nonneg_left hRemainderLeN (by positivity)

end ZetaTheory.RealizationSystem.ModulusRounding
