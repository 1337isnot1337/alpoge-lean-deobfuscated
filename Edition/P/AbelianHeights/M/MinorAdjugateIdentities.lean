/- Reading edition
Proves identities relating minors of a generic frame to deflated fibers, expressing them
through adjugate matrices and exchange relations obtained by replacing one index of a
minor.
-/

module
public import P.AbelianHeights.D.DerivationAndTensorAuxiliaries

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem minor_mul_deflated_sum (P : ChartDerivationData B ν g y) (E E' : Fin g → ν) (j : Fin g)
    (v : Fin g → K) :
    algebraMap B K (P.minor E) * ∑ k, P.scaledCofactor E' j k * v k =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) *
        ∑ k, P.scaledCofactor E i k * v k := by
  calc algebraMap B K (P.minor E) * ∑ k, P.scaledCofactor E' j k * v k
      = ∑ k, P.scaledCofactor E' j k * (algebraMap B K (P.minor E) • v) k := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, (∑ k, P.scaledCofactor E i k * v k) * ∑ k, P.scaledCofactor E' j k * P.coordinates2 (E i) k := by
        rw [P.minor_smul_eq_sum_cofactor_smul_coords]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [P.sum_cofactor_coord_eq_minor, mul_comm]

private theorem deflatedFiber_eq_adjugate (P : ChartDerivationData B ν g y) (E : Fin g → ν) (i k : Fin g) :
    P.scaledCofactor E i k = P.volume * (Matrix.of fun i j => P.coordinates2 (E i) j).adjugate k i := by
  rw [Matrix.adjugate_apply]
  rfl

theorem minorIdentities_holds : minorIdentities := by
  intro B K ι ν _ _ _ g y P hinj
  refine ⟨fun E E' j f => ?_, fun E E' j e => hinj ?_, fun E i j => hinj ?_, fun E E' => hinj ?_⟩
  · have hf : ∀ E i, P.field E i f = ∑ k, P.scaledCofactor E i k * P.deriv k f := fun E i => by
      rw [P.field_apply_eq_scaled_det, P.sum_cofactor_mul_eq_scaled_det]
    simpa only [hf] using minor_mul_deflated_sum P E E' j fun k => P.deriv k f
  · simpa only [map_mul, map_sum, P.sum_cofactor_coord_eq_minor] using
      minor_mul_deflated_sum P E E' j (P.coordinates2 e)
  · split_ifs with h
    · rw [h, Function.update_eq_self]
    · rw [map_zero, P.rootSpec]
      refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
      ext k
      simp [Function.update_of_ne h, Function.update_self]
  · rcases g with _ | n
    · simp [Subsingleton.elim E E']
    set A := Matrix.of fun i j => P.coordinates2 (E i) j
    set A' := Matrix.of fun i j => P.coordinates2 (E' i) j
    have hM : (algebraMap B K).mapMatrix (Matrix.of fun b i => P.minor (Function.update E' b (E i)))
        = (P.volume • A'.adjugate.transpose) * A.transpose := by
      ext b i
      simp [Matrix.mul_apply, ← P.sum_cofactor_coord_eq_minor, deflatedFiber_eq_adjugate, A, A',
        mul_assoc]
    simp only [map_mul, map_pow, RingHom.map_det, hM, Matrix.det_mul, Matrix.det_smul,
      Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, P.rootSpec]
    simp only [A, A', Nat.add_sub_cancel]
    ring

end ArithmeticCore.AbelianHeights2.LogChartPatching
