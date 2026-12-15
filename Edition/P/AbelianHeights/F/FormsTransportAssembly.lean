/- Reading edition
Shows renamed polynomials are weighted homogeneous of degree zero for the auxiliary
weighting, and assembles the forms transport statement from its component lemmas.
-/

module
public import P.AbelianHeights.E.ExtensionReductionStatements
public import P.AbelianHeights.L.LiftedValuesIntegrality
public import P.AbelianHeights.E.EtaleDerivationExtension
public import P.AbelianHeights.H.HomogeneousDivisorAvoidsTail
public import P.AbelianHeights.H.HomogenizedNumeratorConstruction
public import P.AbelianHeights.W.WeightedHomogeneousNumerator

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
namespace extensionImpliesReduction
open MvPolynomial ArithmeticCore.V.Vojta

theorem rename_some_weighted_homogeneous_zero {ι k : Type} [Field k] (c : MvPolynomial ι k) :
    (rename (some : ι → Option ι) c).IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using isWeightedHomogeneous_C (fun o : Option ι => o.elim 1 fun _ => 0) a
  | add f g hf hg => simpa using hf.add hg
  | mul_X f i hf =>
    simpa using hf.mul (isWeightedHomogeneous_X k (fun o : Option ι => o.elim 1 fun _ => 0) (some i))

theorem elimination_of_auxiliary_conditions (hA : LiftedValuesIntegral) (hIndexJ : EtaleDerivationExtends) (hR : HomogeneousDivisorAvoidsTail)
    (hB : IntegralLiftHasNumerator) (hH : WeightedNumeratorExists) : extensionImpliesReduction := by
  intro hIJ hJK ι α β γ K _ _ _ _ s s' ρ b n w θ u v π ha hS p _ hp d m z i hz
  obtain ⟨c, hc0, hc⟩ := hS p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) d z hz
  refine ⟨c, hc0, fun j a => ?_⟩
  set G : MvPolynomial (Option ι) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) :=
    (rename some c * (X (some (v j)) * X (some (θ a))) ^ p * X (some (u i)) ^ b * X none ^ (p + b)) ^ m with hG
  have hGHomog : G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) ((p + b) * m) := by
    have hX : ∀ l : ι, (X (some l) : MvPolynomial (Option ι) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 0 := fun l => by
      simpa using isWeightedHomogeneous_X (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (fun o : Option ι => o.elim 1 fun _ => 0) (some l)
    have hT : (X none : MvPolynomial (Option ι) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 1 := by
      simpa using isWeightedHomogeneous_X (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (fun o : Option ι => o.elim 1 fun _ => 0) none
    have h := (((((rename_some_weighted_homogeneous_zero c).mul (((hX (v j)).mul (hX (θ a))).pow p)).mul
      ((hX (u i)).pow b)).mul (hT.pow (p + b))).pow m)
    convert h using 1
    simp [smul_eq_mul, mul_comm]
  obtain ⟨P, hP⟩ := hB hJK ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G fun S _ _ O t y f hf => by
    have := hA hIJ hIndexJ hR ι α β γ K s' ρ b n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) ha c hc S O t y f hf i j a
    simpa [G, aeval_rename, Function.comp_def] using pow_mem this m
  obtain ⟨P', hPDeg, hP'⟩ := hH ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G _ P hGHomog hP
  refine ⟨P', hPDeg, fun S _ _ t y D hD hF => ?_⟩
  dsimp only
  rw [hP' S t y D hD hF]
  simp [G, aeval_rename, Function.comp_def]

end extensionImpliesReduction

public theorem forms_transport : extensionImpliesReduction :=
  extensionImpliesReduction.elimination_of_auxiliary_conditions extensionImpliesReduction.lifted_values_integral extensionImpliesReduction.etale_derivation_extends
    extensionImpliesReduction.homogeneous_divisor_avoids_tail extensionImpliesReduction.integral_lift_has_numerator
    extensionImpliesReduction.weighted_numerator_exists

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
