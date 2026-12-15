/- Reading edition
Defines a computable squared prime threshold and combines the form-degree, off-diagonal
nonvanishing and weight-raising results to derive explicit prime bounds for cones with
monic integral relations.
-/

module
public import P.AbelianHeights.P.PrimeThresholdAssembly
public import P.AbelianHeights.C.ConeEnlargementAndPrimeThresholds
public import P.AbelianHeights.C.CechFlatnessRegularityThreshold
public import P.AbelianHeights.T.TrivialConeBoundsExamples
public import P.AbelianHeights.D.DetControlledMainAssembly
public import P.AbelianHeights.C.CommonNonvanishingLinearCombination
public import P.AbelianHeights.D.DegreeReductionProof
public import P.AbelianHeights.W.WeightZeroRootProof
public import P.AbelianHeights.P.PositiveWeightVanishingProof
public import P.AbelianHeights.F.FormDegreeReductionProof
public import P.AbelianHeights.O.OffDiagonalReductionProof
public import P.AbelianHeights.W.WeightRaisingProof
public import P.AbelianHeights.R.RootFiberFormsProof

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open MvPolynomial SlotRelation

def squaredThresholdFn (s p₁ b : ℕ) : ℕ → ℕ := fun _ => boundedConePrimeThreshold p₁ b s

theorem primrec_squaredThresholdFn :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ => squaredThresholdFn x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  primrec_squaredThreshold.comp ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))

theorem computable_squaredThresholdFn :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => squaredThresholdFn x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  primrec_squaredThresholdFn.to_comp

theorem integrality_bound_of_monic_relations {𝒞 : Cone} {s : ℕ} (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) : 𝒞.hasWeightZeroDegreeBound (s * s) := by
  choose q hq using hq
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.2⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem form_degree_bound_holds : formDegreeBoundStatement :=
  form_degree_reduction_proof degree_reduction_holds weight_zero_root_holds

theorem off_diagonal_nonvanishing_holds : offDiagonalNonvanishingStatement := off_diagonal_reduction_holds positive_weight_vanishing_holds

theorem weight_raise_statement_holds : weightRaiseStatement := weight_raise_holds exists_common_nonvanishing_combination

theorem prime_threshold_holds : regularFunctionsFromDegreeBound maxWithSum :=
  prime_threshold_suffices cone_uniform_bound_holds root_fiber_forms_holds form_degree_bound_holds off_diagonal_nonvanishing_holds
    weight_raise_statement_holds

theorem squared_threshold_holds : regularFunctionsFromConeBound boundedConePrimeThreshold :=
  squared_threshold_suffices prime_threshold_holds

theorem explicit_threshold_family_holds : regularFunctionsWeightIncrease maxWithSum :=
  explicit_threshold_assembly form_degree_bound_holds off_diagonal_nonvanishing_holds weight_raise_statement_holds

theorem explicit_bounds_of_monic_relations (𝒞 : Cone) (g e b p₁ s : ℕ) (hg : 0 < g)
    (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I)
    (hA : 𝒞.hasSeparableRootAtlases g e b p₁) : 𝒞.RegularFunctionsWithPrimeBound g e b (squaredThresholdFn s p₁ b) :=
  prime_threshold_holds 𝒞 g e b b p₁ (s * s) hg hA
    (integrality_bound_of_monic_relations hη hq) le_rfl (.inl rfl)

theorem explicit_bounds_at_frame_exponent {𝒞 : Cone} {g b b' p₁ c : ℕ} (hg : 0 < g)
    (hA : 𝒞.hasSeparableRootAtlases g (g * thetaFrameExponent g - 2) b p₁) (hc : 𝒞.hasWeightZeroDegreeBound c)
    (hb : b ≤ b') : 𝒞.RegularFunctionsWithPrimeBound g (g * thetaFrameExponent g - 2) b' fun _ => maxWithSum p₁ b' c :=
  prime_threshold_holds 𝒞 g _ b b' p₁ c hg hA hc hb
    (.inr (.inr (lt_mul_thetaFrameExponent_sub_two hg)))

theorem explicit_bounds_of_localized_cone {𝒞 : Cone} (E : 𝒞.Enlargement)
    {g b b' p₁ s N : ℕ} (hg : 0 < g) (hN : 0 < N)
    (hPowMemSpan2 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n)
    (hA : E.cone2.hasSeparableRootAtlases g (g * thetaFrameExponent g - 2) b p₁) (hs : 𝒞.HasComplexityAtMost s)
    (hb : b ≤ b') :
    𝒞.RegularFunctionsWithPrimeBound g (g * thetaFrameExponent g - 2) b' fun _ => boundedConePrimeThreshold (max p₁ N) b' s := by
  refine formsExist_mono_bound (fun _ => ?_) (descend_witt_bound_of_enlargement E hN hPowMemSpan2 hΔ
    (explicit_bounds_at_frame_exponent hg hA
      (weight_zero_bound_of_enlargement E (integralBound_of_isBounded hs)) hb))
  unfold boundedConePrimeThreshold maxWithSum
  omega

end ArithmeticCore.AbelianHeights2.WittVectors2
