/- Reading edition
Uses divisibility by Pʳ and the residue decomposition of X′ to construct approximants
jointly nondegenerate with the residuals, with coordinatewise disagreement at most τ/8.
-/

module

public import P.Zeta.R.ResidualSumNormalization
public import P.Zeta.L.LowDigitResidueCoupling
public import P.Zeta.R.ReductionCompatibility
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds.HeightLemmas2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_u_residual_pair {E : ZeroDensityData2 L} (F : E.DescentStepData) :
    Uniform2 fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => residualDigit F j ω) := by
  have h := F.X.nondegenerate_prefix_suffix F.S.r le_rfl
  let e : ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) ≃
      ((Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N j))) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => ((p.2.2, fun j => p.1 j - Local2.ModularCascade.castMod (F.S.N j) (p.2.2 j)), p.2.1)
      invFun := fun q => (fun j => q.1.2 j + Local2.ModularCascade.castMod (F.S.N j) (q.1.1 j), q.2, q.1.1)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨⟨a, b⟩, d⟩ := q
        simp }
  have h2 : Uniform2 (pair2 (fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => residualDigit F j ω))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    Locality.nondegenerate_comp_equiv h e
  exact Uniform2.toPaired h2

theorem prime_pow_dvd_frame_modulus {E : ZeroDensityData2 L} (F : E.DescentStepData) (j : ℕ) : E.P ^ F.r ∣ F.S.N j := by
  rw [← F.hPEq8, ← F.r_eq]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _

theorem residue_x_prime_eq_residual_add_u {E : ZeroDensityData2 L} (F : E.DescentStepData) (j : Fin F.S.r) (ω : SampleDomain) :
    E.upper_companion F.r (F.X.X' j) ω = (fun c => (((residualDigit F j ω c).val : ℕ) : ZMod (E.P ^ F.r))) +
      E.upper_companion F.r (fun ω => F.X.U ω j) ω := by
  have d := prime_pow_dvd_frame_modulus F j
  funext c
  rw [Pi.add_apply, ReductionCompat2.reduction_apply_eq_nat_cast, ReductionCompat2.reduction_apply_eq_nat_cast, ReductionCompat2.nat_cast_val_eq_cast_hom d,
    ReductionCompat2.nat_cast_val_eq_cast_hom d]
  simp only [residualDigit, Local2.ModularCascade.castMod, Pi.sub_apply, map_sub, map_natCast, sub_add_cancel]

theorem exists_nondegenerate_residue_approx : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    ∃ Ê : Fin F.S.r → SampleDomain → ResidueVector E.w.D (E.P ^ F.r),
      Uniform2 (fun ω => ((fun j => Ê j ω), fun j : Fin F.S.r => residualDigit F j ω)) ∧
        ∀ j, prob (fun ω => Ê j ω ≠ E.upper_companion F.r (F.X.X' j) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := ZeroDensityData2.exists_family_low_digits_coupling (L := L)
  refine ⟨c, fun E hE F => ?_⟩
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.weightSum3
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.primeGe P hP
    linarith [(E.sc.bounded2 P hP).2]
  have hq : ∀ _ : Fin F.S.r, E.P ^ F.r * E.Υ ^ 2 ≤ F.S.sizeBound3 := by
    intro _
    have h1 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ hY
    have h0 : (0 : ℝ) ≤ (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by positivity
    have h2 := F.hFrameDetLower
    have h3 : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.sizeBound3 := by
      push_cast
      nlinarith
    exact_mod_cast h3
  obtain ⟨Û, hUHat, hpr⟩ := hc E hE (ι := Fin F.S.r) (Γ := (j : Fin F.S.r) → ResidueVector E.w.D (F.S.N j)) F.r
    (fun _ => F.S.sizeBound3) (fun j ω => F.X.U ω j) (fun ω j => residualDigit F j ω) (nondegenerate_u_residual_pair F) hq
  let κ : ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N j)) → Fin F.S.r → ResidueVector E.w.D (E.P ^ F.r) :=
    fun z j c => (((z j c).val : ℕ) : ZMod (E.P ^ F.r))
  refine ⟨fun j ω => Û j ω + κ (fun i => residualDigit F i ω) j, ?_, fun j => ?_⟩
  · exact Uniform2.pair_add_function_of_snd hUHat κ
  · refine (FiniteProbability.prob_mono fun ω hω => ?_).trans ((hpr j).trans ?_)
    · intro h
      apply hω
      rw [residue_x_prime_eq_residual_add_u, ← h]
      exact add_comm _ _
    · linarith [E.sc.tauPos]

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds.HeightLemmas2

end
