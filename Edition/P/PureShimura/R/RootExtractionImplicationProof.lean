/- Reading edition
Combines separability inputs, uniform polynomial root extraction and torsion exponent
bounds to prove that compatible root extraction holds, establishing the root extraction
implication.
-/

import P.PureShimura.P.PolynomialPowerTorsionReduction
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.A.ArithmeticReductionStepStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Polynomial Datum2
open Transfer4 (RulePiece queryKey Eqv logT coordWeight)
theorem root_extraction_implication_holds2 : rootExtractionImplication := by
  intro hTranslation hExistsConst hExtraLemma D r₀ hr0
  obtain ⟨uniformConst, hConstPos, hA⟩ := hExistsConst D.n
  choose primeConst b_le_T2 hPrimeConstantSpec hCLogT using fun q : Nat.Primes => (hExtraLemma D.n q.1).ex
  have hBlockBound2 : ∀ q : ℕ, PureShimuraBounds2.Y.FieldInequalityAt ((PureShimuraBounds2.Y.Condition D.n).conj2 (PureShimuraBounds2.Y.Condition q)) (PureShimuraBounds2.Y.Condition (if h : q.Prime then primeConst ⟨q, h⟩ else 1)) (PureShimuraBounds2.Y.affineLineGrading 2) := fun q => by
    split_ifs with h
    exacts [b_le_T2 ⟨q, h⟩, inferInstance]
  let T := ∏ q ∈ Finset.range (r₀ + 1), (if h : q.Prime then primeConst ⟨q, h⟩ else 1)
  have hTPos : 0 < T := Finset.prod_pos fun q _ => by
    by_cases h : q.Prime
    · rw [dif_pos h]; exact hPrimeConstantSpec _
    · rw [dif_neg h]; exact one_pos
  have hFactorDvdT : ∀ q : Nat.Primes, q.1 ∣ r₀ → primeConst q ∣ T := fun q hq => by
    have := Finset.dvd_prod_of_mem (fun q => if h : q.Prime then primeConst ⟨q, h⟩ else 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hr0 hq)))
    rwa [dif_pos q.2] at this
  refine ⟨uniformConst * T, mul_pos hConstPos hTPos, fun p _ x 𝔱 δ' g f hf hAuxCond it _ _ hg => ?_⟩
  have e : ∀ a, realMatrix δ' *ᵥ countable_algebraicClosure_rat a = countable_algebraicClosure_rat (δ' *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ' a i).symm
  have fx : realMatrix δ' *ᵥ x = x := by
    have : Submodule.span ℝ (countable_algebraicClosure_rat '' (𝔱 : Set (Vec2 D.n ℚ))) ≤ LinearMap.eqLocus (realMatrix δ').mulVecLin LinearMap.id :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg countable_algebraicClosure_rat (it.2.2 a ha))))
    exact LinearMap.mem_eqLocus.1 (this hAuxCond.1.2.2)
  obtain ⟨-, sep, -, hP⟩ := hTranslation D x hAuxCond.1.1 δ' it.1.1 it.2.1 fx
  have hp : p.Prime := Fact.out
  have ev : ∀ q : {q : Nat.Primes // q.1 ≠ p},
      ((Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g) ^ f =
        δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) := fun q =>
    (map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g f).symm.trans
      (congrArg (fun m => m.map (· q)) hg)
  obtain ⟨P, hPe, hPSpec⟩ := hA δ' f p hf hp.pos sep it.2.1 fun l _ hl =>
    ⟨_, ev ⟨⟨l, Fact.out⟩, fun h => hl ⟨1, ((mul_one l).trans h).symm⟩⟩⟩
  have d1 : (aeval δ' P).det ≠ 0 := fun h => it.2.1 ((pow_eq_zero_iff hConstPos.ne').1
    (by rw [← det_pow, ← hPe, det_pow, h, zero_pow hf.ne']))
  obtain ⟨iso, fix⟩ := hP (P ^ T) (multiplicativeOnRoots_pow hPSpec T)
  rw [map_pow] at iso fix
  refine ⟨aeval δ' P ^ T, ⟨iso.2.2, ?_, fun a ha => fix a (it.2.2 a ha)⟩, ?_, fun q hq => ?_⟩
  · rw [det_pow]; exact pow_ne_zero _ d1
  · rw [← pow_mul, mul_comm T f, pow_mul, hPe, ← pow_mul]
  obtain ⟨G, hG, hGSpec⟩ : ∃ G : SquareMatrix D.n ℚ_[q.1.1], G ^ f = δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) ∧
      ∀ k, (g ^ k).map (· q) = G ^ k :=
    ⟨_, ev q, fun k => map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g k⟩
  have hB : (aeval δ' P).map (Rat.cast : ℚ → ℚ_[q.1.1]) = aeval (G ^ f) P := by
    rw [aeval_map_ratCast, ← hG]
  have hBf : aeval (G ^ f) P ^ f = (G ^ f) ^ uniformConst := by
    rw [← hB, hG]
    exact (pow_map_ratCast _ _).symm.trans ((congrArg (fun M => M.map (Rat.cast : ℚ → ℚ_[q.1.1])) hPe).trans (pow_map_ratCast _ _))
  have hd : IsUnit (aeval (G ^ f) P).det := isUnit_iff_ne_zero.2 fun h => d1 (by
    rw [← hB] at h
    exact (map_eq_zero (Rat.castHom ℚ_[q.1.1])).1 (((Rat.castHom ℚ_[q.1.1]).map_det _).trans h))
  show (aeval δ' P ^ T).map (Rat.cast : ℚ → ℚ_[q.1.1]) = (g ^ (uniformConst * T)).map (· q)
  rw [hGSpec, pow_map_ratCast, hB]
  exact aeval_pow_eq_pow G P f uniformConst T hBf hd fun ζ h => by
    obtain ⟨s, hs⟩ := hFactorDvdT q.1 hq
    rw [hs, pow_mul, hCLogT q.1 ζ f hf h, one_pow]
end PureShimura2.hasTranslationInvariantSize
