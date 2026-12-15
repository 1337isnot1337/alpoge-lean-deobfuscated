/- Reading edition
Shows root-multiplicative polynomials stay so under powers, that polynomial evaluation
commutes with casting and powers, and that a power identity for matrix polynomials yields
the torsion rigidity reduction.
-/

import Mathlib
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Polynomial Datum2
open Transfer4 (RulePiece queryKey Eqv logT coordWeight)

theorem multiplicativeOnRoots_pow {R : Set ℂ} {P : ℚ[X]} (h : IsMultiplicativeOnRoots R P) (T : ℕ) : IsMultiplicativeOnRoots R (P ^ T) := fun a m =>
  ⟨by rw [map_pow]; exact pow_ne_zero _ (h a m).1, fun b hb hbCond => by
    rw [map_pow, map_pow, map_pow, (h a m).2 b hb hbCond, mul_pow]⟩

theorem commute_aeval2 {A : Type} [Ring A] [Algebra ℚ A] {a y : A} (h : Commute a y) (P : ℚ[X]) :
    Commute a (aeval y P) := by
  refine Polynomial.induction_on P (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c _ => ?_)
  · rw [aeval_C]; exact (Algebra.commutes c a).symm
  · rw [map_add]; exact hP.add_right hQ
  · rw [map_mul, map_pow, aeval_C, aeval_X]; exact (show Commute a (algebraMap ℚ A c) from (Algebra.commutes c a).symm).mul_right (h.pow_right _)

theorem aeval_map_ratCast {m : ℕ} {F : Type} [Field F] [Algebra ℚ F] (M : SquareMatrix m ℚ) (P : ℚ[X]) :
    (aeval M P).map (Rat.cast : ℚ → F) = aeval (M.map (Rat.cast : ℚ → F)) P := by
  have h : ∀ N : SquareMatrix m ℚ, N.map (Rat.cast : ℚ → F) = (Algebra.ofId ℚ F).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ F) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem pow_map_ratCast {m : ℕ} {F : Type} [Field F] [CharZero F] (M : SquareMatrix m ℚ) (k : ℕ) :
    (M ^ k).map (Rat.cast : ℚ → F) = (M.map (Rat.cast : ℚ → F)) ^ k := map_pow (Rat.castHom F).mapMatrix M k

theorem aeval_pow_eq_pow {m : ℕ} {F : Type} [Field F] [Algebra ℚ F] (G : SquareMatrix m F) (P : ℚ[X]) (f exponent22 T : ℕ)
    (hB : aeval (G ^ f) P ^ f = (G ^ f) ^ exponent22) (hd : IsUnit (aeval (G ^ f) P).det)
    (hT : ∀ ζ : SquareMatrix m F, ζ ^ f = 1 → ζ ^ T = 1) : aeval (G ^ f) P ^ T = G ^ (exponent22 * T) := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hd
  have c1 : Commute (G ^ exponent22) (u : SquareMatrix m F) := by
    rw [hu]; exact (commute_aeval2 ((Commute.refl G).pow_right f) P).pow_left exponent22
  have c2 := c1.units_inv_right
  have inv : ∀ k : ℕ, (u : SquareMatrix m F) ^ k * (↑u⁻¹ : SquareMatrix m F) ^ k = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
  have inv' : ∀ k : ℕ, (↑u⁻¹ : SquareMatrix m F) ^ k * (u : SquareMatrix m F) ^ k = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
  have z := hT (G ^ exponent22 * ↑u⁻¹) (by rw [c2.mul_pow, ← pow_mul, mul_comm exponent22 f, pow_mul, ← hB, ← hu, inv])
  rw [c2.mul_pow] at z
  rw [← hu, pow_mul]
  calc (u : SquareMatrix m F) ^ T = 1 * (u : SquareMatrix m F) ^ T := (one_mul _).symm
    _ = (G ^ exponent22) ^ T * (↑u⁻¹ : SquareMatrix m F) ^ T * (u : SquareMatrix m F) ^ T := by rw [z]
    _ = (G ^ exponent22) ^ T := by rw [mul_assoc, inv', mul_one]

theorem torsion_rigidity_reduction_holds : TorsionRigidityReduction := by
  intro hTranslation hExistsConst hExtraLemma D r₀ hr0
  obtain ⟨exponent22, hConstPos, hA⟩ := hExistsConst D.n
  have hT : ∀ q : Nat.Primes, ∃ c, 0 < c ∧ ∀ (ζ : SquareMatrix D.n ℚ_[q.1]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 :=
    fun q => hExtraLemma D.n q.1
  choose primeConst hPrimeConstantSpec hCLogT using hT
  let T := ∏ q ∈ Finset.range (r₀ + 1), (if h : q.Prime then primeConst ⟨q, h⟩ else 1)
  have hTPos : 0 < T := Finset.prod_pos fun q _ => by
    by_cases h : q.Prime
    · rw [dif_pos h]; exact hPrimeConstantSpec _
    · rw [dif_neg h]; exact one_pos
  have hFactorDvdT : ∀ q : Nat.Primes, q.1 ∣ r₀ → primeConst q ∣ T := fun q hq => by
    have := Finset.dvd_prod_of_mem (fun q => if h : q.Prime then primeConst ⟨q, h⟩ else 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hr0 hq)))
    rwa [dif_pos q.2] at this
  refine ⟨exponent22 * T, mul_pos hConstPos hTPos, fun p _ x 𝔱 δ' g f hf hAuxCond it _ _ hg => ?_⟩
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
  have hBf : aeval (G ^ f) P ^ f = (G ^ f) ^ exponent22 := by
    rw [← hB, hG]
    exact (pow_map_ratCast _ _).symm.trans ((congrArg (fun M => M.map (Rat.cast : ℚ → ℚ_[q.1.1])) hPe).trans (pow_map_ratCast _ _))
  have hd : IsUnit (aeval (G ^ f) P).det := isUnit_iff_ne_zero.2 fun h => d1 (by
    rw [← hB] at h
    exact (map_eq_zero (Rat.castHom ℚ_[q.1.1])).1 (((Rat.castHom ℚ_[q.1.1]).map_det _).trans h))
  show (aeval δ' P ^ T).map (Rat.cast : ℚ → ℚ_[q.1.1]) = (g ^ (exponent22 * T)).map (· q)
  rw [hGSpec, pow_map_ratCast, hB]
  exact aeval_pow_eq_pow G P f exponent22 T hBf hd fun ζ h => by
    obtain ⟨s, hs⟩ := hFactorDvdT q.1 hq
    rw [hs, pow_mul, hCLogT q.1 ζ f hf h, one_pow]

end PureShimura2.hasTranslationInvariantSize
