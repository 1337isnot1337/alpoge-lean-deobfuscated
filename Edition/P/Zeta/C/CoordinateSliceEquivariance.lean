/- Reading edition
Shows binomial coefficients below a prime are coprime to its powers, defines a shift
equivalence of index ranges, and proves coordinate slicing preserves uniformity and the
saturated evaluation is equivariant. The name nondegenerate_restrictCoordSlice states
nondegeneracy. The statement preserves Uniform2. The imported name hkLe4 is the saturated
evaluation function, not a bound.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.E.EvaluationEquivarianceFacts
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
import P.Auxiliary.U.UniformCoordinateCouplings
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.CoordinateSlicing
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

theorem choose_coprime_prime_pow {P a k : ℕ} (hP : P.Prime) (hk : k ≤ a) (ha : a < P) (n : ℕ) :
    Nat.Coprime (a.choose k) (P ^ n) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
  intro h
  have hfac : a.choose k ∣ a.factorial :=
    Dvd.intro (k.factorial * (a - k).factorial) (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk])
  have := (hP.dvd_factorial).1 (h.trans hfac)
  omega

def finAddEquivTail (m k : ℕ) : Fin (m + 1) ≃ {a : Fin (m + k + 1) // k ≤ (a : ℕ)} where
  toFun l := ⟨⟨(l : ℕ) + k, by have := l.isLt; omega⟩, by simp⟩
  invFun a := ⟨(a.1 : ℕ) - k, by have := a.1.isLt; omega⟩
  left_inv l := by ext; simp
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    have := a.2
    simp only
    omega

theorem nondegenerate_restrictCoordSlice {P : Nat.Primes} {n m k : ℕ} (hP : m + k < (P : ℕ))
    {E : SampleDomain → Unit × Fin (m + k + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) : Uniform2 (restrictCoordSlice k m E) := by
  have h1 := ConeApproximationAssembly.nondegenerate_unit_drop hE
  have h2 := nondegenerate_split_family (e := fun (a : Fin (m + k + 1)) ω => E ω ((), a)) h1 fun a => k ≤ (a : ℕ)
  have h3 := Locality.nondegenerate_fst_of_pair h2
  let u : Fin (m + 1) → (ZMod ((P : ℕ) ^ n))ˣ := fun l =>
    ZMod.unitOfCoprime (((l : ℕ) + k).choose k)
      (choose_coprime_prime_pow P.2 (by omega) (by have := l.isLt; omega) n)
  let e : ({a : Fin (m + k + 1) // k ≤ (a : ℕ)} → ZMod ((P : ℕ) ^ n)) ≃
      (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
    ((finAddEquivTail m k).symm.arrowCongr (Equiv.refl _)).trans
      ((Equiv.piCongrRight fun l : Fin (m + 1) => Units.mulLeft (u l)).trans
        ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl _)))
  have h4 := AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.nondegenerate_comp_equiv h3 e
  convert h4 using 1
  funext o α
  obtain ⟨⟨⟩, l⟩ := α
  have hl : (l : ℕ) + k ≤ m + k := by have := l.isLt; omega
  simp [restrictCoordSlice, IsSaturated2.sub2, hl, e, u, finAddEquivTail, Equiv.uniqueProd]

theorem saturatedEval_eqv {w : ZeroEstimates.Setup2} (n : ℕ) (ϖ : ℝ≥0) {r m k : ℕ} (hMKEq : m + k = r) (g : ExtendedGridPoint) {f : ℕ → ℕ}
    (hFLe : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : r < (P : ℕ)) :
    Eqv (fun E : SampleDomain → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => hkLe4 (w := w) n ϖ m k g f P (restrictCoordSlice k m E)) := by
  subst hMKEq
  intro γ E hE
  exact ConeApproximationAssembly.eqv_saturatedPrimeEval (w := w) n ϖ m k g hFLe P γ (restrictCoordSlice k m E) (nondegenerate_restrictCoordSlice hP hE)

end ZetaTheory.Full2.CoordinateSlicing
