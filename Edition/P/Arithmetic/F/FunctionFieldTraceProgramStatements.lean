/- Reading edition
States the chain of propositions on Laurent expansions, derivation lifts, pole bounds,
trace proportionality, Kodaira–Spencer pairings, reduction to nodal curves and slope
growth, with implications linking them.
-/

import P.Arithmetic.A.AbstractTraceIdentityStatements
import P.Arithmetic.L.LocalVectorFieldTraceData

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped NNReal Classical

set_option linter.unusedVariables false

def LaurentExpansionAxioms : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (P : Place5 k F) (z : F), P.order3 z = 1 →
  (∀ i f g, P.laurentCoeff z i (f + g) = P.laurentCoeff z i f + P.laurentCoeff z i g) ∧
  (∀ i (c : k) f, P.laurentCoeff z i (c • f) = c * P.laurentCoeff z i f) ∧
  (∀ (i j : ℤ) f, P.laurentCoeff z i (z ^ j * f) = P.laurentCoeff z (i - j) f) ∧
  (∀ i c, P.laurentCoeff z i (algebraMap k F c) = if i = 0 then c else 0) ∧
  (∀ i f, P.OrderAtLeast3 i f ↔ ∀ l < i, P.laurentCoeff z l f = 0) ∧
  (∀ i f, P.laurentCoeff z i (X.D f / X.D z) = ((i + 1 : ℤ) : k) * P.laurentCoeff z (i + 1) f) ∧
  (∀ f, P.OrderAtLeast3 0 f → P.val f = P.laurentCoeff z 0 f) ∧
  (∀ i j f g, P.OrderAtLeast3 i f → P.OrderAtLeast3 j g → P.laurentCoeff z (i + j) (f * g) = P.laurentCoeff z i f * P.laurentCoeff z j g) ∧
  (∀ (n i : ℤ) q, P.OrderAtLeast3 (i - n * X.K P) q ↔ P.OrderAtLeast3 i (q / X.D z ^ n)) ∧
  ∀ f, X.residue4 P f = P.laurentCoeff z (-1) (f / X.D z)

def DerivationLiftAxioms : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X =>
  (∀ (d : Derivation ℤ k k) (f : F), ∃! a : Derivation ℤ F F, ExtendsDerivation d a ∧ a X.x = f) ∧
  (∀ f, ExtendsDerivation (0 : Derivation ℤ k k) (scaledDerivation2 X f) ∧ ∀ h, scaledDerivation2 X f h = f * X.D h) ∧
  (∀ n f g q, weightedLieDerivative X n (scaledDerivation2 X f) (weightedLieDerivative X n (scaledDerivation2 X g) q) - weightedLieDerivative X n (scaledDerivation2 X g) (weightedLieDerivative X n (scaledDerivation2 X f) q) =
    weightedLieDerivative X n (scaledDerivation2 X (f * X.D g - g * X.D f)) q) ∧
  ∀ (d : Derivation ℤ k k) a, ExtendsDerivation d a → (∀ a', ExtendsDerivation d a' → a' = a + scaledDerivation2 X (a' X.x - a X.x)) ∧
    ∀ (n : ℤ) z q, X.D z ≠ 0 →
      weightedLieDerivative X n a q / X.D z ^ n = a (q / X.D z ^ n) + n * (X.D (a z) / X.D z) * (q / X.D z ^ n)

def DerivationPoleBounds : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), ExtendsDerivation d a →
  (∃ D N, DerivationLocalBound a D (fun P : Place5 k F => P.uniformizer5) N) ∧ ∀ (P : Place5 k F) z, P.order3 z = 1 →
    (∀ N : ℕ, P.OrderAtLeast3 (1 - N) (a z) → ∀ i h, P.OrderAtLeast3 i h → P.OrderAtLeast3 (i - N) (a h) ∧ ∀ n, P.OrderAtLeast3 (i - N) (weightedLieDerivative X n a h)) ∧
    (P.OrderAtLeast3 0 (a z) → ∀ h, (P.OrderAtLeast3 0 h → P.OrderAtLeast3 0 (a h)) ∧
      ∀ n, P.OrderAtLeast3 (-(n * X.K P)) h → P.OrderAtLeast3 (-(n * X.K P)) (weightedLieDerivative X n a h)) ∧
    (∀ z', P.order3 z' = 1 → P.OrderAtLeast3 (X.K P) (a z' / X.D z' - a z / X.D z)) ∧
    ∀ n j l : ℤ, differentialCoeff X n z P j (weightedLieDerivative X n a (z ^ l * X.D z ^ n)) =
      P.laurentCoeff z (j - l + 1) (a z) * ((l + n * (j - l + 1) : ℤ) : k)

def LaurentFrameRealization : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (n : ℤ) (z : Place5 k F → F),
  (∀ P : Place5 k F, P.order3 (z P) = 1) → ∃ Y : Scheme2 k F (Place5 k F), (∀ P i q, Y.c P i q = differentialCoeff X n (z P) P i q) ∧
    (∀ P i q, Y.G P i q ↔ P.OrderAtLeast3 (i - n * X.K P) q) ∧
    (∀ (Q : Place5 k F) (v : Place5 k F × ℕ →₀ k), ∃ q, ∀ y : Place5 k F × ℕ, y.1 ≠ Q → Y.coordinateForm q y = v y) ∧
    ∀ f, ∃ T : End k F, (∀ q, T q = weightedLieDerivative X n (scaledDerivation2 X f) q) ∧ Y.LocalCompatibility n T fun P i => P.laurentCoeff (z P) i (f * X.D (z P))

def VectorFieldTraceProportional : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ f (D : Finset (Place5 k F)) z N, D.Nonempty →
  DerivationLocalBound (scaledDerivation2 X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, IsBasisOf k q (X.R n 0) →
    HasWitness X n (scaledDerivation2 X f) D z N q τ → τ = (mumfordCoeff n : k) * σ

def DualBasisAndTraceExist : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ n : ℤ,
  (2 ≤ genus2 k F → 2 ≤ n → ∀ (P : Place5 k F) z, P.order3 z = 1 → ∃ e, IsPrincipalPartFamily X n P z e) ∧
  ∀ (d : Derivation ℤ k k) a (D : Finset (Place5 k F)) z N (e : Place5 k F → ℕ → F) (r : ℕ) (q : Fin r → F),
    ExtendsDerivation d a → DerivationLocalBound a D z N → (∀ P ∈ D, IsPrincipalPartFamily X n P (z P) (e P)) → Submodule.span k (Set.range q) = X.R n 0 →
      ∃ τ, IsLocalTraceValue X n a D z N e q τ

def PoleDataExtension : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (Place5 k F)) z z'
  (N N' : ℕ), ExtendsDerivation d a → DerivationLocalBound a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.order3 (z' P) = 1) →
    DerivationLocalBound a D' z' N' ∧ ∀ n (e e' : Place5 k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', IsPrincipalPartFamily X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → IsLocalTraceValue X n a D z N e q τ →
        IsLocalTraceValue X n a D' z' N' e' q τ

def FrameHeightBounds : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (Place5 k F)) z z' N N', ExtendsDerivation d a → ExtendsDerivation (u • d) a' → DerivationLocalBound a D z N → DerivationLocalBound a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', IsBasisOf k q (X.R n 0) →
      HasWitness X n a D z N q τ → HasWitness X n a' D' z' N' q τ' → τ' = u * τ + (mumfordCoeff n : k) * σ

def TauChangeOfBasis : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (Place5 k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, ExtendsDerivation d a → (∀ P ∈ D, P.order3 (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → HasWitness X n a D z N q τ →
      HasWitness X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

def KodairaSpencerResidueFormula : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (Place5 k F)) z N,
  ExtendsDerivation d a → DerivationLocalBound a D z N → ∀ q ∈ X.R 2 0, derivationResidueSum X a q = ∑ P ∈ D, P.laurentCoeff (z P) (-1) (q / X.D (z P) ^ 2 * a (z P))

def KodairaSpencerLinear : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X =>
  ∃ θ : Derivation ℤ k k →ₗ[k] X.R 2 0 →ₗ[k] k, ∀ d a, ExtendsDerivation d a → ∀ q : X.R 2 0, derivationResidueSum X a q = θ d q

def ResidueRealizesPairing : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (y : Place5 k F) (c : k),
  ExtendsDerivation d a → (∀ q ∈ X.R 2 0, derivationResidueSum X a q = c * differentialCoeff X 2 y.uniformizer5 y 0 q) → ∃ a', ExtendsDerivation d a' ∧
    y.OrderAtLeast3 0 (a' y.uniformizer5 - c • y.uniformizer5⁻¹) ∧ ∀ P : Place5 k F, P ≠ y → P.OrderAtLeast3 0 (a' P.uniformizer5)

def KodairaSpencerTransport : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (j : SemilinearFieldIso k F F) (d d' : Derivation ℤ k k) a,
  (∀ c, d' (j.τ c) = j.τ (d c)) → ExtendsDerivation d a → ∃ a', ExtendsDerivation d' a' ∧ ∀ q ∈ X.R 2 0,
    j.σ q * X.D (j.σ X.x) ^ 2 ∈ X.R 2 0 → derivationResidueSum X a' (j.σ q * X.D (j.σ X.x) ^ 2) = j.τ (derivationResidueSum X a q)

def ProductLaurentFrameRealization : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (n : ℤ) (z : ∀ β : S.ComponentPlace, S.K β.1),
  (∀ β : S.ComponentPlace, β.2.order3 (z β) = 1) → ∃ Y : Scheme2 L (∀ i, S.K i) S.ComponentPlace, (∀ β i q, Y.c β i q = reducedPolarCoeff S n z β i q) ∧
    (∀ β i q, Y.G β i q ↔ β.2.OrderAtLeast3 (i - n * (S.X β.1).K β.2) (q β.1)) ∧
    (∀ (Q : ∀ i, Place5 L (S.K i)) (v : S.ComponentPlace × ℕ →₀ L), ∃ q, ∀ y : S.ComponentPlace × ℕ, y.1.2 ≠ Q y.1.1 → Y.coordinateForm q y = v y) ∧
    ∀ f, ∃ T : End L (∀ i, S.K i), (∀ q, T q = reducedLieAction S n f q) ∧
      Y.LocalCompatibility n T fun β i => β.2.laurentCoeff (z β) i (f β.1 * (S.X β.1).D (z β))

def ReducedGlobalDataExists : Prop := ∀ (L ι : Type) [Field L] (S : NodalConfiguration L) (n : ℤ) z (Y : Scheme2 L (∀ i, S.K i) S.ComponentPlace) (π : ι → S.ComponentPlace)
  (D : Finset ι) (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i), 1 ≤ n →
  (∀ β i f, Y.c β i f = reducedPolarCoeff S n z β i f) → (∀ β i f, Y.G β i f ↔ β.2.OrderAtLeast3 (i - n * (S.X β.1).K β.2) (f β.1)) →
  (∀ (Q : ∀ i, Place5 L (S.K i)) (v : S.ComponentPlace × ℕ →₀ L), ∃ f, ∀ y : S.ComponentPlace × ℕ, y.1.2 ≠ Q y.1.1 → Y.coordinateForm f y = v y) →
  IsSeparatingComponentCover S π D → (∀ x ∈ D, IsReducedDualBasis S n (π x) z (e x)) → IsBasisOf L q (S.gluedDifferentials n 0) → ∃ Γ, Y.FiniteWitnessCondition n S.nodeSupport2 Γ π D e q

def ReducedTraceFormula : Prop := ∀ (L ι : Type) [Field L] (S : NodalConfiguration L) f (π : ι → S.ComponentPlace) (D : Finset ι) z N, IsSeparatingComponentCover S π D →
  ReducedPoleConditions S f π D z N → ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
    IsBasisOf L q (S.gluedDifferentials n 0) → (∀ x ∈ D, IsReducedDualBasis S n (π x) z (e x)) → IsReducedTraceValue S n f π D z N e q τ →
      2 * τ = (mumfordCoeff n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.nodeSupport2, linearParameterCoeff S f z β

def ResidueAndSpecializationProperties : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ c, b c ≤ 1 ↔ ∃ l : L, LocalCondition2 b c l) ∧ (∀ c (l l' : L), LocalCondition2 b c l → LocalCondition2 b c l' → l = l') ∧
  (∀ c c' (l l' : L), LocalCondition2 b c l → LocalCondition2 b c' l' → LocalCondition2 b (c + c') (l + l') ∧ LocalCondition2 b (c * c') (l * l')) ∧
  (∀ i c (l : L) f, LocalCondition2 b c l → M.v i f ≤ 1 → M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f) ∧
  (∀ i f g (n : ℤ), M.v i f ≤ 1 → M.v i g = 1 → M.red i (f * g ^ n) = M.red i f * M.red i g ^ n) ∧
  (∀ i (κ : Type) (s : Finset κ) (f : κ → F), (∀ x ∈ s, M.v i (f x) ≤ 1) →
    M.v i (∑ x ∈ s, f x) ≤ 1 ∧ M.red i (∑ x ∈ s, f x) = ∑ x ∈ s, M.red i (f x)) ∧
  (∀ (β : S.ComponentPlace) (n : ℤ) q, M.v β.1 (q / X.D (M.par β) ^ n) = M.differentialNorm X n β.1 q ∧ (M.differentialNorm X n β.1 q ≤ 1 →
    M.red β.1 (q / X.D (M.par β) ^ n) = M.reduceQuotientByDerivPow X n q β.1 / (S.X β.1).D (reducedParameter M β) ^ n)) ∧
  (∀ E E', M.push (E + E') = M.push E + M.push E') ∧
  (∀ x j, M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j)) ∧
  ∀ D₀ : Finset (Place5 Ω F), ∃ D, IsSeparatingComponentCover S M.sp D ∧ Disjoint D₀ D

def ReductionOfLocalExpansion : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.nodeSupport2 →
  x.order3 (centeredParameter2 M x) = 1 ∧ X.D (centeredParameter2 M x) = X.D (M.par (M.sp x)) ∧ M.v (M.sp x).1 (centeredParameter2 M x) = 1 ∧
  M.red (M.sp x).1 (centeredParameter2 M x) = reducedParameter M (M.sp x) ∧
  (∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.OrderAtLeast3 0 h) →
    ∀ i, LocalCondition2 b (x.laurentCoeff (centeredParameter2 M x) i h) ((M.sp x).2.laurentCoeff (reducedParameter M (M.sp x)) i (M.red (M.sp x).1 h))) ∧
  ∀ (n : ℤ) q, M.differentialNorm X n (M.sp x).1 q ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.OrderAtLeast3 (-(n * X.K y)) q) →
    ∀ i, LocalCondition2 b (differentialCoeff X n (centeredParameter2 M x) x i q) (reducedPolarCoeff S n (reducedParameter M) (M.sp x) i (M.reduceQuotientByDerivPow X n q))

def DerivationReductionCompatibility : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) a i, IsLogBounded b d →
  Flat L b d → ExtendsDerivation d a → M.v i (a (M.z i)) ≤ 1 →
    (∀ h, M.v i h ≤ 1 → M.red i (a h) = reducedVectorCoeff M a i * (S.X i).D (M.red i h)) ∧
    ∀ n q, M.differentialNorm X n i q ≤ 1 → M.differentialNorm X n i (weightedLieDerivative X n a q) ≤ 1 ∧
      M.reduceQuotientByDerivPow X n (weightedLieDerivative X n a q) i = reducedLieAction S n (reducedVectorCoeff M a) (M.reduceQuotientByDerivPow X n q) i

def IntegralReductionCompat : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ReducedPoleConditions S (reducedVectorCoeff M a) M.sp D (reducedParameter M) N ∧
  (∀ x ∈ D, LocalCondition2 b (x.laurentCoeff (centeredParameter2 M x) 1 (a (centeredParameter2 M x))) (linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) (M.sp x))) ∧
  ∀ β ∈ S.nodeSupport2, ∀ c, IsNodeSmoothing M β c →
    LocalCondition2 b (d c / c) (linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) β + linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) (S.other4 β))

def ExistsBestWeightedApproximation : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ (W : Submodule Ω F) (h s : S.ι → F),
  Module.Finite Ω W → ∃ w₀ ∈ W, ∀ w ∈ W,
    (Finset.univ.sup fun i => M.v i (h i - w₀ * s i)) ≤ Finset.univ.sup fun i => M.v i (h i - w * s i)

def ReducedVectorFieldLift : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ D, IsSeparatingComponentCover S M.sp D → ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∀ f, ReducedPoleConditions S f M.sp D (reducedParameter M) N → (∀ β ∈ S.nodeSupport2, linearParameterCoeff S f (reducedParameter M) β + linearParameterCoeff S f (reducedParameter M) (S.other4 β) = 0) →
    ∃ w, DerivationLocalBound (scaledDerivation2 X w) D (centeredParameter2 M) N ∧ (∀ i, M.v i (scaledDerivation2 X w (M.z i)) ≤ 1) ∧ reducedVectorCoeff M (scaledDerivation2 X w) = f

def ExistsIntegralLift : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ d D, IsLogBounded b d → IsSeparatingComponentCover S M.sp D →
  ∃ a N, Integral M b d a D N

def ReducedDualBasisLift : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ n ≥ (2 : ℤ), ∀ x, M.sp x ∉ S.nodeSupport2 →
  ∃ e, IsPrincipalPartFamily X n x (centeredParameter2 M x) e ∧ (∀ j i, M.differentialNorm X n i (e j) ≤ 1) ∧
    IsReducedDualBasis S n (M.sp x) (reducedParameter M) fun j => M.reduceQuotientByDerivPow X n (e j)

def OrthonormalBasisReduces : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R n 0 → IsOrthonormal2 b (gaussSupNorm X n b) q → IsBasisOf L (fun j => M.reduceQuotientByDerivPow X n (q j)) (S.gluedDifferentials n 0)

def TraceReducesModuloValuation : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : Place5 Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    IsOrthonormal2 b (gaussSupNorm X n b) q → (∀ x ∈ D, IsPrincipalPartFamily X n x (centeredParameter2 M x) (e x) ∧ ∀ j i, M.differentialNorm X n i (e x j) ≤ 1) →
    IsLocalTraceValue X n a D (centeredParameter2 M) N e q τ → ∃ l, LocalCondition2 b τ l ∧
      IsReducedTraceValue S n (reducedVectorCoeff M a) M.sp D (reducedParameter M) N (fun x j => M.reduceQuotientByDerivPow X n (e x j)) (fun j => M.reduceQuotientByDerivPow X n (q j)) l

def ReducedTraceFormulaLift : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ d (D₀ : Finset (Place5 Ω F))
  (ρ : S.ComponentPlace → L), IsLogBounded b d → Flat L b d → (∀ β ∈ S.nodeSupport2, ∃ c, IsNodeSmoothing M β c ∧ LocalCondition2 b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (Place5 Ω F)) (N : ℕ) (σ : L), ExtendsDerivation d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      DerivationLocalBound a D (centeredParameter2 M) N ∧ ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        IsOrthonormal2 b (gaussSupNorm X n b) q → ∃ τ, HasWitness X n a D (centeredParameter2 M) N q τ ∧
          LocalCondition2 b (4 * τ) ((mumfordCoeff n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.nodeSupport2, ρ β)

def KodairaSpencerNormBound : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a, IsLogBounded b d → ExtendsDerivation d a → ∀ q ∈ X.R 2 0,
  b (derivationResidueSum X a q) ≤ gaussSupNorm X 2 b q ∧ (Flat L b d → S.nodeSupport2 = ∅ → gaussSupNorm X 2 b q ≤ 1 → b (derivationResidueSum X a q) < 1)

def InvariantOrthonormalBasis : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ b, C.Good b → ∃ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = C.X.R 2 0 ∧ IsOrthonormal2 b.1 (C.ν 2 b) q ∧ ∀ γ i, C.ρ γ (q i) = q i

def SlopeApproxUniqueGrowth : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (τ : Ω) (φ : NormalizedPlace L t → ℚ), (∀ b, IsSlopeApprox b τ (φ b)) →
    (∀ (b : NormalizedPlace L t) ρ, IsSlopeApprox b τ ρ → ρ = φ b) ∧ IsAdmissiblePlaceFunction (fun b => (φ b : ℝ)) ∧ mean2 (fun b => (φ b : ℝ)) = 0

def ExistsScaledLogDerivation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ b : NormalizedPlace L t, ∃ u : Ω, IsLogBounded b.1 (u • d) ∧
    (∀ c, c ≠ 0 → ∃ ρ : ℚ, size2 (b.1 c) = ρ ∧ b.1 (u * d c / c - ρ) < 1) ∧
    ∀ τ (ρ : ℚ), b.1 (u * τ - ρ) < 1 → IsSlopeApprox b τ ρ

def Reduction2 : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (2 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), IsBasisOf Ω e (C.X.R n 0) → IsBasisOf Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : NormalizedPlace L t) (S : NodalConfiguration L)
    (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M → S.IsStableDegreeData → ∃ ρ : ℚ, IsSlopeApprox b τ ρ ∧
      (ρ : ℝ) = 13 * size2 (determinantNorm Ω (C.ν n b) e) - mumfordCoeff n * size2 (determinantNorm Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - mumfordCoeff n) * M.total_layout_size_le

def LaurentExpansionStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms
def DerivationLiftStep : Prop := FunctionFieldInputs → DerivationLiftAxioms
def PoleBoundsStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → DerivationPoleBounds
def FrameRealizationStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → DerivationPoleBounds → LaurentFrameRealization
def TraceProportionalStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → LocalFormula → LaurentFrameRealization → VectorFieldTraceProportional
def DualBasisStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationPoleBounds → DualBasisAndTraceExist
def PoleDataExtensionOfInputs : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationPoleBounds → PoleDataExtension
def FrameHeightStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → PoleDataExtension → VectorFieldTraceProportional → FrameHeightBounds
def TauChangeOfBasisOfInputs : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DetLogDerivTrace → TauChangeOfBasis
def ResidueFormulaStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationPoleBounds → KodairaSpencerResidueFormula
def PairingLinearStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → DerivationPoleBounds → KodairaSpencerResidueFormula → KodairaSpencerLinear
def ResidueRealizationStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → DerivationPoleBounds → KodairaSpencerResidueFormula → ResidueRealizesPairing
def TransportStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationPoleBounds → KodairaSpencerResidueFormula → KodairaSpencerTransport
def KodairaSpencerAssembly : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → KodairaSpencerResidueFormula → KodairaSpencerLinear → ResidueRealizesPairing → KodairaSpencerTransport → DerivationLiftProperty
def ProductRealizationStep : Prop := LaurentFrameRealization → ProductLaurentFrameRealization
def GlobalDataStep : Prop := FunctionFieldInputs → ModelProperties → ReducedGlobalDataExists
def ReducedTraceStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → LocalFormula → ProductLaurentFrameRealization → ReducedGlobalDataExists → ReducedTraceFormula
def ReductionCompatStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → ModelProperties → Approximation3 → ResidueAndSpecializationProperties
def LocalExpansionReductionStep : Prop := FunctionFieldInputs → ModelProperties → Approximation3 → LaurentExpansionAxioms → ResidueAndSpecializationProperties → ReductionOfLocalExpansion
def ReductionCompatibilityOfInputs : Prop := FunctionFieldInputs → ModelProperties → Approximation3 → DerivationLiftAxioms → ResidueAndSpecializationProperties → DerivationReductionCompatibility
def IntegralReductionStep : Prop := FunctionFieldInputs → ModelProperties → LaurentExpansionAxioms → DerivationPoleBounds → ResidueAndSpecializationProperties → ReductionOfLocalExpansion → DerivationReductionCompatibility → IntegralReductionCompat
def BestApproximationOfValuationFacts : Prop := NormMeanDegreeAxioms → ExistsBestWeightedApproximation
def VectorFieldLiftStep : Prop := FunctionFieldInputs → ModelProperties → Approximation3 → SplitSectionDimension → LaurentExpansionAxioms → DerivationLiftAxioms → DerivationPoleBounds → ResidueAndSpecializationProperties →
  ReductionOfLocalExpansion → ReducedVectorFieldLift
def IntegralLiftStep : Prop := FunctionFieldInputs → LaurentExpansionAxioms → DerivationLiftAxioms → DerivationPoleBounds → ResidueAndSpecializationProperties → ReductionOfLocalExpansion → IntegralReductionCompat → ExistsBestWeightedApproximation → ReducedVectorFieldLift →
  ExistsIntegralLift
def DualBasisLiftStep : Prop := FunctionFieldInputs → ModelProperties → Approximation3 → SplitSectionDimension → LaurentExpansionAxioms → ResidueAndSpecializationProperties → ReductionOfLocalExpansion → ReducedDualBasisLift
def BasisReductionStep : Prop := ModelProperties → Approximation3 → ResidueAndSpecializationProperties → OrthonormalBasisReduces
def TraceReductionStep : Prop := FunctionFieldInputs → Approximation3 → LaurentExpansionAxioms → DerivationPoleBounds → ResidueAndSpecializationProperties → ReductionOfLocalExpansion → DerivationReductionCompatibility → IntegralReductionCompat → TraceReducesModuloValuation
def ReducedTraceLiftStep : Prop := DualBasisAndTraceExist → ReducedTraceFormula → ResidueAndSpecializationProperties → IntegralReductionCompat → ExistsIntegralLift → ReducedDualBasisLift → OrthonormalBasisReduces → TraceReducesModuloValuation →
  ReducedTraceFormulaLift
def NormBoundStep : Prop := FunctionFieldInputs → ModelProperties → Approximation3 → LaurentExpansionAxioms → DerivationPoleBounds → KodairaSpencerResidueFormula → KodairaSpencerLinear → ResidueAndSpecializationProperties → ReductionOfLocalExpansion →
  DerivationReductionCompatibility → IntegralReductionCompat → ExistsIntegralLift → KodairaSpencerNormBound
def InvariantBasisStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → ModelProperties → Approximation3 → MainResults → InvariantOrthonormalBasis
def LogDerivModStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → DerivationValuationProperty
def LocalConcentrationOfInputs : Prop := NormMeanDegreeAxioms → ImportedModelsCofinite → DerivationLiftProperty → DerivationValuationProperty → KodairaSpencerNormBound → InvariantOrthonormalBasis → DerivationNormBound
def SlopeUniquenessStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → SlopeApproxUniqueGrowth
def ScaledLogDerivationOfInputs : Prop := FunctionFieldInputs → DerivationValuationProperty → ExistsScaledLogDerivation
def ReductionOfStandardCharts : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → ModelProperties → MainResults → DerivationLiftAxioms → DerivationPoleBounds → DualBasisAndTraceExist → FrameHeightBounds →
  TauChangeOfBasis → ReducedTraceFormulaLift → ExistsScaledLogDerivation → Reduction2
def QuadraticGrowthStep : Prop := NormMeanDegreeAxioms → SplitModelsExist → MainResults → SlopeApproxUniqueGrowth → Reduction2 → DeltaQuadraticGrowth

end ArithmeticCore.ValuedFunctionFields.Conjugation
