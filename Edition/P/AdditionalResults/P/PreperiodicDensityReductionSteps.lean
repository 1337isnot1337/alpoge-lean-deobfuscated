/- Reading edition
States the hypotheses of an arithmetic uniformization approach, including going-down for
primes, cone closures, coset covering by torsion and fiberwise density, and assembles them
to deduce a local regularity height statement.
-/

import P.AdditionalResults.D.DynamicalCorrespondenceReductions

set_option autoImplicit false
noncomputable section
namespace Bound2.FiniteMapWithFiberNorm
open MvPolynomial Filter Topology Coordinates4 Bound2.A Bound2.CoordStepRel
open Bound2.V (polynomialZeroLocus IsPreperiodic IsDensePreperiodicTranslate IsTorsionModuloLattice)
section
variable {K M d : ℕ} (h : ProjectiveEndomorphism ℂ K d) (g : ProjectiveEndomorphism ℂ M d) (β : Fin (M + 1) → Fin (K + 1))
def Good (W : Set (CoordinateFamily K)) : Prop := ∃ A, (∃ x ∈ W, eval x A ≠ 0) ∧ ∀ x ∈ W, eval x A ≠ 0 → x ∘ β ∈ g.preperiodicPoints → x ∈ polynomialZeroLocus {x' ∈ W ∩ h.preperiodicPoints | x' ∘ β = x ∘ β}
variable {h}
def IsMaximalTorsionLift (G : DynamicalCorrespondence h) (Z : Set (PairedData K G.M)) : Prop := G.H.Torsion2 ((· ∘ Sum.inr) '' Z) ∧ Maximal (fun Z' => BiProjectiveVariety Z' ∧ Z' ⊆ G.Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ (· ∘ Sum.inr) '' Z) Z
end
def ForAllCoordinateSemiconjugacies (P : ∀ {K M d : ℕ}, ProjectiveEndomorphism ℂ K d → ProjectiveEndomorphism ℂ M d → (Fin (M + 1) → Fin (K + 1)) → Prop) : Prop :=
  ∀ K M d (h : ProjectiveEndomorphism ℂ K d) (g : ProjectiveEndomorphism ℂ M d) β, 2 ≤ d → (∀ x, h.map_mem2 x ∘ β = g.map_mem2 (x ∘ β)) → P h g β
def GrowthBoundCriterion : Prop := ForAllCoordinateSemiconjugacies fun h g β => ∀ W, IsConeVariety W → IsDenseIn h.preperiodicPoints W → Good h g β W
def Cone {ι : Type} (T : Set (ι → ℂ)) : Prop := ∀ x ∈ T, ∀ c : ℂ, c ≠ 0 → c • x ∈ T

def SmallPointsMaximalCorrespondence : Prop := ∀ A, ForAllAdmissibleData6 fun f Y => hasDenseSmallPoints A f Y → ∃ G : DynamicalCorrespondence f, AuxiliaryBounds G.H ∧ ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) →
  ∃ n Z, IsMaximalTorsionLift G Z ∧ (· ∘ Sum.inl) '' Z = f.map_mem2^[n] '' Y ∧ ∃ p ∈ Z, eval p g ≠ 0
def HeightBoundsImplyMaximalCorrespondence : Prop := ∀ H, (∀ A n, W.SaturationAtDegree H (W.toHeightFunction2 A) n) → W.MaximalPropertySubfieldExists H → W.StandardHomogeneousModelExists H → SmallPointsMaximalCorrespondence
def GenericGoingDown : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsDomain R] [Algebra ℂ A] [Algebra ℂ R] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R] (j : A →ₐ[ℂ] R),
  ∃ g : R, g ≠ 0 ∧ ∀ (P : Ideal R) (q : Ideal A), P.IsPrime → q.IsPrime → g ∉ P → RingHom.ker j ≤ q → q ≤ P.comap j → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap j = q
def GenericPointAndConeClosure : Prop := (∀ (ι : Type) [Fintype ι] (T : Set (ι → ℂ)) (w : Ideal (Place2 ι)), w.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) →
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ ∃ᶠ y in gen q, y ∈ T) ∧
  ∀ N (T : Set (CoordinateFamily N)), Cone T → ∀ x ∈ polynomialZeroLocus T, x ≠ 0 → ∃ S, IsConeVariety S ∧ x ∈ S ∧ S ⊆ polynomialZeroLocus T ∧ IsDenseIn T S
def FieldExtensionTransfer : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : Place2 κ →ₐ[ℂ] R) (θ : κ → Place2 κ),
  φ.toRingHom.IsIntegral → (bind₁ θ : Place2 κ →ₐ[ℂ] Place2 κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → ∃ g : R, g ≠ 0 ∧ ∀ (T : Set (κ → ℂ)) (w : Ideal R),
    (∀ s ∈ T, IsPreperiodic (ev θ) s ∧ s ∈ zeroLocus6 (RingHom.ker j)) → w.IsPrime → g ∉ w → (∀ P, (∀ y ∈ T, eval y P = 0) → j P ∈ w) → ∀ a ∉ w,
      ∃ P : Ideal R, P.IsPrime ∧ a ∉ P ∧ IsPreperiodic (Ideal.comap φ) P ∧ ∀ Q, (∀ y ∈ T, eval y Q = 0) → j Q ∈ P
def PreperiodicConeAndIterateProperties : Prop := ∀ M D (θ : ProjectiveEndomorphism ℂ M D), 2 ≤ D → Cone θ.preperiodicPoints ∧ (∀ x ∈ θ.preperiodicPoints, x ∈ polynomialZeroLocus {y | IsPreperiodic θ.map_mem2 y ∧ ∃ c : ℂ, c ≠ 0 ∧ y = c • x}) ∧
  ∀ n, (∀ x, θ.map_mem2^[n] x ∈ θ.preperiodicPoints ↔ x ∈ θ.preperiodicPoints) ∧ ∃ θ' : ProjectiveEndomorphism ℂ M (D ^ n), θ'.map_mem2 = θ.map_mem2^[n] ∧ (0 < n → θ'.preperiodicPoints = θ.preperiodicPoints)
def FiberwisePreperiodicDensity : Prop := ∀ N M D (g : ProjectiveEndomorphism ℂ N D) (θ : ProjectiveEndomorphism ℂ M D) (Δ : Set (PairedData N M)), 2 ≤ D → BiProjectiveVariety Δ → (∀ p ∈ Δ, Sum.elim (g.map_mem2 (p ∘ .inl)) (θ.map_mem2 (p ∘ .inr)) ∈ Δ) →
  ∀ y ∈ g.preperiodicPoints, IsDenseIn θ.preperiodicPoints {s | Sum.elim y s ∈ Δ}
def ThetaRigidityAndDeckGroup : Prop := ForAllHomogeneousData fun H => Std H → (∀ p v (c : ℂ), fderiv ℂ H.Φ p v = c • H.Φ p → v = 0) ∧ ∃ 𝒟 : Set ((V.V H × V.U H) ≃ᵃ[ℂ] V.V H × V.U H), 𝒟.Countable ∧
  (∀ γ ∈ 𝒟, ∀ p, ∃ c : ℂ, H.Φ (γ p) = c • H.Φ p) ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ 𝒟, p' = γ p
def ClosedSetRegularity : Prop := V.ForAllAdmissibleData5 fun E _ _ _ => ∀ (X : Set E) k, IsClosed X → IsClosed {q | ∃ L : Submodule ℂ E, Module.finrank ℂ L = k ∧ ∀ v ∈ L, q + v ∈ X}
def TorsionCosetCovering : Prop := ForAllHomogeneousData fun H => Std H → ∀ S p, H.Torsion2 S → H.Φ p ∈ S → ∃ p₀ L, IsDensePreperiodicTranslate H S p₀ L ∧ p - p₀ ∈ L
def GaloisCosetIntersectionDense : Prop := ForAllHomogeneousData fun H => ∀ (z z' : V.V H) L L', IsTorsionModuloLattice H z → IsTorsionModuloLattice H z' → T.IsSpannedByLatticePoints H L → T.IsSpannedByLatticePoints H L' → ∀ x, x - z ∈ L → x - z' ∈ L' → x ∈ closure {y | IsTorsionModuloLattice H y ∧ y - z ∈ L ∧ y - z' ∈ L'}
def CosetIntersectionInClosure : Prop := ForAllHomogeneousData fun {_ _ θ _} H => ∀ S S' p₀ p₁ L L' p, IsDensePreperiodicTranslate H S p₀ L → IsDensePreperiodicTranslate H S' p₁ L' → p - p₀ ∈ L → p - p₁ ∈ L' → H.Φ p ∈ polynomialZeroLocus (θ.preperiodicPoints ∩ S ∩ S')
def TorsionConeDensity : Prop := ForAllHomogeneousData fun {_ _ θ B} H => Std H → AuxiliaryBounds H → ∀ S T, H.Torsion2 S → T ⊆ B → Cone T → (∀ x ∈ polynomialZeroLocus T, x ≠ 0 → x ∈ T) → IsDenseIn θ.preperiodicPoints T →
  ∀ x ∈ S ∩ T, (∃ p, ∃ c : ℂ, x = c • H.Φ p) → x ∈ polynomialZeroLocus {y ∈ S ∩ T | IsPreperiodic θ.map_mem2 y}
def ProjectedCorrespondenceInvariance : Prop := ForAllCoordinateSemiconjugacies fun {_ M _} h g β => ∀ G : DynamicalCorrespondence h, (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → let Δ := input_bound_double_exp ℂ M G.M ∩ polynomialZeroLocus ((· ∘ Sum.map β id) '' G.Γ)
  BiProjectiveVariety Δ ∧ (· ∘ Sum.inr) '' Δ ⊆ G.B ∧ ∀ p ∈ Δ, Sum.elim (g.map_mem2^[G.j] (p ∘ .inl)) (G.θ.map_mem2 (p ∘ .inr)) ∈ Δ
def ProjectedFiberClosure : Prop := ForAllCoordinateSemiconjugacies fun h g β => ∀ G : DynamicalCorrespondence h, AuxiliaryBounds G.H → (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → ∃ a, (∃ p ∈ G.Γ, eval p a ≠ 0) ∧ ∀ Z, IsMaximalTorsionLift G Z → ∃ e, (∃ p ∈ Z, eval p e ≠ 0) ∧
  ∀ p ∈ Z, eval p (a * e) ≠ 0 → p ∘ .inl ∘ β ∈ g.preperiodicPoints → p ∘ .inl ∈ polynomialZeroLocus {x ∈ (· ∘ Sum.inl) '' Z ∩ h.preperiodicPoints | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}
def GrowthOfDensePreperiodicFibers : Prop := ForAllCoordinateSemiconjugacies fun {K _ _} h g β => ∀ L (Z : Set (PairedData K L)) a, BiProjectiveVariety Z → (∃ p ∈ Z, eval p a ≠ 0) → (∀ p ∈ Z, eval p a ≠ 0 → p ∘ .inl ∘ β ∈ g.preperiodicPoints →
  p ∘ .inl ∈ polynomialZeroLocus {x ∈ (· ∘ Sum.inl) '' Z ∩ h.preperiodicPoints | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}) → Good h g β ((· ∘ Sum.inl) '' Z)
def GrowthOfIterateImage : Prop := ForAllCoordinateSemiconjugacies fun h g β => ∀ W n, IsConeVariety W → Good h g β (h.map_mem2^[n] '' W) → Good h g β W

theorem int (ex : ExistsNormalizedNumberFieldHeight) (scaleChain : P.DenseSpecialisationsImplyDenseSmallPoints) (hCorrespondence : SmallPointsMaximalCorrespondence) (hs : ProjectedFiberClosure) (hCase14 : GrowthOfDensePreperiodicFibers) (pu : GrowthOfIterateImage) : GrowthBoundCriterion := by
  intro K M d h g β hd o W w D
  by_cases z : ∀ x ∈ W, x ∘ β = 0
  · exact ⟨1, w.1.2.1.imp fun _ m => ⟨m, by simp⟩, fun x m _ _ P q => D P (fun y n => q y ⟨n.symm, (z y n.2).trans (z x m).symm⟩) x m⟩
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, t, hG⟩ := hCorrespondence A K d h W hd w (scaleChain A K d h W hd w D)
  have it : ∀ n x, h.map_mem2^[n] x ∘ β = 0 → x ∘ β = 0 := fun n => by
    induction n with
    | zero => exact fun _ => id
    | succ n ih => exact fun x e => g.hSolutions _ (congrFun ((o x).symm.trans (ih _ e)))
  obtain ⟨a, a0, ha⟩ := hs K M d h g β hd o G t (by
    obtain ⟨n, Z, m, e, -⟩ := hG 1 (G.hyp.2.2.1.1.2.1.imp fun _ m => ⟨m, by simp⟩)
    by_contra k
    refine z fun x hx => it n x ?_
    obtain ⟨p, q, r⟩ := e.ge ⟨x, hx, rfl⟩
    exact by_contra fun s => k ⟨p, m.2.1.2.1 q, fun u => s (r ▸ u)⟩)
  obtain ⟨n, Z, m, e, p, p1, p2⟩ := hG a a0
  obtain ⟨b, ⟨q, hqMem, hqSpec⟩, hb⟩ := ha Z m
  refine pu K M d h g β hd o W n w (e ▸ hCase14 K M d h g β hd o _ Z _ m.2.1.1 (by_contra fun k => ?_) hb)
  exact (m.2.1.1.1.2.2 a b fun y s => by_contra fun u => k ⟨y, s, u⟩).elim (fun u => p2 (u p p1)) fun u => hqSpec (u q hqMem)

end Bound2.FiniteMapWithFiberNorm
