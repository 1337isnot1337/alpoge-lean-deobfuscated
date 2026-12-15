/- Reading edition
Proves that row shears preserve nondegeneracy and that adjoining an independent variable R
at one interpolation node increases the squared norm by t²H(R).
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.S.SupportFiberOrthogonalSplit
public import P.AuxiliaryBounds.S.SupportFiberLimitAlgebra
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.AuxiliaryBounds.I.ImportedChainScaleConstants
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.B.BoxMidpointGramIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.ShearInterpolation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

def shearEquiv {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]

theorem row_shear_eq_shear_equiv {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → SampleDomain → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : (fun ω α => rowShear2 E i j s α ω) = fun ω => shearEquiv i j hij s fun α => E α ω := by
  funext ω α
  by_cases hα : α = i
  · subst hα; simp [rowShear2, shearEquiv, Function.update]
  · simp [rowShear2, shearEquiv, Function.update, hα]

theorem nondegenerate_update_unimodular {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → SampleDomain → ZMod m}
    (hE : Uniform2 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (s : ZMod m) :
    Uniform2 fun ω α => rowShear2 E i j s α ω := by
  rw [row_shear_eq_shear_equiv E hij s]
  exact Locality.nondegenerate_comp_equiv hE (shearEquiv i j hij s)

theorem row_shear_determined_by_family {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → SampleDomain → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : determinedBy (fun ω α => rowShear2 E i j s α ω) (fun ω α => E α ω) := by
  rw [row_shear_eq_shear_equiv E hij s]
  exact Locality.determined_comp (fun ω α => E α ω) (shearEquiv i j hij s)

theorem partition_eq_of_mutual_determination {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (h : determinedBy Z Z') (h' : determinedBy Z' Z) : partitionValue W Z = partitionValue W Z' := partitionElement_eq_of_refines h h'

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)

open Classical in
theorem interp_norm_sq_insert_indep (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (hWitness : v ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : SampleDomain → Γ₁} {R : SampleDomain → Γ} {Z₀ : SampleDomain → Θ}
    (hT : Loc T) (hRNondeg : Uniform2 R) (hi : Indep Z₀ R) (hfix : ∀ w ∈ N, Invariant2 Z₀ (z w)) (hTDetermined : determinedBy T Z₀) (t : ℝ≥0)
    (r : OnePoint (ZMod p)) :
    norm2 (fibreInterp p (insert v N) (Function.update z v (t • partitionValue W (pair2 T R))) r) ^ 2 =
      norm2 (fibreInterp p (insert v N) (Function.update z v (t • partitionValue W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R := by
  have hTR : Indep T R := hi.mono hTDetermined (Locality.factors_through_self R)
  have hF : t • partitionValue W (pair2 T R) = t • partitionValue W T ⊞₂ t • partitionValue W R := by
    rw [(partitionElement_pair_of_indep hTR).1, MetricCone2.smul_box]
  rw [hF]
  let ρ := embed2 (K := PrimeFieldClosure p) p
  have hlift : ∀ u : W.M.F, (fun w => Function.update (Function.extend ρ z 0) (ρ v) u (ρ w)) =
      Function.update z v u := by
    intro u; funext w
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw, Function.update_of_ne (fun h => hw (ρ.injective h)),
        ρ.injective.extend_apply]
  have hconv : ∀ u : W.M.F, fibreInterp p (insert v N) (Function.update z v u) r =
      supportFiberLimit p (insert (ρ v) (Finset.map ρ N)) (Function.update (Function.extend ρ z 0) (ρ v) u) (ρ r) := by
    intro u
    rw [← Finset.map_insert, CoordinateModels.WindowEstimates.support_fiber_limit_map_eq_fibre_interp, hlift u]
  rw [hconv, hconv]
  have hw : ρ v ∉ Finset.map ρ N := by
    rw [Finset.mem_map' ρ]; exact hWitness
  have hExtendFixed : ∀ w ∈ Finset.map ρ N, Invariant2 Z₀ (Function.extend ρ z 0 w) := by
    intro w hw'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw'
    rw [ρ.injective.extend_apply]
    exact hfix a ha
  exact normSq_supportFiberLimit_add_orthogonal p (Finset.map ρ N) (Function.extend ρ z 0) hw hT hRNondeg hi hExtendFixed hTDetermined t (ρ r)

section AdmissibleFamily
variable {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)

theorem sheared_element_fixed_by_stabilizer (hb : ∀ α, IsDecreasingProfile n (b α)) {E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) (s : ℤ) :
    Invariant2 (fun ω α => E α ω) (shearedFieldElement S n b E none (some (.inr j)) s) := by
  have hNoneNeSomeInr : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  exact (Cone.cone_sum_fixed_by_stabilizer S hb (nondegenerate_update_unimodular hE hNoneNeSomeInr _)).mono (row_shear_determined_by_family E hNoneNeSomeInr _)

theorem shear_nodes_fixed_by_stabilizer (hb : ∀ α, IsDecreasingProfile n (b α)) {E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) {Θ : Type} {Z₀ : SampleDomain → Θ} (hIndepPairZ : determinedBy (fun ω α => E α ω) Z₀)
    (w : OnePoint (ZMod p)) : Invariant2 Z₀ (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j))) w) := by
  induction w using OnePoint.rec with
  | infty => simp only [extendByZeroAtInfinity2]; rw [OnePoint.elim_infty]; exact ImportedChain.fixed_by_stabilizer_zero Z₀
  | coe a =>
    simp only [extendByZeroAtInfinity2]
    exact (sheared_element_fixed_by_stabilizer S j b hb hE _).mono hIndepPairZ

open Classical in
theorem shear_interp_norm_sq_insert_indep (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (hWitness : v ∉ N)
    (hb : ∀ α, IsDecreasingProfile n (b α)) {E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    {Γ₁ Γ Θ : Type} [Fintype Γ] {T : SampleDomain → Γ₁} {R : SampleDomain → Γ} {Z₀ : SampleDomain → Θ} (hT : Loc T) (hRNondeg : Uniform2 R)
    (hi : Indep Z₀ R) (hIndepPairZ : determinedBy (fun ω α => E α ω) Z₀) (hTDetermined : determinedBy T Z₀) (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    norm2 (fibreInterp p (insert v N) (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j)))) v
            (t • partitionValue W (pair2 T R))) r) ^ 2 =
      norm2 (fibreInterp p (insert v N) (Function.update (extendByZeroAtInfinity2 (shearedFieldElement S n b E none (some (.inr j)))) v
        (t • partitionValue W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R :=
  interp_norm_sq_insert_indep N hWitness _ hT hRNondeg hi (fun w _ => shear_nodes_fixed_by_stabilizer S j b hb hE hIndepPairZ w) hTDetermined t r

end AdmissibleFamily

end ZeroEstimates.ShearInterpolation
