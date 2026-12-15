/- Reading edition
Uses invertibility of the binomial transformation to establish nondegeneracy, common flat
subcone membership, stabilizer invariance and single summand extraction for cone sums.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra
public import P.CoordinateModels.W.WindowSchemeGeneratorCone
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialConeFamilies

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem det_binomial_matrix_eq_one {R : Type*} [CommRing R] (r : ℕ) (s : R) : (pascalShiftMatrix r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [pascalShiftMatrix]
  · intro i j hij
    simp only [pascalShiftMatrix]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij), Nat.cast_zero, zero_mul]

def binomialMatrixEquiv {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) :=
  (Matrix.toLinearEquiv' (pascalShiftMatrix r s)
    (Matrix.invertibleOfIsUnitDet _ (by rw [det_binomial_matrix_eq_one]; exact isUnit_one))).toEquiv

theorem binomial_equiv_apply {R : Type*} [CommRing R] (r : ℕ) (s : R) (Z : Fin (r + 1) → R) :
    binomialMatrixEquiv r s Z = binomialMatrix s Z := rfl

theorem nondegenerate_binomialMatrix_map {n r : ℕ} {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (s : ZMod (p ^ n)) :
    Uniform2 fun ω => binomialMatrix s (Z ω) :=
  Locality.nondegenerate_comp_equiv hDataZ (binomialMatrixEquiv r s)

theorem nondegenerate_eval8 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {F : SampleDomain → σ → ZMod (p ^ n)}
    (hF : Uniform2 F) (α : σ) : Uniform2 fun ω => F ω α :=
  ((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 α

def binomialFamily {n r : ℕ} {𝔅 : Type} (Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod (p ^ n)) (t : ℤ) :
    SampleDomain → 𝔅 × Fin (r + 1) → ZMod (p ^ n) :=
  fun ω q => binomialMatrix (t : ZMod (p ^ n)) (Z ω q.1) q.2

theorem nondegenerate_binomial_family {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (t : ℤ) : Uniform2 (binomialFamily Z t) :=
  Locality.nondegenerate_comp_equiv hDataZ ((Equiv.piCongrRight fun _ => binomialMatrixEquiv r (t : ZMod (p ^ n))).trans (Equiv.curry _ _ _).symm)

theorem exists_fixed_flat_subcone (S : Scheme2 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (T : 𝔅 → ProfileFamily r) (hT : ∀ β, IsDecreasingTable n (T β))
    (t : ℤ) : ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧ (∀ β, finiteShellPoint S n (T β) (fun ω => Z ω β) t ∈ ℒ) ∧
      ∀ x ∈ ℒ, FixedByFiniteCoordStabilizer x := by
  have hF := nondegenerate_binomial_family hDataZ t
  obtain ⟨ℒ, hFlatSubcone, hmem, hN, -⟩ := S.exists_common_flat_orthogonal_cone (n := n) (E := fun q ω => binomialFamily Z t ω q) hF
  refine ⟨ℒ, hFlatSubcone, fun β => ?_, fun x hx => (hN x hx).2.fixed_by_finite_coord_stabilizer hF.1⟩
  unfold finiteShellPoint ZeroEstimates.Cone.coneSum2
  exact ZeroEstimates.Cone.ProfileLayerDecomposition.finsetBoxSum_mem hFlatSubcone fun i _ => hmem (β, i) _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (hT β i))

theorem zero_table_node_eq_zero (S : Scheme2 D) {n r : ℕ} (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (hDataZ : Uniform2 Z)
    (w : IntegralProjectivePoint) : nodeShellPoint S n (0 : ProfileFamily r) Z w = 0 := by
  cases w with
  | none =>
    simp only [nodeShellPoint, infinityShellPoint, ZeroEstimates.Cone.coneSum2]
    exact finsetBoxSum_zero fun i _ => ZeroEstimates.Cone.layered_digit_sum_zero S (nondegenerate_eval8 hDataZ i)
  | some v =>
    simp only [nodeShellPoint, finiteShellPoint, ZeroEstimates.Cone.coneSum2]
    exact finsetBoxSum_zero fun i _ => ZeroEstimates.Cone.layered_digit_sum_zero S (nondegenerate_eval8 (nondegenerate_binomialMatrix_map hDataZ _) i)

theorem box_sum_fixed_by_finite_stabilizer (S : Scheme2 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (T : 𝔅 → ProfileFamily r) (hT : ∀ β, IsDecreasingTable n (T β))
    (s : Finset 𝔅) (t : ℤ) : FixedByFiniteCoordStabilizer (coneSum s fun β => finiteShellPoint S n (T β) (fun ω => Z ω β) t) := by
  obtain ⟨ℒ, hFlatSubcone, hmem, hFamilySpec⟩ := exists_fixed_flat_subcone S hDataZ T hT t
  exact hFamilySpec _ (ZeroEstimates.Cone.ProfileLayerDecomposition.finsetBoxSum_mem hFlatSubcone fun β _ => hmem β)

theorem box_sum_eq_term_box_erase (S : Scheme2 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (T : 𝔅 → ProfileFamily r) (hT : ∀ β, IsDecreasingTable n (T β))
    (β : 𝔅) (t : ℤ) :
    coneSum Finset.univ (fun β' => finiteShellPoint S n (T β') (fun ω => Z ω β') t) =
      finiteShellPoint S n (T β) (fun ω => Z ω β) t ⊞₂ coneSum (Finset.univ.erase β) fun β' => finiteShellPoint S n (T β') (fun ω => Z ω β') t := by
  obtain ⟨ℒ, hFlatSubcone, hmem, -⟩ := exists_fixed_flat_subcone S hDataZ T hT t
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
  exact ZeroEstimates.Cone.ProfileLayerDecomposition.finset_box_sum_insert hFlatSubcone (Finset.notMem_erase β _) fun i _ => hmem i

end ZetaTheory.GridApproximation.BinomialConeFamilies
