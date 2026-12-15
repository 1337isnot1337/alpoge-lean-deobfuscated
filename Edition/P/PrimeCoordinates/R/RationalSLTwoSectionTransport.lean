/- Reading edition
Defines locally regular and affine-compatible rational SL2 matrices together with extended
graded SL2 representations, proving how rational group actions and upper-triangular
factors transport global sections across shifted filtration steps.
-/

module

public import P.PrimeCoordinates.R.RegularTensorsAndLocalLattices

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RationalSections
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def matrixRegularAt (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ CoordPolynomial s
abbrev constantLift (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def xSubCPowUnit (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (wittVariables c ^ n) (pow_ne_zero n (xSubC_ne_zero c))
def xPowUnit (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure AffineCompatible {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, matrixRegularAt (b v : OnePoint K) r ∧ g = constantLift (κ v) * diagonalTorus (xSubCPowUnit (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → matrixRegularAt (s : OnePoint K) g
  infty : ∃ r, matrixRegularAt OnePoint.infty r ∧ g = r * diagonalTorus (xPowUnit K G)

structure DegreeCompatible (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends GradedSLTwoRepresentation K W m where
  idem : ∀ i, π i * π i = π i
  trace_zero_on_real_span : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  proj_add_mul_V : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  constant_base_change : ∀ g, (ϱ (constantLift g)).1 = (ρ g).1.baseChange (RatFunc K)
  unipotent_expansion : ∀ β, (ϱ (upperUnipotent β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  diagonal_expansion : ∀ t : (RatFunc K)ˣ, (ϱ (diagonalTorus t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  preserves_subspace : ∀ s g, matrixRegularAt s g → ∀ S, toGradedSLTwoRepresentation.BoundedTensorSublattice S → ∀ w ∈ regularTensorSubmodule s S, (ϱ g).1 w ∈ regularTensorSubmodule s S
  specialization : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, RegularAt3 (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, SpecializesTo c w x → SpecializesTo c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace DegreeCompatible
variable (R : DegreeCompatible K W m)
abbrev projBaseChange (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem ratAction_mul (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem invariant_top2 : R.toGradedSLTwoRepresentation.BoundedTensorSublattice ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem projBaseChange_comp (i j : ℤ) (w) : R.projBaseChange i (R.projBaseChange j w) = if i = j then R.projBaseChange j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.trace_zero_on_real_span i j h]

theorem ratAction_diagonal_of_eigenvector (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.projBaseChange i w = w) :
    (R.ϱ (diagonalTorus t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.diagonal_expansion, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.projBaseChange_comp, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, projBaseChange, R.out i hi]; simp
    simp

variable {R}
theorem ratAction_mem_localLattice_of_regular {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toGradedSLTwoRepresentation.BoundedTensorSublattice (z a)) {g}
    (hg : matrixRegularAt (c : OnePoint K) g) {w} (hw : w ∈ filteredLocalSections c z) : (R.ϱ g).1 w ∈ filteredLocalSections c z :=
  map_mem_of_mem_localLattice _ _ (fun a _ hr _ hx => zpow_smul_mem_localLattice a (R.preserves_subspace _ g hg _ (hz a) _ (tmul_mem_local_sections hr hx))) hw

theorem ratAction_nodeFactor_mem_localLattice {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ filteredLocalSections c z) :
    (R.ϱ (constantLift κ * diagonalTorus (xSubCPowUnit c n))).1 w ∈ filteredLocalSections c z' := by
  refine map_mem_of_mem_localLattice _ _ (fun a r hr x hx => ?_) hw
  rw [R.ratAction_mul, R.diagonal_expansion, R.constant_base_change, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : wittVariables c ^ (-a) * ((xSubCPowUnit c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      wittVariables c ^ (-(a + n * (2 * i + 1))) := by
    rw [xSubCPowUnit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (xSubC_ne_zero c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact tmul_mem_localLattice _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem ratAction_globalSection_of_eigen (hg : AffineCompatible b κ n G g) (hs : ∀ v a, R.toGradedSLTwoRepresentation.BoundedTensorSublattice (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : coefficientSpace b z c w) (hi : R.projBaseChange i w = w) : coefficientSpace b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.preserves_subspace _ g (hg.off s h) _ R.invariant_top2 _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.ratAction_mul]
    exact ratAction_nodeFactor_mem_localLattice (hz v) (ratAction_mem_localLattice_of_regular (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((xPowUnit K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [xPowUnit, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.ratAction_mul, R.ratAction_diagonal_of_eigenvector _ hi, ← map_smul, smul_smul, e]
    exact R.preserves_subspace _ r hr _ R.invariant_top2 _ hw.infty

variable (R b z) in
def weightedSpan (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, coefficientSpace b z (c - G * (2 * i + 1)) w ∧ R.projBaseChange i w = w}

theorem projBaseChange_mem_weightedSpan (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.projBaseChange i w ∈ R.weightedSpan b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.weightedSpan b z G _).comap (R.projBaseChange i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.projBaseChange_comp, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact coefficientSpace.baseChange2 hw _ fun v a => hπ v a i

theorem ratAction_borel_mem_weightedSpan (hs : ∀ v a, R.toGradedSLTwoRepresentation.BoundedTensorSublattice (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.weightedSpan b z G c) : (R.ϱ (diagonalTorus t * upperUnipotent β)).1 w ∈ R.weightedSpan b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.weightedSpan b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.weightedSpan b z G c := by
    refine (Submodule.span_le (p := (R.weightedSpan b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.baseChange2 _ fun v a => (hs v a l).2).lower_left_trace_eq_zero ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.proj_add_mul_V, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.weightedSpan b z G c, (R.ϱ (diagonalTorus t)).1 w ∈ R.weightedSpan b z G c := by
    refine (Submodule.span_le (p := (R.weightedSpan b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.ratAction_diagonal_of_eigenvector t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.ratAction_mul, R.unipotent_expansion, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

theorem ratAction_mul_borel_mem_gen (hg : AffineCompatible b κ n G g) (hs : ∀ v a, R.toGradedSLTwoRepresentation.BoundedTensorSublattice (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (diagonalTorus t * upperUnipotent β))).1 (R.projBaseChange i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.ratAction_mul]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (ratAction_borel_mem_weightedSpan hs t β (projBaseChange_mem_weightedSpan (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := ratAction_globalSection_of_eigen hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end DegreeCompatible

end AuxiliaryTheory.PrimeCoordinates.RationalSections
