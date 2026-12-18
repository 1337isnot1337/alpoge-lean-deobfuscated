/- Reading edition
Uses finite coordinate support and equivariance of lifted subspaces to verify matrix
dimension invariance and construct a profile of vector and functional filtrations.
-/

module

public import P.PrimeCoordinates.L.LowAndCorrectedSubspaceLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationProfiles
open MetricCone CompleteCATZeroSpace FiniteRankModel Submodule

section Dimension2
variable {K : Type} [Field K] {N : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrixSteps_ite_eq_sup (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F) (α : ι → ℝ) :
    matrixSteps t (fun i => if c i then x i else y i) α =
      matrixSteps (fun k i => if c i then t k i else 0) x α ⊔ matrixSteps (fun k i => if c i then 0 else t k i) y α := by
  have zero : ∀ U : N.Sub Unit, SubmoduleModel.Sub.mapVector (fun _ : κ => (0 : K)) U = ⊥ := fun U => SubmoduleModel.Sub.map_zero2 U
  simp only [matrixSteps, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  by_cases hc : c i <;> simp [hc, zero]

theorem matrixSteps_dim_of_preserving_hom (ψ : N.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), relativeDimension (M := N) (ψ.app ι S) = relativeDimension S) {a b : N.F} (o : Filtration2.IsOpposite a b)
    (ha : mapFiltration ψ (hψ Unit) a = a) {x y x' y' : ι → N.F} (hx : ∀ i, mapFiltration ψ (hψ Unit) (x i) = x' i)
    (hy : ∀ i, mapFiltration ψ (hψ Unit) (y i) = y' i) (k : ∀ i, Filtration2.CancelsOnSteps a b (x i) ∧ Filtration2.CancelsOnSteps a b (y i))
    (k' : ∀ i, Filtration2.CancelsOnSteps a b (x' i) ∧ Filtration2.CancelsOnSteps a b (y' i)) (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K)
    (α : ι → ℝ) : relativeDimension (matrixSteps t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      relativeDimension (matrixSteps t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : Filtration2.IsOpposite a (mapFiltration ψ (hψ Unit) b) := by simpa only [ha] using (isOpposite_mapFiltration_iff ψ (hψ Unit)).2 o
  have hCancelMap : ∀ {z}, Filtration2.CancelsOnSteps a b z → Filtration2.CancelsOnSteps a (mapFiltration ψ (hψ Unit) b) (mapFiltration ψ (hψ Unit) z) := fun hz => by
    simpa only [ha] using FiniteRankModel.mapFiltration_cancelsOnSteps ψ (hψ Unit) o hz
  rw [← hψ κ (matrixSteps t (fun i => if c i then x i else y i ⊞₂ b) α), app_matrixSteps_of_hom ψ (hψ Unit)]
  simp only [apply_ite (mapFiltration ψ (hψ Unit)), FiniteRankModel.mapFiltration_add, hx, hy, matrixSteps_ite_eq_sup]
  exact dim_matrix_steps_of_common_opposites o o' x' y' (fun i => ⟨(k' i).1, hx i ▸ hCancelMap (k i).1⟩) (fun i => ⟨(k' i).2, hy i ▸ hCancelMap (k i).2⟩)
    _ _ α α
end Dimension2

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem supportedOn_mono2 {R : Type} [CommRing R] {g : finitaryLinearGroup R} {d d' : ℕ} (h : finitaryLinearGroup.Support2 g d) (hd : d ≤ d') : finitaryLinearGroup.Support2 g d' := by
  refine ⟨fun i hi => h.1 i (hd.trans hi), fun i hi => ?_⟩
  rcases lt_or_ge i d with hlt | hge
  · exact (h.2 i hlt).trans (Finset.range_mono hd)
  · rw [h.1 i hge]
    exact Finsupp.support_single_subset.trans (by simpa using hi)
theorem map_firstCoords_le_of_supported {g : finitaryLinearGroup (ZMod p)} {d : ℕ} (h : finitaryLinearGroup.Support2 g d) : (firstCoordsSubmodule p d).map g.1.toLinearMap ≤ firstCoordsSubmodule p d := by
  nth_rw 1 [firstCoordsSubmodule]
  rw [Finsupp.supported_eq_span_single, map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact mem_firstCoords_iff_support.2 (h.2 i (by simpa using hi))
theorem map_firstCoords_eq_of_supported {g : finitaryLinearGroup (ZMod p)} {d : ℕ} (h : finitaryLinearGroup.Support2 g d) (h' : finitaryLinearGroup.Support2 g⁻¹ d) :
    (firstCoordsSubmodule p d).map g.1.toLinearMap = firstCoordsSubmodule p d :=
  le_antisymm (map_firstCoords_le_of_supported h) fun v hWitness => ⟨_, map_firstCoords_le_of_supported h' (mem_map_of_mem hWitness), g.1.apply_symm_apply v⟩

theorem span_add_sup_span_eq (d d' : CoordSpace p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  have right : ∀ v : CoordSpace p, d' ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_right (mem_span_singleton_self _)
  have left : ∀ v : CoordSpace p, v ∈ span (ZMod p) {v} ⊔ span (ZMod p) {d'} := fun _ =>
    mem_sup_left (mem_span_singleton_self _)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem (left d) (right d)
  · simpa using sub_mem (left (d + d')) (right (d + d'))

def Tag.sub2 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (CoordSpace p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ firstCoordsSubmodule p d₀
def Tag.SupportedBelow (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ firstCoordsSubmodule p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0
theorem Tag.eventually_supportedBelow : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.SupportedBelow d₀
  | .inl d => eventually_mem_firstCoords d
  | .inr φ => eventually_forall_ge_atTop.2 φ.2.2
theorem Tag.SupportedBelow.sub_le_firstCoords {d₀ : ℕ} : ∀ {τ : Tag p}, τ.SupportedBelow d₀ → τ.sub2 d₀ ≤ firstCoordsSubmodule p d₀
  | .inl _, h => (span_singleton_le_iff_mem _ _).2 h
  | .inr _, _ => inf_le_right
theorem Tag.sub_move_eq_map {d₀ : ℕ} {g : finitaryGL p} (hg : (firstCoordsSubmodule p d₀).map g.1.toLinearMap = firstCoordsSubmodule p d₀) :
    ∀ τ : Tag p, (τ.move g).sub2 d₀ = (τ.sub2 d₀).map g.1.toLinearMap
  | .inl d => by simp [Tag.move, Tag.sub2, map_span]
  | .inr φ => by
    rw [Tag.move, Tag.sub2, Tag.sub2, map_inf _ g.1.injective, hg, LinearMap.ker_comp, map_equiv_eq_comap_symm]

variable {G : LevelFunction W j} (T : EquivariantAsymptoticLimit (evenCoordinateAction W j) (truncatedSum G)) [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParams p η l)
  (hG : Good D η l j G)
include h hG

theorem action_low_and_mapped_lift {d₀ : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d₀) {g' : CoordSpace p ≃ₗ[ZMod p] CoordSpace p}
    (lift : ∀ a, g' (reduceCoeffs a) = reduceCoeffs (g.1 a)) {coordSubspaceInput auxSpace : Submodule (ZMod p) (CoordSpace p)} (hB : coordSubspaceInput ≤ firstCoordsSubmodule p d₀)
    (hB' : auxSpace ≤ firstCoordsSubmodule p d₀) (e : auxSpace = coordSubspaceInput.map g'.toLinearMap) :
    T.b.toFiltration3 g (lowLift T coordSubspaceInput) = lowLift T auxSpace ∧ T.b.toFiltration3 g (mappedLift T d₀ coordSubspaceInput) = mappedLift T d₀ auxSpace := by
  have move : ∀ d, d₀ ≤ d → (evenCoordinateAction W j).toFiltration3 g (subspaceLiftSum G coordSubspaceInput d) = subspaceLiftSum G auxSpace d := fun d hd => by
    rw [even_coordinate_action_apply]
    refine rho_smul_submoduleValue h hG (hB.trans (coordinate_space_mono hd)) (supportedOn_mono2 hg hd) fun a => ?_
    rw [← lift, e, mem_map_equiv, g'.symm_apply_apply]
  refine ⟨?_, by rw [mappedLift, T.transfer_equivariant, move d₀ le_rfl, mappedLift]⟩
  rw [lowLift, T.low_equivariant g _ (admissibleExtension_base h hG hB), lowLift,
    T.low_congr (admissibleExtension_base h hG hB') ((eventually_ge_atTop d₀).mono fun d hd => (move d hd).symm)]

theorem tag_value_of_supportedBelow {d₀ : ℕ} : ∀ {τ : Tag p}, τ.SupportedBelow d₀ →
    Sum.elim (fun d => lowLift T (span (ZMod p) {d})) (fun φ => T.inducedMap.toFiltration3 (functionalElement D η l G φ.1)) τ =
      if τ.isLeft then lowLift T (τ.sub2 d₀) else mappedLift T d₀ (τ.sub2 d₀) ⊞₂ mappedCorrection T D η l d₀
  | .inl _, _ => rfl
  | .inr φ, hφ => map_functional_eq_corrected_kernel T h hG φ.2 hφ

theorem matrixDimInvariant_lifted_tags : MatrixDimInvariant (Sum.elim (fun d => lowLift T (span (ZMod p) {d})) fun φ => T.inducedMap.toFiltration3 (functionalElement D η l G φ.1))
    (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  let g₀ : finitaryLinearGroup (ZMod p) := ⟨g.1, g.2⟩
  obtain ⟨d₀, ⟨in₁, in₂⟩, below⟩ := (((finitaryLinearGroup.eventually_supportedOn g₀).and (finitaryLinearGroup.eventually_supportedOn g₀⁻¹)).and
    (eventually_all.2 fun i => (Tag.eventually_supportedBelow (a i)).and (Tag.eventually_supportedBelow (Tag.move g (a i))))).exists
  obtain ⟨reduction, -, hReduceEq, lift⟩ := exists_surjective_group_reduction (p := p) (n := j)
  obtain ⟨g₁, e, hg₁⟩ := lift g₀ d₀ in₁
  have hReduceComm : ∀ v, g.1 (reduceCoeffs v) = reduceCoeffs (g₁.1 v) := fun v => by rw [← hReduceEq, e]
  have mapA : (firstCoordsSubmodule p d₀).map g.1.toLinearMap = firstCoordsSubmodule p d₀ := map_firstCoords_eq_of_supported in₁ in₂
  have move := fun i => action_low_and_mapped_lift T h hG hg₁ hReduceComm (below i).1.sub_le_firstCoords (below i).2.sub_le_firstCoords (Tag.sub_move_eq_map mapA (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  simp only [fun i => tag_value_of_supportedBelow T h hG (below i).1, fun i => tag_value_of_supportedBelow T h hG (below i).2, left]
  exact matrixSteps_dim_of_preserving_hom (T.b.hom g₁) (T.b.size2 g₁) (opposite_mapped_full_correction T h hG d₀)
    (action_low_and_mapped_lift T h hG hg₁ hReduceComm le_rfl le_rfl mapA.symm).2 (fun i => (move i).1) (fun i => (move i).2)
    (fun i => ⟨cancelsOnSteps_lowLift T h hG (below i).1.sub_le_firstCoords, cancelsOnSteps_mappedLift T h hG (below i).1.sub_le_firstCoords⟩)
    (fun i => ⟨cancelsOnSteps_lowLift T h hG (below i).2.sub_le_firstCoords, cancelsOnSteps_mappedLift T h hG (below i).2.sub_le_firstCoords⟩) _ t α

theorem opposite_lift_functional_of_ne_zero {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) :
    Filtration2.IsOpposite (lowLift T (span (ZMod p) {d})) (T.inducedMap.toFiltration3 (functionalElement D η l G φ)) := by
  obtain ⟨d₀, h₁, h₂⟩ := ((eventually_mem_firstCoords d).and (eventually_forall_ge_atTop.2 hφ.2)).exists
  have hB := (span_singleton_le_iff_mem _ _).2 h₁
  rw [map_functional_eq_corrected_kernel T h hG hφ h₂]
  refine opposite_corrected_of_complements T h hG hB inf_le_right ?_ (sup_ker_inf_firstCoords_eq hB (mem_span_singleton_self d) hd)
  refine ((disjoint_span_singleton' (by rintro rfl; simp at hd)).2 fun hm => hd ?_).symm.eq_bot
  exact (mem_inf.1 hm).1

theorem lifted_filtration_profile : FiltrationProfile (fun d => lowLift T (span (ZMod p) {d})) fun φ => T.inducedMap.toFiltration3 (functionalElement D η l G φ) := by
  have e₀ := admissible_coordForm (p := p) 0
  have e₁ := admissible_coordForm (p := p) 1
  have s₀ : ∀ i, 2 ≤ i → coordForm2 p 0 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have s₁ : ∀ i, 2 ≤ i → coordForm2 p 1 (Finsupp.single i 1) = 0 := fun i hi => Finsupp.single_eq_of_ne (by omega)
  have m₀ : e p 0 ∈ firstCoordsSubmodule p 2 := basis_mem_firstCoords (by omega)
  have m₁ : e p 1 ∈ firstCoordsSubmodule p 2 := basis_mem_firstCoords (by omega)
  have line : ∀ {v}, v ∈ firstCoordsSubmodule p 2 → span (ZMod p) {v} ≤ firstCoordsSubmodule p 2 := (span_singleton_le_iff_mem _ _).2
  have hSpanInf : ∀ {v : CoordSpace p}, coordForm2 p 0 v ≠ 0 → span (ZMod p) {v} ⊓ span (ZMod p) {e p 1} = ⊥ := fun {v} hWitness => by
    refine ((disjoint_span_singleton' (by rintro rfl; simp at hWitness)).2 fun hm => hWitness ?_).symm.eq_bot
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hm
    simp [coordForm2, e]
  have hBaseVec := hSpanInf (v := e p 0) (by simp [coordForm2, e])
  have sup : ∀ {φ : CoordDual p}, φ (e p 0) ≠ 0 →
      LinearMap.ker φ ⊓ firstCoordsSubmodule p 2 ⊔ LinearMap.ker (coordForm2 p 1) ⊓ firstCoordsSubmodule p 2 = firstCoordsSubmodule p 2 := fun hφ => by
    rw [sup_comm]
    exact sup_ker_inf_firstCoords_eq inf_le_right (v := e p 0) ⟨by simp [coordForm2, e], m₀⟩ hφ
  have hBaseSup := sup (φ := coordForm2 p 0) (by simp [coordForm2, e])
  have hLineRel := gram_lowLift_eq_zero_of_disjoint T h hG (line m₀) (line m₁) hBaseVec
  refine ⟨by simpa using lowLift_bot T h hG, matrixDimInvariant_lifted_tags T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_,
    firstMoment_lowLift_eq_zero T h hG (line m₀), opposite_lift_functional_of_ne_zero T h hG e₀ (by simp [coordForm2, e]), hLineRel, le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_smul_eq hc.isUnit]
  · obtain ⟨d₀, hd⟩ := (eventually_forall_ge_atTop.2 hφ.2).exists
    rw [map_functional_eq_corrected_kernel T h hG hφ hd, map_functional_eq_corrected_kernel T h hG ((admissible_smul_iff hc).2 hφ) (d₀ := d₀) fun i hi => by
      rw [LinearMap.smul_apply, show φ (Finsupp.single i 1) = 0 from hd i hi, _root_.smul_zero],
      LinearMap.ker_smul _ _ hc]
  · simpa only [hLineRel, zero_add] using
      (opposite_lift_functional_of_ne_zero T h hG e₁ (d := e p 1) (by simp [coordForm2, e])).inner_add_inner_nonpos (lowLift T (span (ZMod p) {e p 0}))
  · rw [map_functional_eq_corrected_kernel T h hG e₁ s₁]
    exact gram_low_corrected_nonneg_of_le T h hG ((span_singleton_le_iff_mem _ _).2 ⟨by simp [coordForm2, e], m₀⟩) inf_le_right
  · rw [map_functional_eq_corrected_kernel T h hG e₀ s₀, map_functional_eq_corrected_kernel T h hG e₁ s₁]
    exact gram_corrected_eq_zero_of_sup T h hG inf_le_right inf_le_right hBaseSup
  · rw [lowLift_box_of_disjoint T h hG (line (add_mem m₀ m₁)) (line m₁) (hSpanInf (by simp [coordForm2, e])),
      lowLift_box_of_disjoint T h hG (line m₀) (line m₁) hBaseVec, span_add_sup_span_eq]
  · rw [map_functional_eq_corrected_kernel T h hG e₀ s₀, map_functional_eq_corrected_kernel T h hG e₁ s₁, map_functional_eq_corrected_kernel T h hG admissible_coordForm_zero_add_one (d₀ := 2) fun i hi => by
      rw [LinearMap.add_apply, s₀ i hi, s₁ i hi, add_zero], box_corrected_lifts_eq_sup_inf T h hG inf_le_right inf_le_right,
      box_corrected_lifts_eq_sup_inf T h hG inf_le_right inf_le_right, hBaseSup, sup (by simp [coordForm2, e])]
    congr 5
    ext v
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, -⟩ <;> simp_all

end AuxiliaryTheory.PrimeCoordinates.FiltrationProfiles
