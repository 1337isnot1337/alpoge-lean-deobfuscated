/- Reading edition
Defines filtrations whose steps all lie in the basic subobjects, shows adapted points and
their discretizations and truncations stay basic, and proves stage‑factor maps and
pairings commute with the modular action.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
import P.Auxiliary.I.IntegratedDegreeLinearityAndIntegrability
import P.Auxiliary.I.IntegratedDegreeOfStepFiltrations
import P.Auxiliary.F.FiltrationSupportAndDensity
import P.Auxiliary.G.GeneratedFamilyFiniteLatticeClosure
import P.ZeroEstimates.I.IntegerStepPlacePairingBound
import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
import P.ZeroEstimates.R.ReductionOfFiltrationOperations
import P.ZeroEstimates.F.FiniteFiltrationLiftIsometry
import P.AuxiliaryBounds.B.BasicValuedFiltrationsOverConeInput

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.StageEquivariance
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace Pairing3

def TakesBasicValues2 {K : Type} [Field K] (W : EquivariantModel K) (y : W.M.F) : Prop := ∀ c, y.step c ∈ W.basicSubs

theorem basic_valued_of_adapted {K : Type} [Field K] {W : EquivariantModel K} {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) : TakesBasicValues2 W (W.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem TakesBasicValues2.discretize {K : Type} [Field K] {W : EquivariantModel K} {y : W.M.F} (h : TakesBasicValues2 W y) (δ θ : ℝ)
    (hδ : 0 < δ) : TakesBasicValues2 W (y.discretize δ θ hδ) :=
  fun a => h _

theorem TakesBasicValues2.truncate2 {K : Type} [Field K] {W : EquivariantModel K} {y : W.M.F} (h : TakesBasicValues2 W y) (R : ℝ≥0) :
    TakesBasicValues2 W (y.truncate2 R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ W.basicSubs
  split_ifs
  · exact W.top_mem_basicSubs
  · exact h a
  · exact W.bot_mem_basicSubs

theorem exists_finite_step_approx2 {K : Type} [Field K] {W : EquivariantModel K} (hm : mass2 (W.M.Sub Unit) = 1) {y : W.M.F}
    (h : TakesBasicValues2 W y) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' : W.M.F, (Set.range y'.step).Finite ∧ TakesBasicValues2 W y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (Filtration2.tendsto_dist_truncate (y.discretize (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.discretize (ε / 2) 0 hδ).truncate2 n, Filtration2.discretize_truncate_finite_range y 0 hδ n, (h.discretize _ _ _).truncate2 _, ?_⟩
  have h1 : dist y (y.discretize (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using Filtration2.dist_discretize_le (θ := 0) hδ y
  calc dist y ((y.discretize (ε / 2) 0 hδ).truncate2 n)
      ≤ dist y (y.discretize (ε / 2) 0 hδ) + dist (y.discretize (ε / 2) 0 hδ) ((y.discretize (ε / 2) 0 hδ).truncate2 n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end Pairing3

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) (p : Place2 L) {y z : h.W.M.F}

theorem lub_map_modular_action (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    (h.stageFactor p).lubMap (h.W.modularAction g y) = (h.localAction p).actOnChains g ((h.stageFactor p).lubMap y) := by
  have hStepFinite : (Set.range (h.W.modularAction g y).step).Finite := by
    have e : Set.range (h.W.modularAction g y).step = (fun S => (h.W.act.hom g).app Unit S) '' Set.range y.step := by
      ext U; simp [h.W.actOn_step]
    rw [e]; exact hy.image _
  have hu := (h.stageFactor p).lubMapSpec y hy
  have hw := (h.stageFactor p).lubMapSpec _ hStepFinite
  have hTensorPowMem : ∀ (S : h.W.M.Sub Unit) (β : ℝ), (h.matrixBlock p).T.scale2 β ((h.matrixBlock p).placeImage S) ∈ (h.matrixBlock p).T.C Unit :=
    fun S β => (h.matrixBlock p).T.tensorPow_mem β _ ((h.matrixBlock p).pure2 S).1.1
  have key : ∀ β : ℝ, (h.matrixBlock p).T.scale2 (-β) ((h.matrixBlock p).placeImage ((h.W.modularAction g y).step β)) =
      (h.localAction p).app g ((h.matrixBlock p).T.scale2 (-β) ((h.matrixBlock p).placeImage (y.step β))) := by
    intro β
    rw [h.W.actOn_step, ← h.action_frobenius_lift_comm p g]
    exact ((h.localAction p).scale2 g (-β) _ ((h.matrixBlock p).pure2 _).1.1).symm
  set u := ((h.stageFactor p).lubMap y).pt.1 with huDef
  set w := ((h.stageFactor p).lubMap (h.W.modularAction g y)).pt.1 with hwInv
  have hUMem : u ∈ (h.matrixBlock p).T.C Unit := (h.matrixBlock p).T.closure3 Unit ((h.stageFactor p).lubMap y).pt.2
  have hWMem : w ∈ (h.matrixBlock p).T.C Unit := (h.matrixBlock p).T.closure3 Unit ((h.stageFactor p).lubMap (h.W.modularAction g y)).pt.2
  have hWLeAction : w ≤ (h.localAction p).app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show (h.matrixBlock p).T.scale2 (-β) ((h.matrixBlock p).placeImage ((h.W.modularAction g y).step β)) ≤ _
    rw [key, (h.localAction p).app_le_app_iff g (hTensorPowMem _ _) hUMem]
    exact hu.1 ⟨β, rfl⟩
  have hInvActionMem : (h.localAction p).app g⁻¹ w ∈ (h.matrixBlock p).T.C Unit := (h.localAction p).mem g⁻¹ _ hWMem
  have hActionLeW : (h.localAction p).app g u ≤ w := by
    have e := (h.localAction p).app_inv_app g hWMem
    have : u ≤ (h.localAction p).app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show (h.matrixBlock p).T.scale2 (-β) ((h.matrixBlock p).placeImage (y.step β)) ≤ _
      rw [← (h.localAction p).app_le_app_iff g (hTensorPowMem _ _) hInvActionMem, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact ((h.localAction p).app_le_app_iff g hUMem hInvActionMem).2 this
  have heq : w = (h.localAction p).app g u := le_antisymm hWLeAction hActionLeW
  exact ImportedChain.ext (Subtype.ext heq)

theorem nu_and_pairing_equivariant (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) (n : (h.stageFactor p).T.toMeasuredLattice.X) :
    (h.stageFactor p).nu2 (h.W.modularAction g y) = (h.localAction p).actOnChains g ((h.stageFactor p).nu2 y) ∧
      (h.stageFactor p).b (h.W.modularAction g y) ((h.localAction p).actOnChains g n) = (h.stageFactor p).b y n := by
  refine (h.stageFactor p).center_equivariant ((h.localAction p).actOnChains g) ((h.localAction p).isometry_actOnChains g) (h.W.modularAction g)
    (h.W.isometry_actOn g).continuous (fun ξ y => h.W.actOn_smul g ξ y) (fun y => ?_)
    (fun y hy => lub_map_modular_action h p g y hy) y n
  show h.W.modularAction g (y.translate2 (-y.mean2)) = (h.W.modularAction g y).translate2 (-(h.W.modularAction g y).mean2)
  rw [h.W.actOn_shift, h.W.degree_actOn]

theorem nu_action (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) :
    (h.stageFactor p).nu2 (h.W.modularAction g y) = (h.localAction p).actOnChains g ((h.stageFactor p).nu2 y) :=
  (nu_and_pairing_equivariant h p g y ImportedChain.o).1

theorem pairing_action_invariant (g : finiteRenamingGroup CoordSlot) (z : h.W.M.F) (n : (h.stageFactor p).T.toMeasuredLattice.X) :
    (h.stageFactor p).b (h.W.modularAction g z) ((h.localAction p).actOnChains g n) = (h.stageFactor p).b z n :=
  (nu_and_pairing_equivariant h p g z n).2

theorem dist_nu_eq_dist_centered {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) :
    dist ((h.stageFactor p).nu2 (h.W.F x)) ((h.stageFactor p).nu2 (h.W.F x')) = dist (h.W.F x).center2 (h.W.F x').center2 := by
  set v := h.stageFactor p with hWitness
  have hex : ∀ {a b : h.W.M.F}, Pairing3.TakesBasicValues2 h.W a → Pairing3.TakesBasicValues2 h.W b → ∀ c c',
      v.placeImage (a.step c ⊔ b.step c') = v.placeImage (a.step c) ⊔ v.placeImage (b.step c') := by
    intro a b ha hb c c'
    exact h.frobenius_sup p _ (ha c) _ (hb c')
  have ha : Pairing3.TakesBasicValues2 h.W (h.W.F x).center2 := fun c => Pairing3.basic_valued_of_adapted hx _
  have hb : Pairing3.TakesBasicValues2 h.W (h.W.F x').center2 := fun c => Pairing3.basic_valued_of_adapted hx' _
  show dist (v.lubMap (h.W.F x).center2) (v.lubMap (h.W.F x').center2) = _
  have hLubMapDistLe : ∀ y z : h.W.M.F, dist (v.lubMap y) (v.lubMap z) ≤ dist y z := fun y z => by
    simpa using v.lipschitz_map2.dist_le_mul y z
  refine le_antisymm (hLubMapDistLe _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, hAApprox⟩ := Pairing3.exists_finite_step_approx2 v.mass_eq_one ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, hBApprox⟩ := Pairing3.exists_finite_step_approx2 v.mass_eq_one hb (ε := ε / 4) (by positivity)
  have e := CenteredFiltrations.dist_lub_map_eq_of_lift_sup v fa fb (hex pa pb)
  have l1 := hLubMapDistLe (h.W.F x).center2 a'
  have hCenteredBPrime := hLubMapDistLe (h.W.F x').center2 b'
  have t1 := dist_triangle4 (h.W.F x).center2 a' b' (h.W.F x').center2
  have t2 := dist_triangle4 (v.lubMap a') (v.lubMap (h.W.F x).center2) (v.lubMap (h.W.F x').center2) (v.lubMap b')
  have c1 := dist_comm (v.lubMap a') (v.lubMap (h.W.F x).center2)
  have c2 := dist_comm b' (h.W.F x').center2
  linarith

theorem gram_centered_le_pairing (y z : h.W.M.F) : pairing2 y.center2 z.center2 ≤ (h.stageFactor p).b y ((h.stageFactor p).nu2 z) :=
  ((h.stageFactor p).inner_le_busemann y z).1

theorem gram_centered_le_reduce (y z : h.W.M.F) : pairing2 y.center2 z.center2 ≤ pairing2 (h.restrictValue p y).center2 (h.restrictValue p z).center2 := by
  have e := ReductionData6.inner_le_inner_reduce (h.res p) y.center2 z.center2
  rw [ReductionData6.reduce_centered, ReductionData6.reduce_centered] at e
  exact e

end ZeroEstimates.Field.StageEquivariance
