/- Reading edition
Proves Lipschitz bounds for centered lifts and zero-height Busemann coordinates. If a
Gram-preserving map agrees with the prescribed classes on bounded representatives, the zero-height
model satisfies Laurent and box estimates. Pointwise centering also gives the cone axioms.
-/

module

public import P.Auxiliary.G.GramPreservingFiltrationEmbeddings

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory
open MetricCone

namespace FiltrationPlace
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : FiltrationPlace 𝔏)

theorem continuous_nu : Continuous v.centeredLift :=
  (LipschitzWith.mk_one fun y y' => (v.centeredLift_bounds y y').1.trans (Filtration2.dist_centerByFirstMoment_le v.mass_eq_one y y')).continuous

theorem abs_coord_sub_le_dist_mul (y y' : Filtration2 𝔏) {n} (hn : v.relativeVolume n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n IntegrableChain.o := by
  have h := (v.centeredLift_bounds y y').2.2.2.2 n IntegrableChain.o hn v.height_origin
  rw [v.busemann_origin, v.busemann_origin, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Filtration2.dist_centerByFirstMoment_le v.mass_eq_one y y') dist_nonneg)

theorem continuous_coord {n} (hn : v.relativeVolume n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n IntegrableChain.o) fun y y' =>
    (v.abs_coord_sub_le_dist_mul y y' hn).trans_eq (mul_comm _ _)).continuous
end FiltrationPlace

namespace GrowthScaleModels.AdmissibleModelData
variable {R : GrowthScale} {S : AdmissibleModelData R} {u : ℕ → ℕ} (P : S.d.ConeLimitData R.U u S.lam)

abbrev ZeroHeightPoints : Type := {n ∈ P.v.B | P.v.relativeVolume n = 0}

theorem mv_mem_zeroHeight (g : FiniteRenamingSequence) (n : ZeroHeightPoints P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.relativeVolume n = 0} :=
  ⟨P.map_mem_base g _ n.2.1, (P.volumeCompat g _).trans n.2.2⟩

instance : MulAction FiniteRenamingSequence (ZeroHeightPoints P) where
  smul g n := ⟨P.mv g n.1, mv_mem_zeroHeight P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul FiniteRenamingSequence (ZeroHeightPoints P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def zeroHeightModel (ι : S.X → Filtration2 P.𝔏) : S.CATZeroModel :=
  haveI := P.v.zeroHeight_closed_convex.toCompleteCATZeroSpace
  { B := ZeroHeightPoints P
    ν := fun x => ⟨P.v.centeredLift (ι x), P.v.centeredLift_mem_B _, (P.v.centeredLift_bounds (ι x) (ι x)).2.1⟩
    busemannSlope := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → Filtration2 P.𝔏} (h : PreservesGram ι) (hCentered : ∀ x, (ι x).centerByFirstMoment = ι x)
  (val : ∀ (x : S.X) c y, S.IsAdmissibleRep y x.1 → S.A.UniformlyBounded S.lam c y → ι x = P.cls y)

include h hCentered val in
theorem zeroHeightModel_coneAxioms : (zeroHeightModel P ι).ConeAxioms := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.dist_eq3).continuous
  have base : ((zeroHeightModel P ι).ν 0).1 = IntegrableChain.o := by
    change P.v.centeredLift (ι 0) = IntegrableChain.o
    rw [h.map_zero, P.v.centeredLift_zero]
  have hAction3 : ∀ (g : FiniteRenamingSequence) (x : S.X) c y, S.IsAdmissibleRep y x.1 → S.A.UniformlyBounded S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toEquivariantModel.actOn (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.rename g).1 (UniformStepBounds.uniformlyBounded_actOn sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine eq_of_eq_on_bounded_reps (f := fun x => P.v.centeredLift (ι (g • x))) (g := fun x => P.mv g (P.v.centeredLift (ι x)))
      (P.v.continuous_nu.comp (cont.comp (isometry_smul2 g).continuous))
      ((P.mv g).continuous.comp (P.v.continuous_nu.comp cont)) (fun x c y hy sl => ?_) x
    rw [hAction3 g x c y hy sl, val x c y hy sl, P.nu_action c y g sl]
  · exact (P.v.centeredLift_bounds (ι x) (ι y)).1.trans_eq (by rw [hCentered, hCentered, h.dist_eq3])
  · change dist (P.v.centeredLift (ι x)) ((zeroHeightModel P ι).ν 0).1 = _
    rw [base, P.v.dist_centeredLift_origin, hCentered, h.norm2]
  · have := P.v.geodesicConcave_busemann (ι x) p.1 q.1 t ht
    rwa [← P.v.zeroHeight_closed_convex.coe_geodesic p q ht] at this
  · change P.v.b (ι x) ((zeroHeightModel P ι).ν 0).1 = 0
    rw [base, P.v.busemann_origin]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.busemann_smul_shift t 0, Filtration2.translate_zero]
  · refine eq_of_eq_on_bounded_reps (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuous_coord (g • p).2.2).comp (cont.comp (isometry_smul2 g).continuous))
      ((P.v.continuous_coord p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [hAction3 g x c y hy sl, val x c y hy sl, P.pairing_action_invariant c y g _ sl]
  · have := (P.v.centeredLift_bounds (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [hCentered, hCentered, h.dist_eq3] at this
    exact (le_abs_self _).trans this
  · have := (P.v.inner_le_busemann (ι x) (ι z)).1
    rwa [hCentered, hCentered, h.pairing2] at this
  · have := (P.v.inner_le_busemann (ι x) (ι x)).2 p.1 p.2.2
    rwa [hCentered, h.norm2, ← base] at this

include h val in
theorem zeroHeightModel_laurentAndBoxEstimates : LaurentAndBoxEstimates u (zeroHeightModel P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, hwBound, sl, e⟩ := hy.refine_uniformlyBounded (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', hwPrimeBound, sl', e'⟩ := hy'.refine_uniformlyBounded (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.logLimit ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, hwBound i, hwPrimeBound i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.centeredLift (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.refine_uniformlyBounded (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.refine_uniformlyBounded (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (x ⊞ z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.kappaBound c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end GrowthScaleModels.AdmissibleModelData

end AuxiliaryTheory
