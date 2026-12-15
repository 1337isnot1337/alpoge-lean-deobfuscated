/- Reading edition
Constructs a model on zero-height points of an isometric action, proving continuity and
Lipschitz bounds for associated functions and verifying the required compatibility and
truncation properties.
-/

module
public import P.Auxiliary.G.GramPreservingConeEmbeddings

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory
open MetricCone

namespace IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem continuous_nu : Continuous v.nu2 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
    simpa using (v.center_properties y y').1.trans (Filtration2.dist_truncation_le v.mass_eq_one y y')).continuous

theorem abs_coord_sub_le_dist_mul (y y' : Filtration2 𝔏) {n} (hn : v.volume3 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n ImportedChain.o := by
  have key := (v.center_properties y y').2.2.2.2 n ImportedChain.o hn v.height_origin
  simp only [v.busemann_origin, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (Filtration2.dist_truncation_le v.mass_eq_one y y') dist_nonneg)

theorem continuous_coord {n} (hn : v.volume3 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n ImportedChain.o) fun y y' => by
    simpa only [Real.dist_eq, mul_comm] using v.abs_coord_sub_le_dist_mul y y' hn).continuous
end IndexSet

namespace EffectiveMixedShimuraModelForm.FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {u : ℕ → ℕ} (P : S.d.ConeLimitData R.U u S.lam)

abbrev ZeroHeightPoints : Type := {n ∈ P.v.B | P.v.volume3 n = 0}

theorem mv_mem_zeroHeight (g : ProjectiveVarieties2) (n : ZeroHeightPoints P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.volume3 n = 0} :=
  ⟨P.map_mem_base g _ n.2.1, (P.volumeCompat g _).trans n.2.2⟩

instance : MulAction ProjectiveVarieties2 (ZeroHeightPoints P) where
  smul g n := ⟨P.mv g n.1, mv_mem_zeroHeight P g n⟩
  one_smul n := Subtype.ext (by show P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by show P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ProjectiveVarieties2 (ZeroHeightPoints P) :=
  ⟨fun g => Isometry.of_dist_eq fun n m => (P.mv g).dist_eq n.1 m.1⟩

def zeroHeightModel (ι : S.X → Filtration2 P.𝔏) : S.CATZeroModel :=
  haveI := P.v.volume_level_set_convex.filtration_box_structure
  { B := ZeroHeightPoints P
    ν := fun x => ⟨P.v.nu2 (ι x), P.v.center_mem _, (P.v.center_properties (ι x) (ι x)).2.1⟩
    busemannSlope := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → Filtration2 P.𝔏} (h : PreservesGram ι) (center2 : ∀ x, (ι x).center2 = ι x)
  (val : ∀ (x : S.X) c y, S.DegreeCompatible y x.1 → S.A.UniformlyBounded S.lam c y → ι x = P.cls y)

include h center2 val in
theorem zeroHeightModel_boxEstimates : (zeroHeightModel P ι).BoxEstimates := by
  have hContIota : Continuous ι := (Isometry.of_dist_eq h.dist_eq3).continuous
  have rank_bound_fin {x : S.X} {c y} (g : ProjectiveVarieties2) (hy : S.DegreeCompatible y x.1) (sl : S.A.UniformlyBounded S.lam c y) :
      ι (g • x) = P.cls fun i => S.A.toEquivariantModel.modularAction (g i) (y i) :=
    val (g • x) c _ (DegreeCompatible.modularAction hy g).1 (LimitPoint.uniformlyBounded_modularAction sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine eq_of_eq_on_bounded_reps (f := fun x => P.v.nu2 (ι (g • x))) (g := fun x => P.mv g (P.v.nu2 (ι x)))
      (P.v.continuous_nu.comp (hContIota.comp (isometry_smul2 g).continuous))
      ((P.mv g).continuous.comp (P.v.continuous_nu.comp hContIota)) (fun x c y hy sl => ?_) x
    simp only [rank_bound_fin g hy sl, val x c y hy sl, P.nu_action c y g sl]
  · show dist (P.v.nu2 (ι x)) (P.v.nu2 (ι y)) ≤ dist x y
    exact (P.v.center_properties _ _).1.trans_eq (by rw [center2, center2, h.dist_eq3])
  · show dist (P.v.nu2 (ι x)) (P.v.nu2 (ι 0)) = norm2 x
    rw [h.topPath, P.v.center_zero, P.v.dist_center_origin, center2, h.norm2]
  · have key := P.v.busemann_regular (ι x) p.1 q.1 t ht
    rwa [← P.v.volume_level_set_convex.coe_geodesic p q ht] at key
  · show P.v.b (ι x) (P.v.nu2 (ι 0)) = 0
    rw [h.topPath, P.v.center_zero, P.v.busemann_origin]
  · show P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.busemann_smul_shift t 0, Filtration2.translate_zero]
  · refine eq_of_eq_on_bounded_reps (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuous_coord ((P.volumeCompat g _).trans p.2.2)).comp (hContIota.comp (isometry_smul2 g).continuous))
      ((P.v.continuous_coord p.2.2).comp hContIota) (fun x c y hy sl => ?_) x
    simp only [rank_bound_fin g hy sl, val x c y hy sl, P.pairing_action_invariant c y g p.1 sl]
  · have key := le_of_abs_le ((P.v.center_properties (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2)
    rwa [center2, center2, h.dist_eq3] at key
  · have key := (P.v.inner_le_busemann (ι x) (ι z)).1
    rwa [center2, center2, h.pairing2] at key
  · have key := (P.v.inner_le_busemann (ι x) (ι x)).2 p.1 p.2.2
    show dist p.1 (P.v.nu2 (ι x)) ^ 2 ≤ dist p.1 (P.v.nu2 (ι 0)) ^ 2 + norm2 x ^ 2 - 2 * P.v.b (ι x) p.1
    rw [center2] at key
    rwa [h.topPath, P.v.center_zero, ← h.norm2]

private theorem DegreeCompatible.exists_truncated_compatible {x : S.ambientCone} {y : ℕ → S.A.M.F} (hy : S.DegreeCompatible y x) {ρ : ℕ → ℕ} {c : ℝ}
    (ev : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (ρ i) ∧ (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ w, S.DegreeCompatible w x ∧ (∀ i, LocalModels.IsIntegerStep (w i) (min (ρ i) (⌈c⌉₊ * S.lam i))) ∧ S.A.UniformlyBounded S.lam ⌈c⌉₊ w ∧
      ∀ᶠ i in (R.U : Filter ℕ), w i = y i ∧ min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := by
  have eq : ∀ᶠ i in (R.U : Filter ℕ), min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := ev.mono fun i hi => by
    refine min_eq_left (Nat.cast_le (α := ℝ).1 ?_)
    push_cast
    exact hi.2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
  obtain ⟨w, hw, lw, swapLabel, targetCoeffs⟩ := hy.refine_uniformlyBounded (ρ := fun i => min (ρ i) (⌈c⌉₊ * S.lam i)) (c := ⌈c⌉₊)
    ((ev.and eq).mono fun i hi => by rw [hi.2]; exact hi.1.1) fun i => min_le_right _ _
  exact ⟨w, hw, lw, swapLabel, targetCoeffs.and eq⟩

include h val in
theorem zeroHeightModel_superadditive : LaurentAndBoxEstimates u (zeroHeightModel P ι) := by
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' ev ht => ?_, fun x z y y' c e hy hy' ev n => ?_⟩
  · obtain ⟨w, hw, lw, swapLabel, targetCoeffs⟩ := hy.exists_truncated_compatible (ev.mono fun i hi => ⟨hi.1, hi.2.2.1⟩)
    obtain ⟨w', hw', lw', hLogW2, hWEq11⟩ := hy'.exists_truncated_compatible (ev.mono fun i hi => ⟨hi.2.1, hi.2.2.2.1⟩)
    let t₁ : ℕ → ℚ := fun i => if 1 ≤ |t i| then t i else 1
    have hEvEq : ∀ᶠ i in (R.U : Filter ℕ), t₁ i = t i := ev.mono fun i hi => by simp [t₁, hi.2.2.2.2]
    have one (i : ℕ) : 1 ≤ |t₁ i| := by
      by_cases hi : 1 ≤ |t i| <;> simp [t₁, hi]
    have lim := P.logLimit ⌈c⌉₊ w w' _ _ t₁ ξ
      (fun J => ⟨(swapLabel J).1, (hLogW2 J).1, lw J, lw' J, min_le_right _ _, min_le_right _ _, one J⟩)
      (ht.congr' (hEvEq.mono fun i hi => by simp only [hi]))
    rw [← val x _ w hw swapLabel, ← val z _ w' hw' hLogW2, ← h.smul] at lim
    refine lim.congr' ((targetCoeffs.and (hWEq11.and hEvEq)).mono fun i hi => ?_)
    simp only [hi.1.1, hi.1.2, hi.2.1.1, hi.2.1.2, hi.2.2]
  · obtain ⟨w, hw, -, swapLabel, targetCoeffs⟩ := hy.refine_uniformlyBounded (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.1) fun _ => le_rfl
    obtain ⟨w', hw', -, hLogW2, hWEq11⟩ := hy'.refine_uniformlyBounded (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.2.1) fun _ => le_rfl
    have key := P.kappaBound c w w' e swapLabel hLogW2
      ((ev.and (targetCoeffs.and hWEq11)).mono fun i hi => by rw [hi.2.1, hi.2.2]; exact hi.1.2.2) n.1 n.2.1 n.2.2
    rwa [← val x c w hw swapLabel, ← val z c w' hw' hLogW2, ← h.box] at key
end EffectiveMixedShimuraModelForm.FinitePlace2

end AuxiliaryTheory
