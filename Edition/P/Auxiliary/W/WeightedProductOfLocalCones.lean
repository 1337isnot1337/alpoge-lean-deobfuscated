/- Reading edition
Weights the ℓ² product of zero-height CAT(0) spaces over primes ℓ dividing m by
rescaling distances by √(logRatio m ℓ / m.factorization ℓ). Constructs basePoint,
centeredLift and the pairing b, and proves TargetAxioms for productConeData when 2 ≤ m.
-/

module

public import P.Auxiliary.U.UltralimitOfTargetData
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ProductConeConstruction
open AdmissibleModelData (primeFactorFinset)

def logRatio (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem logWeight_nonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ logRatio m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem factorization_pos {m : ℕ} (ℓ : primeFactorFinset m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)

theorem logWeight_pos {m : ℕ} (ℓ : primeFactorFinset m) : 0 < logRatio m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))

theorem sum_logWeight_mul_factorization {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : primeFactorFinset m, logRatio m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (primeFactorFinset m) fun ℓ => logRatio m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

def primeDistanceScale {m : ℕ} (ℓ : primeFactorFinset m) : {c : ℝ // 0 < c} :=
  ⟨√(logRatio m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (logWeight_pos ℓ) (factorization_pos ℓ))⟩

variable (A : ArithmeticModel)
abbrev ZeroHeightSpace (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).relativeVolume n = 0}
instance (ℓ : Nat.Primes) : CompleteCATZeroSpace (ZeroHeightSpace A ℓ) := (A.pl ℓ).zeroHeight_closed_convex.toCompleteCATZeroSpace
def WeightedProductSpace (m : ℕ) : Type := PiLp 2 fun ℓ : primeFactorFinset m => RescaledSpace (primeDistanceScale ℓ)
    (ZeroHeightSpace A ℓ.1)
instance (m : ℕ) : MetricSpace (WeightedProductSpace A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : primeFactorFinset m => RescaledSpace (primeDistanceScale ℓ) (ZeroHeightSpace A ℓ.1)))
instance (m : ℕ) : CompleteCATZeroSpace (WeightedProductSpace A m) :=
  inferInstanceAs (CompleteCATZeroSpace (PiLp 2 fun ℓ : primeFactorFinset m => RescaledSpace (primeDistanceScale ℓ)
      (ZeroHeightSpace A ℓ.1)))

namespace WeightedProductSpace
variable {A} {m : ℕ}
def coord2 (p : WeightedProductSpace A m) (ℓ : primeFactorFinset m) : A.X ℓ.1 := (show ZeroHeightSpace A ℓ.1 from WithLp.ofLp p ℓ).1
theorem height_coord (p : WeightedProductSpace A m) (ℓ : primeFactorFinset m) : (A.pl ℓ.1).relativeVolume (p.coord2 ℓ) = 0 :=
  (show ZeroHeightSpace A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem mem_zeroHeight {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).relativeVolume n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).relativeVolume n = 0} := ⟨A.pl_B_eq_univ ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : primeFactorFinset m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).relativeVolume (n ℓ) = 0) : WeightedProductSpace A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, mem_zeroHeight (h ℓ)⟩ : ZeroHeightSpace A ℓ.1)
@[simp] theorem coord_mk (n : ∀ ℓ : primeFactorFinset m, A.X ℓ.1) (h) (ℓ : primeFactorFinset m) : (mk n h).coord2 ℓ = n ℓ := rfl
theorem ext {p q : WeightedProductSpace A m} (h : ∀ ℓ, p.coord2 ℓ = q.coord2 ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)

theorem dist_sq_eq_weighted_sum (p q : WeightedProductSpace A m) :
    dist p q ^ 2 = ∑ ℓ : primeFactorFinset m, logRatio m ℓ.1 / m.factorization ℓ.1 * dist (p.coord2 ℓ) (q.coord2 ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le, ← mul_pow]
  rfl

theorem coord_geodesic (p q : WeightedProductSpace A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : primeFactorFinset m) :
    (CompleteCATZeroSpace.interp p q t).coord2 ℓ = CompleteCATZeroSpace.interp (p.coord2 ℓ) (q.coord2 ℓ) t :=
  (congrArg Subtype.val ((CompleteCATZeroSpace.geodesic_piLp_apply p q ht ℓ).trans
    (CompleteCATZeroSpace.geodesic_rescaled (primeDistanceScale ℓ) (X := ZeroHeightSpace A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).zeroHeight_closed_convex.coe_geodesic _ _ ht)

theorem weighted_dist_sum_le (hm : 2 ≤ m) (p q : WeightedProductSpace A m) :
    ∑ ℓ : primeFactorFinset m, logRatio m ℓ.1 * dist (p.coord2 ℓ) (q.coord2 ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq_weighted_sum, ← one_mul (∑ ℓ : primeFactorFinset m, logRatio m ℓ.1 / m.factorization ℓ.1 * _),
      ← sum_logWeight_mul_factorization hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(factorization_pos ℓ).ne']

def actOnPoint (g : finiteRenamingGroup) (p : WeightedProductSpace A m) : WeightedProductSpace A m :=
  mk (fun ℓ => g • p.coord2 ℓ) fun ℓ => (A.height_smul_origin_fixed ℓ.1 g _).1.trans (p.height_coord ℓ)
theorem actOn_one (p : WeightedProductSpace A m) : actOnPoint 1 p = p := ext fun ℓ => one_smul _ (p.coord2 ℓ)
theorem actOn_mul (g h : finiteRenamingGroup) (p : WeightedProductSpace A m) : actOnPoint (g * h) p =
    actOnPoint g (actOnPoint h p) := ext fun ℓ => mul_smul g h (p.coord2 ℓ)
instance : MulAction finiteRenamingGroup (WeightedProductSpace A m) where
  smul := actOnPoint
  one_smul := actOn_one
  mul_smul := actOn_mul
@[simp] theorem coord_smul (g : finiteRenamingGroup) (p : WeightedProductSpace A m) (ℓ : primeFactorFinset m) :
    (g • p).coord2 ℓ = g • p.coord2 ℓ := rfl
theorem isometry_smul3 (g : finiteRenamingGroup) : Isometry fun p : WeightedProductSpace A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_weighted_sum, dist_sq_eq_weighted_sum]
  simp only [coord_smul, dist_smul]
instance : IsIsometricSMul finiteRenamingGroup (WeightedProductSpace A m) := ⟨isometry_smul3⟩
def basePoint : WeightedProductSpace A m := mk (fun _ => IntegrableChain.o) fun ℓ => (A.pl ℓ.1).height_origin
theorem smul_base (g : finiteRenamingGroup) : g • (basePoint : WeightedProductSpace A m) = basePoint :=
    ext fun ℓ => (A.height_smul_origin_fixed ℓ.1 g IntegrableChain.o).2
def centeredLift (y : A.M.F) : WeightedProductSpace A m :=
  mk (fun ℓ => (A.pl ℓ.1).centeredLift ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).centeredLift_bounds _ 0).2.1
def b (y : A.M.F) (p : WeightedProductSpace A m) : ℝ := ∑ ℓ : primeFactorFinset m, logRatio m ℓ.1 * (A.pl ℓ.1).b y (p.coord2 ℓ)

variable (hm : 2 ≤ m)

private theorem localPairing_smul (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).busemann_smul_shift t 0, Filtration2.translate_zero]

include hm in
private theorem sum_weighted_sq (a : ℝ) :
    ∑ ℓ : primeFactorFinset m, logRatio m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← sum_logWeight_mul_factorization hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(factorization_pos ℓ).ne']

include hm in
private theorem dist_nu_le (y y' : A.M.F) : dist (centeredLift y : WeightedProductSpace A m) (centeredLift y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq_weighted_sum, ← sum_weighted_sq hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le
  exact (((A.pl ℓ.1).centeredLift_bounds _ _).1.trans (Filtration2.dist_centerByFirstMoment_le (A.pl ℓ.1).mass_eq_one _ _)).trans_eq
      (MetricCone.dist_smul_smul _ y y')

include hm in
private theorem dist_proj_base (y : A.M.F) : dist (centeredLift y : WeightedProductSpace A m) basePoint = MetricCone.norm2 y.centerByFirstMoment := by
  rw [← sq_eq_sq₀ dist_nonneg (MetricCone.normOf_nonneg _), dist_sq_eq_weighted_sum, ← sum_weighted_sq hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [centeredLift, basePoint, coord_mk, FiltrationPlace.dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul,
      MetricCone.normOf_smul, NNReal.coe_natCast]

include hm in
private theorem busemann_four_point_le (y y' : A.M.F) (p q : WeightedProductSpace A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_dist_sum_le hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (logWeight_nonneg _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).centeredLift_bounds y y').2.2.2.2 _ _ (p.height_coord ℓ) (q.height_coord ℓ))).trans
    (mul_le_mul_of_nonneg_right (Filtration2.dist_centerByFirstMoment_le (A.pl ℓ.1).mass_eq_one _ _) dist_nonneg)

include hm in
private theorem gramLe (y z : A.M.F) : MetricCone.pairing2 y.centerByFirstMoment z.centerByFirstMoment ≤ b y (centeredLift z : WeightedProductSpace A m) := by
  rw [← one_mul (MetricCone.pairing2 _ _), ← sum_logWeight_mul_factorization hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hInnerLe2 := ((A.pl ℓ.1).inner_le_busemann y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [Filtration2.centerByFirstMoment_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at hInnerLe2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hInnerLe2 (logWeight_nonneg _ _)

include hm in
private theorem dist_proj_sq_le2 (y : A.M.F) (p : WeightedProductSpace A m) :
    dist p (centeredLift y) ^ 2 ≤ dist p basePoint ^ 2 + MetricCone.norm2 y ^ 2 - 2 * b y p := by
  rw [dist_sq_eq_weighted_sum, dist_sq_eq_weighted_sum, ← sum_weighted_sq hm (MetricCone.norm2 y),
      b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hDistSqLe := ((A.pl ℓ.1).inner_le_busemann ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.height_coord ℓ)
  have hNormSqBound := pow_le_pow_left₀ (MetricCone.normOf_nonneg _)
    (Filtration2.norm_centerByFirstMoment_le (A.pl ℓ.1).mass_eq_one ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [localPairing_smul, NNReal.coe_natCast] at hDistSqLe
  rw [MetricCone.normOf_smul, NNReal.coe_natCast] at hNormSqBound
  refine (mul_le_mul_of_nonneg_left (hDistSqLe.trans (sub_le_sub_right (add_le_add_right hNormSqBound _) _))
    (div_pos (logWeight_pos ℓ) (factorization_pos ℓ)).le).trans_eq ?_
  simp only [basePoint, coord_mk]
  field_simp [(factorization_pos ℓ).ne']

private theorem placeData_actOn (g : finiteRenamingGroup) (y : A.M.F) : (centeredLift (g • y) : WeightedProductSpace A m) =
    g • centeredLift y := ext fun ℓ => by
  refine Eq.trans ?_ (A.placeData_actOn ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 IntegrableChain.o).1
  rw [EquivariantModel.actOn_smul]
  rfl

private theorem geodesicConcave_busemann (y : A.M.F) : CompleteCATZeroSpace.isGeodesicConcave (b y : WeightedProductSpace A m →
    ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, coord_geodesic _ _ ht, mul_left_comm _ (logRatio m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).geodesicConcave_busemann y _ _ t ht) (logWeight_nonneg _ _)

private theorem busemann_base (y : A.M.F) : b y (basePoint : WeightedProductSpace A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).busemann_origin y)

private theorem busemann_smul (t : ℝ≥0) (y : A.M.F) (p : WeightedProductSpace A m) : b (t • y) p = t * b y p := by
  simp only [b, localPairing_smul, Finset.mul_sum, mul_left_comm]

private theorem invariant_pairing (g : finiteRenamingGroup) (y : A.M.F) (p : WeightedProductSpace A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.placeData_actOn ℓ.1 g 0 y _).2
end WeightedProductSpace

def productConeData (m : ℕ) : TargetData A :=
  { P := WeightedProductSpace A m, o := .basePoint, fixesBase := WeightedProductSpace.smul_base, ν :=
      WeightedProductSpace.centeredLift, b := WeightedProductSpace.b }

theorem productData_valid {m : ℕ} (hm : 2 ≤ m) : (productConeData A m).TargetAxioms where
  lift_equivariant := WeightedProductSpace.placeData_actOn
  dist_lift_le := WeightedProductSpace.dist_nu_le hm
  dist_lift_base := WeightedProductSpace.dist_proj_base hm
  geodesicConcave_busemann := WeightedProductSpace.geodesicConcave_busemann
  busemann_base := WeightedProductSpace.busemann_base (A := A) (m := m)
  busemann_smul := WeightedProductSpace.busemann_smul
  busemann_invariant := WeightedProductSpace.invariant_pairing
  busemann_four_point_le := WeightedProductSpace.busemann_four_point_le hm
  gramLe := WeightedProductSpace.gramLe hm
  dist_sq_le := WeightedProductSpace.dist_proj_sq_le2 hm

end AuxiliaryTheory.GrowthScaleModels.ProductConeConstruction
