/- Reading edition
Defines a CAT(0) weighted ℓ² product of zero-height local points over prime factors, with
isometric group action and a scaled germ valuation pairing, and verifies it satisfies the
box estimates.
-/

module

public import P.Auxiliary.U.UltralimitConeConstruction
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.weightData2
open FinitePlace2 (supportFunction)

def logRatio (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem logWeight_nonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ logRatio m ℓ := by
  unfold logRatio; positivity
theorem factorization_pos {m : ℕ} (ℓ : supportFunction m) : (0 : ℝ) < m.factorization ℓ.1 :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
    ((Nat.support_factorization m).symm ▸ Finset.mem_subtype.1 ℓ.2)))
theorem logWeight_pos {m : ℕ} (ℓ : supportFunction m) : 0 < logRatio m ℓ.1 :=
  div_pos (Real.log_pos (Nat.one_lt_cast.2 ℓ.1.2.one_lt)) (Real.log_pos (Nat.one_lt_cast.2
    (ℓ.1.2.one_lt.trans_le (Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)))))
theorem sum_logWeight_mul_factorization {m : ℕ} (hm : 2 ≤ m) :
    ∑ ℓ : supportFunction m, logRatio m ℓ.1 * m.factorization ℓ.1 = 1 := by
  simp only [logRatio, div_mul_eq_mul_div, mul_comm (Real.log _), ← Finset.sum_div,
    div_eq_one_iff_eq (Real.log_pos (Nat.one_lt_cast.2 hm)).ne']
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_coe_sort (supportFunction m) fun ℓ : Nat.Primes => (m.factorization ℓ : ℝ) * Real.log ℓ,
    FinitePlace2.supportFunction]
  exact (Finset.sum_subtype_eq_sum_filter fun p => (m.factorization p : ℝ) * Real.log p).trans
    (by rw [Finset.filter_true_of_mem fun p => Nat.prime_of_mem_primeFactors])
def scale_transfer_props {m : ℕ} (ℓ : supportFunction m) : {c : ℝ // 0 < c} :=
  ⟨√(logRatio m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (logWeight_pos ℓ) (factorization_pos ℓ))⟩

variable (A : ArithmeticModel)
abbrev ZeroLevelBasis (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).volume3 n = 0}
instance (ℓ : Nat.Primes) : CompleteCATZeroSpace (ZeroLevelBasis A ℓ) := (A.pl ℓ).volume_level_set_convex.filtration_box_structure
def WeightedProductSpace (m : ℕ) : Type := PiLp 2 fun ℓ : supportFunction m => RescaledSpace (scale_transfer_props ℓ) (ZeroLevelBasis A ℓ.1)
instance (m : ℕ) : MetricSpace (WeightedProductSpace A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : supportFunction m => RescaledSpace (scale_transfer_props ℓ) (ZeroLevelBasis A ℓ.1)))
instance (m : ℕ) : CompleteCATZeroSpace (WeightedProductSpace A m) :=
  inferInstanceAs (CompleteCATZeroSpace (PiLp 2 fun ℓ : supportFunction m => RescaledSpace (scale_transfer_props ℓ) (ZeroLevelBasis A ℓ.1)))

namespace WeightedProductSpace
variable {A} {m : ℕ}
def coord2 (p : WeightedProductSpace A m) (ℓ : supportFunction m) : A.X ℓ.1 := (show ZeroLevelBasis A ℓ.1 from WithLp.ofLp p ℓ).1
theorem height_coord (p : WeightedProductSpace A m) (ℓ : supportFunction m) : (A.pl ℓ.1).volume3 (p.coord2 ℓ) = 0 :=
  (show ZeroLevelBasis A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem mem_zeroHeight {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).volume3 n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).volume3 n = 0} :=
  ⟨A.shiftEq ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : supportFunction m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).volume3 (n ℓ) = 0) : WeightedProductSpace A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, mem_zeroHeight (h ℓ)⟩ : ZeroLevelBasis A ℓ.1)
@[simp] theorem coord_mk (n : ∀ ℓ : supportFunction m, A.X ℓ.1) (h) (ℓ : supportFunction m) :
    (mk n h).coord2 ℓ = n ℓ := rfl
theorem ext {p q : WeightedProductSpace A m} (h : ∀ ℓ, p.coord2 ℓ = q.coord2 ℓ) : p = q :=
  WithLp.ofLp_injective 2 (funext fun ℓ => Subtype.ext (h ℓ))
theorem dist_sq_eq_integral_shiftOverlap (p q : WeightedProductSpace A m) :
    dist p q ^ 2 =
      ∑ ℓ : supportFunction m, logRatio m ℓ.1 / m.factorization ℓ.1 * dist (p.coord2 ℓ) (q.coord2 ℓ) ^ 2 := by
  refine (congrArg (· ^ 2) (PiLp.dist_eq_sum (by norm_num) p q)).trans ?_
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change (√(logRatio m ℓ.1 / m.factorization ℓ.1) * dist (p.coord2 ℓ) (q.coord2 ℓ)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (div_nonneg (logWeight_nonneg _ _) (factorization_pos ℓ).le)]
theorem coord_geodesic (p q : WeightedProductSpace A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : supportFunction m) :
    (CompleteCATZeroSpace.interp p q t).coord2 ℓ = CompleteCATZeroSpace.interp (p.coord2 ℓ) (q.coord2 ℓ) t :=
  (congrArg Subtype.val (CompleteCATZeroSpace.geodesic_piLp_apply p q ht ℓ)).trans
    ((congrArg Subtype.val (CompleteCATZeroSpace.geodesic_rescaled (scale_transfer_props ℓ)
      (show ZeroLevelBasis A ℓ.1 from WithLp.ofLp p ℓ) (WithLp.ofLp q ℓ) ht)).trans
      ((A.pl ℓ.1).volume_level_set_convex.coe_geodesic _ _ ht))
theorem weighted_dist_sum_le (hm : 2 ≤ m) (p q : WeightedProductSpace A m) :
    ∑ ℓ : supportFunction m, logRatio m ℓ.1 * dist (p.coord2 ℓ) (q.coord2 ℓ) ≤ dist p q := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  have := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun ℓ : supportFunction m =>
    logRatio m ℓ.1 * dist (p.coord2 ℓ) (q.coord2 ℓ)) fun ℓ _ => mul_pos (logWeight_pos ℓ) (factorization_pos ℓ)
  rw [sum_logWeight_mul_factorization hm, div_one] at this
  refine this.trans_eq ((Finset.sum_congr rfl fun ℓ _ => ?_).trans (dist_sq_eq_integral_shiftOverlap p q).symm)
  field_simp [(logWeight_pos ℓ).ne', (factorization_pos ℓ).ne'] <;> ring
def modularAction (g : finiteRenamingGroup) (p : WeightedProductSpace A m) : WeightedProductSpace A m :=
  mk (fun ℓ => g • p.coord2 ℓ) fun ℓ => (A.height_smul_origin_fixed ℓ.1 g _).1.trans (p.height_coord ℓ)
theorem actOn_one (p : WeightedProductSpace A m) : modularAction 1 p = p :=
  WeightedProductSpace.ext fun ℓ => one_smul finiteRenamingGroup (p.coord2 ℓ)
theorem actOn_mul (g h : finiteRenamingGroup) (p : WeightedProductSpace A m) : modularAction (g * h) p = modularAction g (modularAction h p) :=
  WeightedProductSpace.ext fun ℓ => mul_smul g h (p.coord2 ℓ)
instance : MulAction finiteRenamingGroup (WeightedProductSpace A m) where
  smul := modularAction
  one_smul := actOn_one
  mul_smul := actOn_mul
@[simp] theorem coord_smul (g : finiteRenamingGroup) (p : WeightedProductSpace A m) (ℓ : supportFunction m) :
    (g • p).coord2 ℓ = g • p.coord2 ℓ := rfl
theorem isometry_smul3 (g : finiteRenamingGroup) : Isometry fun p : WeightedProductSpace A m => g • p :=
  Isometry.of_dist_eq fun p q => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by simp only [WeightedProductSpace.dist_sq_eq_integral_shiftOverlap, coord_smul, _root_.dist_smul])
instance : IsIsometricSMul finiteRenamingGroup (WeightedProductSpace A m) := ⟨isometry_smul3⟩
def base_proof : WeightedProductSpace A m := mk (fun _ => ImportedChain.o) fun ℓ => (A.pl ℓ.1).height_origin
theorem smul_base (g : finiteRenamingGroup) : g • (base_proof : WeightedProductSpace A m) = base_proof :=
  WeightedProductSpace.ext fun ℓ => (A.height_smul_origin_fixed ℓ.1 g ImportedChain.o).2
def nu2 (y : A.M.F) : WeightedProductSpace A m :=
  mk (fun ℓ => (A.pl ℓ.1).nu2 ((m.factorization ℓ.1 : ℝ≥0) • y))
    fun ℓ => ((A.pl ℓ.1).center_properties _ 0).2.1
def b (y : A.M.F) (p : WeightedProductSpace A m) : ℝ := ∑ ℓ : supportFunction m, logRatio m ℓ.1 * (A.pl ℓ.1).b y (p.coord2 ℓ)

variable (hm : 2 ≤ m)

private theorem localPairing_smul (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).busemann_smul_shift t 0, Filtration2.translate_zero]
include hm in
private theorem sum_weighted_sq (a : ℝ) :
    ∑ ℓ : supportFunction m, logRatio m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← sum_logWeight_mul_factorization hm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ => by field_simp [(factorization_pos ℓ).ne'] <;> ring
include hm in
private theorem dist_nu_le (y y' : A.M.F) : dist (nu2 y : WeightedProductSpace A m) (nu2 y') ≤ dist y y' := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [WeightedProductSpace.dist_sq_eq_integral_shiftOverlap, ← sum_weighted_sq hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (((A.pl ℓ.1).center_properties _ _).1.trans ?_) 2) (div_nonneg (logWeight_nonneg _ _) (factorization_pos ℓ).le)
  rw [Filtration2.truncation_smul, Filtration2.truncation_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Filtration2.dist_truncation_le (A.pl ℓ.1).mass_eq_one y y') (factorization_pos ℓ).le
include hm in
private theorem dist_proj_base (y : A.M.F) : dist (nu2 y : WeightedProductSpace A m) base_proof = MetricCone.norm2 y.center2 := by
  refine (pow_left_inj₀ dist_nonneg (MetricCone.normOf_nonneg _) two_ne_zero).1 ?_
  rw [WeightedProductSpace.dist_sq_eq_integral_shiftOverlap, ← sum_weighted_sq hm]
  refine Finset.sum_congr rfl fun ℓ _ => congrArg (_ * · ^ 2) (((A.pl ℓ.1).dist_center_origin _).trans ?_)
  rw [Filtration2.truncation_smul, MetricCone.normOf_smul, NNReal.coe_natCast]
include hm in
private theorem pairing_sub_sub_le (y y' : A.M.F) (p q : WeightedProductSpace A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_dist_sum_le hm p q) dist_nonneg)
  simp only [b, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(le_abs_self _).trans ((((A.pl ℓ.1).center_properties y y').2.2.2.2 _ _ (p.height_coord ℓ)
    (q.height_coord ℓ)).trans (mul_le_mul_of_nonneg_right (Filtration2.dist_truncation_le (A.pl ℓ.1).mass_eq_one y y')
    dist_nonneg)), logWeight_nonneg m ℓ.1]
include hm in
private theorem inner_le_pairing_proj (y z : A.M.F) : MetricCone.pairing2 y.center2 z.center2 ≤ b y (nu2 z : WeightedProductSpace A m) := by
  rw [← one_mul (MetricCone.pairing2 y.center2 z.center2), ← sum_logWeight_mul_factorization hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => (mul_assoc _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ?_ (logWeight_nonneg _ _))
  rw [← NNReal.coe_natCast, ← MetricCone.inner_smul_right2, ← Filtration2.truncation_smul]
  exact ((A.pl ℓ.1).inner_le_busemann y _).1
include hm in
private theorem dist_proj_sq_le2 (y : A.M.F) (p : WeightedProductSpace A m) :
    dist p (nu2 y) ^ 2 ≤ dist p base_proof ^ 2 + MetricCone.norm2 y ^ 2 - 2 * b y p := by
  have := Filtration2.norm_truncation_le (A.pl default).mass_eq_one y
  refine le_trans ?_
    (by nlinarith [MetricCone.normOf_nonneg y.center2] : dist p base_proof ^ 2 + MetricCone.norm2 y.center2 ^ 2 - 2 * b y p ≤ _)
  rw [WeightedProductSpace.dist_sq_eq_integral_shiftOverlap, WeightedProductSpace.dist_sq_eq_integral_shiftOverlap, ← sum_weighted_sq hm, b, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := ((A.pl ℓ.1).inner_le_busemann ((m.factorization ℓ.1 : ℝ≥0) • y) y).2 _ (p.height_coord ℓ)
  rw [Filtration2.truncation_smul, MetricCone.normOf_smul, localPairing_smul, NNReal.coe_natCast] at this
  simp only [nu2, base_proof, coord_mk]
  linear_combination mul_le_mul_of_nonneg_left this (div_nonneg (logWeight_nonneg _ _) (factorization_pos ℓ).le) -
    2 * (A.pl ℓ.1).b y (p.coord2 ℓ) * div_mul_cancel₀ (logRatio m ℓ.1) (factorization_pos ℓ).ne'
private theorem nu_smul (g : finiteRenamingGroup) (y : A.M.F) : (nu2 (g • y) : WeightedProductSpace A m) = g • nu2 y :=
  WeightedProductSpace.ext fun ℓ => (congrArg (A.pl ℓ.1).nu2 (A.toEquivariantModel.actOn_smul g _ y).symm).trans
    (A.placeData_actOn ℓ.1 g _ 0 ImportedChain.o).1
private theorem pairing_geodesicConcave (y : A.M.F) : CompleteCATZeroSpace.isGeodesicConcave (b y : WeightedProductSpace A m → ℝ) := by
  intro p q t ht
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, coord_geodesic p q ht]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(A.pl ℓ.1).busemann_regular y (p.coord2 ℓ) (q.coord2 ℓ) t ht, logWeight_nonneg m ℓ.1]
private theorem pairing_base (y : A.M.F) : b y (base_proof : WeightedProductSpace A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).busemann_origin y)
private theorem pairing_smul (t : ℝ≥0) (y : A.M.F) (p : WeightedProductSpace A m) : b (t • y) p = t * b y p := by
  simp only [b, localPairing_smul, Finset.mul_sum, mul_left_comm]
private theorem pairing_smul_smul (g : finiteRenamingGroup) (y : A.M.F) (p : WeightedProductSpace A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg (logRatio m ℓ.1 * ·) (A.placeData_actOn ℓ.1 g 0 y (p.coord2 ℓ)).2
end WeightedProductSpace

def scaledGermValuation (m : ℕ) : admissibleDefect A :=
  { P := WeightedProductSpace A m, o := .base_proof, smul_origin := WeightedProductSpace.smul_base, ν := WeightedProductSpace.nu2,
    b := WeightedProductSpace.b }

theorem weighted_product_satisfies_cone_axioms {m : ℕ} (hm : 2 ≤ m) : (scaledGermValuation A m).BoxEstimates :=
  ⟨WeightedProductSpace.nu_smul, WeightedProductSpace.dist_nu_le hm, WeightedProductSpace.dist_proj_base hm, WeightedProductSpace.pairing_geodesicConcave,
    WeightedProductSpace.pairing_base (m := m), WeightedProductSpace.pairing_smul, WeightedProductSpace.pairing_smul_smul, WeightedProductSpace.pairing_sub_sub_le hm,
    WeightedProductSpace.inner_le_pairing_proj hm,
    WeightedProductSpace.dist_proj_sq_le2 hm⟩
end AuxiliaryTheory.EffectiveMixedShimuraModelForm.weightData2
