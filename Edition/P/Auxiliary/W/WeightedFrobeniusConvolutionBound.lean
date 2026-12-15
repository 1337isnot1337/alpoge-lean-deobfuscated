/- Reading edition
Establishes logarithmic summability of primewise Frobenius defects and combines their join
and meet identity with an approximate lattice inequality to bound filtration convolution
sums.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
public import P.Auxiliary.D.DyadicLatticeConvolutionEstimates
import P.Auxiliary.R.RelativeMeasureModularity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

def LogSummable (f : Nat.Primes → ℝ≥0∞) : Prop := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace LogSummable
variable {f g : Nat.Primes → ℝ≥0∞}

theorem topPath : LogSummable fun _ => 0 := by simp [LogSummable]
theorem mono (hg : LogSummable g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : LogSummable f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : LogSummable f) (hg : LogSummable g) : LogSummable fun ℓ => f ℓ + g ℓ := by
  simp only [LogSummable, mul_add, ENNReal.tsum_add]
  exact ENNReal.add_ne_top.2 ⟨hf, hg⟩
theorem apply_ne_top (hf : LogSummable f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h => by
  have hl : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have := ENNReal.ne_top_of_tsum_ne_top hf ℓ
  rw [h, ENNReal.mul_top (by simpa using hl)] at this
  exact this rfl
theorem summable_log_mul_toReal (hf : LogSummable f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using
    ENNReal.summable_toReal hf
theorem summable_weight_mul_toReal (hf : LogSummable f) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.summable_log_mul_toReal.mul_left c).of_norm_bounded fun ℓ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end LogSummable

namespace ArithmeticModel
variable {A : ArithmeticModel}

private theorem addition_defect_eq_sup_rel (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.localMapDefect ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (blockSum2 S S') =
      (A.pl ℓ).T.rel (A.transferMap ℓ (S ⊔ S')) (A.transferMap ℓ S ⊔ A.transferMap ℓ S') := by
  have : intMatrixCast ℚ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [intMatrixCast]
  rw [localMapDefect, this, A.blockSum3, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_blockSum_fromCols]
  simp only [SubmoduleModel.Sub.map_one2]

variable (A) in
abbrev LocalLiftPair := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toSubmoduleModel.Sub Unit

instance : IsModularLattice A.LocalLiftPair where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def canonicalLift (S : A.M.Sub Unit) : A.LocalLiftPair := (S, fun ℓ => A.transferMap ℓ S)

namespace LocalLiftPair
def indicator2 (a : A.LocalLiftPair) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.transferMap ℓ a.1) (a.2 ℓ)

structure Good (a : A.LocalLiftPair) : Prop where
  word : A.Generated a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.transferMap ℓ a.1
  fin : LogSummable a.indicator2

variable {a b : A.LocalLiftPair}

theorem canonicalLift_defect_eq_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (canonicalLift S).indicator2 ℓ = 0 := (A.pl ℓ).T.rel_eq_zero_of_le le_rfl

theorem canonicalLift_isGrowthFunction {S : A.M.Sub Unit} (h : A.Generated S) : (canonicalLift S).Good :=
  ⟨h, fun _ => le_rfl, LogSummable.topPath.mono fun ℓ => (canonicalLift_defect_eq_zero S ℓ).le⟩

theorem defect_sup_add_inf (ha : a.Good) (hb : b.Good) (ℓ : Nat.Primes) :
    (a ⊔ b).indicator2 ℓ + (a ⊓ b).indicator2 ℓ =
      a.indicator2 ℓ + b.indicator2 ℓ + (A.pl ℓ).T.rel (A.transferMap ℓ (a.1 ⊔ b.1)) (A.transferMap ℓ a.1 ⊔ A.transferMap ℓ b.1) := by
  have hle : A.transferMap ℓ a.1 ⊔ A.transferMap ℓ b.1 ≤ A.transferMap ℓ (a.1 ⊔ b.1) := (A.transferMap ℓ).mono.le_map_sup _ _
  simp only [indicator2, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [lift_inf2, (A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.pl ℓ).T.rel_add_rel_eq_rel_sup_add_rel_inf (ha.le ℓ) (hb.le ℓ), add_comm]

variable (d : DegreeTheory A)
include d

theorem sup_defect_logSummable (ha : a.Good) (hb : b.Good) :
    LogSummable fun ℓ => (A.pl ℓ).T.rel (A.transferMap ℓ (a.1 ⊔ b.1)) (A.transferMap ℓ a.1 ⊔ A.transferMap ℓ b.1) := by
  simp only [← addition_defect_eq_sup_rel]
  exact d.summable _ _ (generated_direct_sum ha.word hb.word)

theorem Good.sup2 (ha : a.Good) (hb : b.Good) : (a ⊔ b).Good where
  word := generated_sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.transferMap ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (sup_defect_logSummable d ha hb)).mono fun ℓ =>
    le_self_add.trans (defect_sup_add_inf ha hb ℓ).le

theorem Good.inf2 (ha : a.Good) (hb : b.Good) : (a ⊓ b).Good where
  word := generated_inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (lift_inf2 ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (sup_defect_logSummable d ha hb)).mono fun ℓ =>
    le_add_self.trans (defect_sup_add_inf ha hb ℓ).le

theorem weighted_defect_sup_add_inf (ha : a.Good) (hb : b.Good) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).indicator2 ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).indicator2 ℓ).toReal =
      ∑' ℓ, w ℓ * (a.indicator2 ℓ).toReal + ∑' ℓ, w ℓ * (b.indicator2 ℓ).toReal + ∑' ℓ, w ℓ * A.localJoinDefect ℓ a.1 b.1 := by
  have hs := sup_defect_logSummable d ha hb
  rw [← ((ha.sup2 d hb).fin.summable_weight_mul_toReal hw).tsum_add ((ha.inf2 d hb).fin.summable_weight_mul_toReal hw),
    ← (ha.fin.summable_weight_mul_toReal hw).tsum_add (hb.fin.summable_weight_mul_toReal hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summable_weight_mul_toReal hw).add (hb.fin.summable_weight_mul_toReal hw)).tsum_add (hs.summable_weight_mul_toReal hw))
  rw [← mul_add, ← ENNReal.toReal_add ((ha.sup2 d hb).fin.apply_ne_top ℓ) ((ha.inf2 d hb).fin.apply_ne_top ℓ),
    defect_sup_add_inf ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).apply_ne_top ℓ) (hs.apply_ne_top ℓ),
    ENNReal.toReal_add (ha.fin.apply_ne_top ℓ) (hb.fin.apply_ne_top ℓ), mul_add, mul_add]
  rfl
end LocalLiftPair

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem canonicalLift_bot : canonicalLift (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => lift_bot ℓ)

theorem canonicalLift_monotone : Monotone (canonicalLift : A.M.Sub Unit → A.LocalLiftPair) := fun _ _ h => ⟨h, fun ℓ => (A.transferMap ℓ).mono h⟩

theorem canonicalLift_preserves_bounds (hY : LatticeConvolution.BoundedFiltration r Y) : LatticeConvolution.BoundedFiltration r fun j => canonicalLift (Y j) :=
  ⟨canonicalLift_monotone.comp_antitone hY.anti, fun j => canonicalLift_monotone (hY.top j), fun j hj => by rw [hY.bot j hj, canonicalLift_bot]⟩

def liftedConvolution (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.LocalLiftPair :=
  LatticeConvolution.conv r (fun j => canonicalLift (Y j)) (fun j => canonicalLift (Z j)) i

theorem liftedConvolution_fst (i : ℤ) : (liftedConvolution r Y Z i).1 = LatticeConvolution.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : A.LocalLiftPair => a.1) (fun _ _ => rfl) rfl

theorem liftedConvolution_snd (i : ℤ) (ℓ : Nat.Primes) :
    (liftedConvolution r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.transferMap ℓ (Y j ⊓ Z (i - j)) := by
  simp only [lift_inf2]
  exact Finset.apply_sup_eq_sup_comp (fun a : A.LocalLiftPair => a.2 ℓ) (fun _ _ => rfl) rfl

theorem liftedConvolution_isGrowthFunction (d : DegreeTheory A) (h : ∀ j, A.Generated (Y j) ∧ A.Generated (Z j)) (i : ℤ) : (liftedConvolution r Y Z i).Good := by
  unfold liftedConvolution LatticeConvolution.conv
  exact Finset.sup_induction (canonicalLift_bot ▸ LocalLiftPair.canonicalLift_isGrowthFunction generated_bot) (fun _ ha _ hb => LocalLiftPair.Good.sup2 d ha hb)
    fun j _ => (LocalLiftPair.canonicalLift_isGrowthFunction (h j).1).inf2 d (LocalLiftPair.canonicalLift_isGrowthFunction (h (i - j)).2)

theorem weighted_convolution_lower_bound (d : DegreeTheory A) (hY : LatticeConvolution.BoundedFiltration r Y) (hDataZ : LatticeConvolution.BoundedFiltration r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.Generated (Y j) ∧ A.Generated (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.Generated S → A.Generated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((liftedConvolution r Y Z i).indicator2 ℓ).toReal - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (LatticeConvolution.conv r Y Z i) := by
  have key := LatticeConvolution.sum_conv_dyadic_bound (canonicalLift_preserves_bounds hY) (canonicalLift_preserves_bounds hDataZ) hq (congrArg canonicalLift h0) LocalLiftPair.Good
    (fun j => ⟨LocalLiftPair.canonicalLift_isGrowthFunction (h j).1, LocalLiftPair.canonicalLift_isGrowthFunction (h j).2⟩) (fun _ _ => LocalLiftPair.Good.sup2 d)
    (fun _ _ => LocalLiftPair.Good.inf2 d) (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.indicator2 ℓ).toReal)
    (by rw [← canonicalLift_bot]; simp only [LocalLiftPair.canonicalLift_defect_eq_zero]; simpa [canonicalLift] using h₀) e fun a b ha hb => by
      have := hχ _ _ ha.word hb.word
      have := LocalLiftPair.weighted_defect_sup_add_inf d ha hb hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [LocalLiftPair.canonicalLift_defect_eq_zero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← liftedConvolution_fst]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [liftedConvolution, canonicalLift] at this ⊢; linarith)

end ArithmeticModel
end AuxiliaryTheory
