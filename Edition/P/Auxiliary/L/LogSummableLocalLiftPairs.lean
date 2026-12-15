/- Reading edition
Defines log-weighted summability over primes and pairs of global and local subobjects,
shows that pairs satisfying the growth condition are closed under joins and meets, and
bounds convolutions of lifted filtrations against a supermodular functional.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.L.LatticeConvolutionOddEvenSplitting
import P.Auxiliary.R.RelativeRankModularIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

def LogSummable (f : Nat.Primes → ℝ≥0∞) : Prop :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace LogSummable
variable {f g : Nat.Primes → ℝ≥0∞}

theorem topPath : LogSummable fun _ => 0 := by
  simp [LogSummable]
theorem mono (hg : LogSummable g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : LogSummable f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : LogSummable f) (hg : LogSummable g) : LogSummable fun ℓ => f ℓ + g ℓ := by
  simp_all [LogSummable, mul_add, ENNReal.tsum_add]
theorem apply_ne_top (hf : LogSummable f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h =>
  ENNReal.ne_top_of_tsum_ne_top hf ℓ (by
    rw [h, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'])
theorem summable_log_mul_toReal (hf : LogSummable f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal :=
  (ENNReal.summable_toReal hf).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
theorem summable_weight_mul_toReal (hf : LogSummable f) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.summable_log_mul_toReal.mul_left c).of_norm_bounded fun ℓ => by
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end LogSummable

namespace ArithmeticModel
variable {A : ArithmeticModel}

variable (A) in
abbrev LocalLiftPair := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toSubmoduleModel.Sub Unit

instance : IsModularLattice A.LocalLiftPair where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1,
      fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def canonicalLift (S : A.M.Sub Unit) : A.LocalLiftPair := (S, fun ℓ => A.placeImage ℓ S)

namespace LocalLiftPair
def indicator2 (a : A.LocalLiftPair) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.placeImage ℓ a.1) (a.2 ℓ)

structure Good (a : A.LocalLiftPair) : Prop where
  word : A.Generated a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.placeImage ℓ a.1
  fin : LogSummable a.indicator2

variable {a b : A.LocalLiftPair}

theorem canonicalLift_defect_eq_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (canonicalLift S).indicator2 ℓ = 0 :=
  (A.pl ℓ).T.rel_eq_zero_of_le le_rfl

theorem canonicalLift_isGrowthFunction {S : A.M.Sub Unit} (h : A.Generated S) : (canonicalLift S).Good :=
  ⟨h, fun _ => le_rfl, LogSummable.topPath.mono fun ℓ => (canonicalLift_defect_eq_zero S ℓ).le⟩

private theorem sup_frobenius_lift_le (ℓ : Nat.Primes) :
    A.placeImage ℓ a.1 ⊔ A.placeImage ℓ b.1 ≤ A.placeImage ℓ (a.1 ⊔ b.1) :=
  sup_le ((A.placeImage ℓ).mono le_sup_left) ((A.placeImage ℓ).mono le_sup_right)

theorem defect_sup_add_inf (ha : a.Good) (hb : b.Good) (ℓ : Nat.Primes) :
    (a ⊔ b).indicator2 ℓ + (a ⊓ b).indicator2 ℓ =
      a.indicator2 ℓ + b.indicator2 ℓ + (A.pl ℓ).T.rel (A.placeImage ℓ (a.1 ⊔ b.1)) (A.placeImage ℓ a.1 ⊔ A.placeImage ℓ b.1) := by
  show (A.pl ℓ).T.rel (A.placeImage ℓ (a.1 ⊔ b.1)) (a.2 ℓ ⊔ b.2 ℓ) +
    (A.pl ℓ).T.rel (A.placeImage ℓ (a.1 ⊓ b.1)) (a.2 ℓ ⊓ b.2 ℓ) = _
  rw [(A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) (sup_frobenius_lift_le ℓ), lift_inf2, add_assoc,
    ← (A.pl ℓ).T.rel_add_rel_eq_rel_sup_add_rel_inf (ha.le ℓ) (hb.le ℓ)]
  exact add_comm _ _

variable (d : DegreeTheory A)
include d

theorem sup_defect_logSummable (ha : a.Good) (hb : b.Good) :
    LogSummable fun ℓ => (A.pl ℓ).T.rel (A.placeImage ℓ (a.1 ⊔ b.1)) (A.placeImage ℓ a.1 ⊔ A.placeImage ℓ b.1) := by
  simpa [LogSummable, globalMapDefect, localMapDefect, intMatrixCast, Matrix.fromCols_map, SubmoduleModel.Sub.map_blockSum_fromCols, A.blockSum3] using
    d.summable (Matrix.fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) ℤ) _ (generated_direct_sum ha.word hb.word)

theorem Good.sup2 (ha : a.Good) (hb : b.Good) : (a ⊔ b).Good :=
  ⟨generated_sup ha.word hb.word, fun ℓ => (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans (sup_frobenius_lift_le ℓ),
    ((ha.fin.add hb.fin).add (sup_defect_logSummable d ha hb)).mono fun ℓ =>
      le_self_add.trans_eq (defect_sup_add_inf ha hb ℓ)⟩

theorem Good.inf2 (ha : a.Good) (hb : b.Good) : (a ⊓ b).Good :=
  ⟨generated_inf ha.word hb.word,
    fun ℓ => (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans_eq (lift_inf2 ℓ _ _).symm,
    ((ha.fin.add hb.fin).add (sup_defect_logSummable d ha hb)).mono fun ℓ =>
      le_add_self.trans_eq (defect_sup_add_inf ha hb ℓ)⟩

theorem weighted_defect_sup_add_inf (ha : a.Good) (hb : b.Good) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).indicator2 ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).indicator2 ℓ).toReal =
      ∑' ℓ, w ℓ * (a.indicator2 ℓ).toReal + ∑' ℓ, w ℓ * (b.indicator2 ℓ).toReal +
        ∑' ℓ, w ℓ * A.localJoinDefect ℓ a.1 b.1 := by
  have hs := (ha.sup2 d hb).fin
  have hi := (ha.inf2 d hb).fin
  have hd := sup_defect_logSummable d ha hb
  have hd' : Summable fun ℓ => w ℓ * A.localJoinDefect ℓ a.1 b.1 := hd.summable_weight_mul_toReal hw
  refine ((hs.summable_weight_mul_toReal hw).hasSum.add (hi.summable_weight_mul_toReal hw).hasSum).unique ?_
  convert ((ha.fin.summable_weight_mul_toReal hw).hasSum.add (hb.fin.summable_weight_mul_toReal hw).hasSum).add hd'.hasSum
    using 1
  funext ℓ
  rw [← mul_add, ← ENNReal.toReal_add (hs.apply_ne_top ℓ) (hi.apply_ne_top ℓ), defect_sup_add_inf ha hb ℓ,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ha.fin.apply_ne_top ℓ, hb.fin.apply_ne_top ℓ⟩) (hd.apply_ne_top ℓ),
    ENNReal.toReal_add (ha.fin.apply_ne_top ℓ) (hb.fin.apply_ne_top ℓ), localJoinDefect]
  ring
end LocalLiftPair

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem canonicalLift_bot : canonicalLift (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => lift_bot ℓ)

theorem canonicalLift_monotone : Monotone (canonicalLift : A.M.Sub Unit → A.LocalLiftPair) := fun _ _ h =>
  ⟨h, fun ℓ => (A.placeImage ℓ).mono h⟩

theorem canonicalLift_preserves_bounds (hY : LatticeConvolution.BoundedFiltration r Y) : LatticeConvolution.BoundedFiltration r fun j => canonicalLift (Y j) :=
  ⟨canonicalLift_monotone.comp_antitone hY.anti, fun j => canonicalLift_monotone (hY.top j),
    fun j hj => by rw [hY.bot j hj, canonicalLift_bot]⟩

def liftedConvolution (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.LocalLiftPair :=
  LatticeConvolution.conv r (fun j => canonicalLift (Y j)) (fun j => canonicalLift (Z j)) i

theorem liftedConvolution_fst (i : ℤ) : (liftedConvolution r Y Z i).1 = LatticeConvolution.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp Prod.fst (fun _ _ => rfl) rfl

theorem liftedConvolution_snd (i : ℤ) (ℓ : Nat.Primes) :
    (liftedConvolution r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.placeImage ℓ (Y j ⊓ Z (i - j)) := by
  rw [liftedConvolution, LatticeConvolution.conv,
    Finset.apply_sup_eq_sup_comp (fun a : A.LocalLiftPair => a.2 ℓ) (fun _ _ => rfl) rfl]
  simp only [Function.comp_def, lift_inf2]
  rfl

theorem liftedConvolution_isGrowthFunction (d : DegreeTheory A) (h : ∀ j, A.Generated (Y j) ∧ A.Generated (Z j)) (i : ℤ) :
    (liftedConvolution r Y Z i).Good := by
  unfold liftedConvolution LatticeConvolution.conv
  exact Finset.sup_induction (by rw [← canonicalLift_bot]; exact LocalLiftPair.canonicalLift_isGrowthFunction generated_bot)
    (fun _ h₁ _ h₂ => h₁.sup2 d h₂)
    fun j _ => (LocalLiftPair.canonicalLift_isGrowthFunction (h j).1).inf2 d (LocalLiftPair.canonicalLift_isGrowthFunction (h (i - j)).2)

theorem weighted_convolution_lower_bound (d : DegreeTheory A) (hY : LatticeConvolution.BoundedFiltration r Y) (hDataZ : LatticeConvolution.BoundedFiltration r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.Generated (Y j) ∧ A.Generated (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.Generated S → A.Generated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((liftedConvolution r Y Z i).indicator2 ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (LatticeConvolution.conv r Y Z i) := by
  have hCanonicalLiftChi : ∀ S, χ (canonicalLift S).1 - ∑' ℓ, w ℓ * ((canonicalLift S).indicator2 ℓ).toReal = χ S := fun S => by
    simp [LocalLiftPair.canonicalLift_defect_eq_zero]; rfl
  have key := LatticeConvolution.sum_conv_dyadic_bound (canonicalLift_preserves_bounds hY) (canonicalLift_preserves_bounds hDataZ) hq (congrArg canonicalLift h0)
    LocalLiftPair.Good (fun j => ⟨LocalLiftPair.canonicalLift_isGrowthFunction (h j).1, LocalLiftPair.canonicalLift_isGrowthFunction (h j).2⟩)
    (fun _ _ ha hb => ha.sup2 d hb) (fun _ _ ha hb => ha.inf2 d hb)
    (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.indicator2 ℓ).toReal) (by rw [← canonicalLift_bot, hCanonicalLiftChi, h₀]) e
    fun a b ha hb => by
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith [LocalLiftPair.weighted_defect_sup_add_inf d ha hb hw, hχ a.1 b.1 ha.word hb.word]
  have hc : ∀ i, LatticeConvolution.conv r (fun j => canonicalLift (Y j)) (fun j => canonicalLift (Z j)) i = liftedConvolution r Y Z i :=
    fun _ => rfl
  simp only [hCanonicalLiftChi, Finset.sum_sub_distrib, hc, liftedConvolution_fst] at key
  linarith

end ArithmeticModel
end AuxiliaryTheory
