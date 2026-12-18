/- Reading edition
Proves prime-divisor log p-adic identities and sizeLogCost m ≤ 32 n^2 log(2 n) for
1 ≤ n, m ≤ 8 n^2. Defines codimProfile in [0, 1] with profileMoment in [0, 2 R^2],
and under IsIntegerStep z R bounds norm2 and firstMoment and evaluates affine sums.
-/

module

public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.D.DiscretizedFiltrationIntegralBounds
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.L.LogarithmicPrimeFactorization
import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open MetricCone ArithmeticModel

theorem sum_Ioc_eq_sum_fin (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f (R - j)]
  refine (Finset.sum_nbij (fun j : ℕ => (R : ℤ) - j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun i hi => ?_)
    fun j _ => ?_).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · simpa using h
  · rw [Finset.coe_Ioc, Set.mem_Ioc] at hi
    exact ⟨(R - i).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by simp only; omega⟩
  · push_cast
    rfl

def primeDivisors (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_primeDivisors {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ primeDivisors u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun h => ⟨ℓ.2, h, hu⟩⟩)

theorem disjoint_primeDivisors {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (h : u.Coprime v) : Disjoint (primeDivisors u)
    (primeDivisors v) :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
    ℓ.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h ((mem_primeDivisors hu).1 h₁) ((mem_primeDivisors hv).1 h₂))

theorem sum_log_padicVal_eq_log {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ primeDivisors u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  have h := hasSum_log_mul_padicValInt u
  rw [Int.cast_natCast, Nat.abs_cast] at h
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique h
  rw [padicValInt.eq_zero_of_not_dvd fun hd => hℓ ((mem_primeDivisors hu).2 (Int.natCast_dvd_natCast.1 hd)),
    Nat.cast_zero, mul_zero]

variable {A : ArithmeticModel}

theorem localization_eq_sum_primes {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) : A.globalValuationPairing u y z =
    ∑ ℓ ∈ primeDivisors u, A.localValuationPairing ℓ u y z :=
  valuationPairing_eq_finite_sum (Int.natCast_ne_zero.2 hu) y z _ fun _ h => (mem_primeDivisors hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem norm_le_of_boundedBy (hz : LocalModels.IsIntegerStep z R) : norm2 z ≤ R :=
  (grid_bounded_one_iff_integer_step.2 hz).bounded2.norm_le_of_boundedBy R.cast_nonneg A.mass.le

theorem centered_norm_le_radius (hz : LocalModels.IsIntegerStep z R) : norm2 z.centerByFirstMoment ≤ R :=
  (Filtration2.norm_centerByFirstMoment_le (L := A.M.Sub Unit) A.mass z).trans (norm_le_of_boundedBy hz)

theorem abs_firstMoment_le_radius (hz : LocalModels.IsIntegerStep z R) : |z.firstMoment| ≤ R :=
  (Filtration2.abs_firstMoment_le_norm_of_mass_one (L := A.M.Sub Unit) A.mass z).trans (norm_le_of_boundedBy hz)

def codimProfile (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - FiniteRankModel.relativeDimension (z.step (R - j))

theorem codimProfile_mem_Icc (j : Fin (2 * R)) : codimProfile z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((FiniteRankModel.dim_mono le_top).trans_eq A.mass), sub_le_self _ (FiniteRankModel.dim_nonneg _)⟩

theorem sum_codimProfile (hz : LocalModels.IsIntegerStep z R) : ∑ j, codimProfile z R j = R - z.firstMoment := by
  have h := hz.firstMoment_add_eq_step_sum
  rw [← Fin.sum_univ_eq_sum_range fun i => FiniteRankModel.relativeDimension (z.step (R - i)), A.mass] at h
  simp only [codimProfile, Finset.sum_sub_distrib, ← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def profileMoment (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), codimProfile z R j * j

theorem profileMoment_nonneg : 0 ≤ profileMoment z R := Finset.sum_nonneg fun j _ =>
    mul_nonneg (codimProfile_mem_Icc j).1 (Nat.cast_nonneg _)

theorem profileMoment_le : profileMoment z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (codimProfile_mem_Icc j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (j : ℝ), ← Nat.cast_sum]
  have h : (∑ i ∈ Finset.range (2 * R), i) * 2 ≤ 2 * R ^ 2 * 2 := (Finset.sum_range_id_mul_two (2 * R)).trans_le
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_right h two_pos

theorem sum_codimProfile_mul_affine (hz : LocalModels.IsIntegerStep z R) {f : Fin (2 * R) → ℝ} (α β : ℝ) (hf : ∀ j, f j = α - β * j) :
    ∑ j, codimProfile z R j * f j = α * (R - z.firstMoment) - β * profileMoment z R := by
  rw [← sum_codimProfile hz, profileMoment, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem sizeLogCost_le_of_le_eight_sq {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) : sizeLogCost m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (sizeLogCost_mono h).trans ?_
  have : Real.log (2 * (8 * n ^ 2)) ≤ 4 * Real.log (2 * n) :=
    calc Real.log (2 * (8 * n ^ 2)) ≤ Real.log ((2 * n) ^ 4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 4 by norm_num)]
      _ = 4 * Real.log (2 * n) := by rw [Real.log_pow]; norm_num
  rw [sizeLogCost]
  push_cast
  nlinarith [sq_nonneg (n : ℝ)]

end FourPointHeights
end AuxiliaryTheory
