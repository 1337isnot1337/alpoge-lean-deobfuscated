/- Reading edition
Relates binomial coordinate extraction to the binomial matrix action and rewrites
evaluations and three-point interpolation on extracted coordinates using shifted profile
tables.
-/

module

public import P.Zeta.B.BoundedShiftInterpolationProfiles
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.Zeta.S.ShellPackageLowerBounds
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.Zeta.T.TriangularChangeOfDigitCoordinates
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

variable {r m k : ℕ}

theorem binomial_matrix_extraction_identity {R : Type*} [CommRing R] (hMKLe : m + k = r) (Z : Fin (r + 1) → R) (s : R) (i : Fin (m + 1)) :
    (((k + (i : ℕ)).choose k : ℕ) : R) * binomialMatrix s Z ⟨k + (i : ℕ), by have := i.isLt; omega⟩ =
      binomialMatrix s (sub2 r k m Z) i := by
  subst hMKLe
  classical
  set thetaNullCone : ℕ → R := fun l => if h : l < m + k + 1 then Z ⟨l, h⟩ else 0 with hZCoeff
  have hMatrixEntry : ∀ (j : ℕ) (hj : j < m + k + 1), binomialMatrix s Z ⟨j, hj⟩ =
      ∑ l ∈ Finset.range (m + k + 1), ((l.choose j : ℕ) : R) * s ^ (l - j) * thetaNullCone l := by
    intro j hj
    simp only [binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hZCoeff, dif_pos l.isLt, Fin.eta]
  have hMatrixSum : binomialMatrix s (sub2 (m + k) k m Z) i =
      ∑ x ∈ Finset.range (m + 1), ((x.choose (i : ℕ) : ℕ) : R) * s ^ (x - i) *
        ((((x + k).choose k : ℕ) : R) * thetaNullCone (x + k)) := by
    simp only [binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (l : ℕ) + k ≤ m + k := by omega
    have h2 : (l : ℕ) + k < m + k + 1 := by omega
    simp only [sub2, hZCoeff, dif_pos h1, dif_pos h2]
  have hc : ∀ x : ℕ, (k + (i : ℕ)).choose k * (k + x).choose (k + (i : ℕ)) = x.choose i * (k + x).choose k := by
    intro x
    by_cases hix : (i : ℕ) ≤ x
    · have h := Nat.choose_mul (n := k + x) (k := k + (i : ℕ)) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
      rw [mul_comm, h, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k + x < k + (i : ℕ)), Nat.choose_eq_zero_of_lt (by omega : x < (i : ℕ))]
      simp
  rw [hMatrixEntry (k + (i : ℕ)) (by omega), hMatrixSum, show m + k + 1 = k + (m + 1) by ring, Finset.sum_range_add,
    Finset.sum_eq_zero (fun l hl => by
      rw [Finset.mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega : l < k + (i : ℕ))]
      simp), zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.add_sub_add_left, show x + k = k + x from add_comm x k]
  have hcR : (((k + (i : ℕ)).choose k : ℕ) : R) * (((k + x).choose (k + (i : ℕ)) : ℕ) : R) =
      ((x.choose (i : ℕ) : ℕ) : R) * (((k + x).choose k : ℕ) : R) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hc x]
  linear_combination (s ^ (x - (i : ℕ)) * thetaNullCone (k + x)) * hcR

theorem eval_shift_eq_eval_extraction (hpr : r < p) (hMKLe : m + k = r) {a : ProfileFamily m} (ha : IsDecreasingTable n a)
    {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (v : ℤ) :
    finiteShellPoint S n (shiftMonomialRows r k a) Z v = finiteShellPoint S n a (fun ω => sub2 r k m (Z ω)) v := by
  subst hMKLe
  classical
  have hBinomNondeg : Uniform2 fun ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω) := ProjectiveLineShells.Rational2.nondegenerate_binomialMatrix_map hDataZ _
  obtain ⟨ℒ, hFlatSubcone, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun α ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω) α) hBinomNondeg
  let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
    ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
  have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
  have hRoutingZero : ∀ α : Fin (m + k + 1), (α : ℕ) < k → shiftMonomialRows (m + k) k a α = 0 := by
    intro α hα
    funext j μ
    simp only [shiftMonomialRows]
    rw [dif_neg (fun h => absurd h.1 (by omega))]
    rfl
  have hRoutingHigh : ∀ α : Fin (m + k + 1), (hα : k ≤ (α : ℕ)) →
      shiftMonomialRows (m + k) k a α = a ⟨(α : ℕ) - k, by omega⟩ := by
    intro α hα
    funext j μ
    simp only [shiftMonomialRows]
    rw [dif_pos ⟨hα, by omega⟩]
  have hu : ∀ α, ZeroEstimates.layeredDigitSum S n (shiftMonomialRows (m + k) k a α) (fun ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω) α) ∈ ℒ := by
    intro α
    by_cases hα : k ≤ (α : ℕ)
    · rw [hRoutingHigh α hα]; exact hmem α _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (ha _))
    · rw [hRoutingZero α (by omega), ZeroEstimates.Cone.layered_digit_sum_zero S (ProjectiveLineShells.Rational2.nondegenerate_coord_family hBinomNondeg α)]; exact hFlatSubcone.zero
  simp only [finiteShellPoint, ZeroEstimates.Cone.coneSum2]
  rw [hFlatSubcone.finsetBoxSum_embedding i hu ?_]
  · refine finsetBoxSum_congr fun l _ => ?_
    have hRoutingEq : shiftMonomialRows (m + k) k a (i l) = a l := by
      rw [hRoutingHigh (i l) (by rw [hi]; omega)]
      exact congrArg a (Fin.ext (by simp only [hi]; omega))
    have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
      intro hd
      have h1 : p ∣ (k + (l : ℕ)).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      have := ((Fact.out : p.Prime).dvd_factorial).1 h1
      have := l.isLt
      omega
    have htSpec : (fun ω => binomialMatrix (v : ZMod (p ^ n)) (sub2 (m + k) k m (Z ω)) l) =
        fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * binomialMatrix (v : ZMod (p ^ n)) (Z ω) (i l) := by
      funext ω
      rw [ZMod.coe_unitOfCoprime, ← binomial_matrix_extraction_identity rfl (Z ω) _ l]
      rfl
    simp only [Function.comp_apply]
    rw [hRoutingEq, htSpec, ZeroEstimates.Cone.layered_digit_sum_mul_unit S (ha l) _ (ProjectiveLineShells.Rational2.nondegenerate_coord_family hBinomNondeg (i l))]
  · intro α hα
    have := α.isLt
    have hlt : (α : ℕ) < k := by
      by_contra hSumLe23
      exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
    show ZeroEstimates.layeredDigitSum S n (shiftMonomialRows (m + k) k a α) (fun ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω) α) = 0
    rw [hRoutingZero α hlt]
    exact ZeroEstimates.Cone.layered_digit_sum_zero S (ProjectiveLineShells.Rational2.nondegenerate_coord_family hBinomNondeg α)

private theorem decreasing_scaled_indicator {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : AdmissibleBandProfile p n ϖ f) (c : ℕ) :
    ZeroEstimates.IsDecreasingProfile n (ϖ • (c • indicator2 f)) := by
  refine ⟨fun j => ?_, ⟨ϖ * c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · show Measurable fun μ => ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    exact (measurable_from_nat (f := fun q => ϖ • (c • (if j < q then (1 : ℝ≥0) else 0)))).comp hf.measurable
  · show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ * c
    split_ifs <;> simp
  · show ϖ • (c • (if j + 1 < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega : j < f μ) h2
    · simp
    · exact le_rfl
  · funext μ
    show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) = 0
    rw [if_neg (by have := hf.le μ; omega), _root_.smul_zero, _root_.smul_zero]

theorem interp_extraction_eq_shifted_interp (hW : ZeroEstimates.StandardWindowConventions) (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} {f : ℝ → ℕ}
    (hf : AdmissibleBandProfile p n ϖ f) (hMKLe : m + k = r) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    normalizedThreePointFibreInterp S n ϖ m k f (fun ω => sub2 r k m (Z ω)) =
      ϖ⁻¹ • fibreInterp p (threePoints p)
        (threePointFun S n (shiftMonomialRows r k (ϖ • weightedIndicatorTable (m := m) (fun i => 3 * (m - i)) f))
          (shiftMonomialRows r k (ϖ • weightedIndicatorTable (m := m) (fun i => 3 * (m - i)) f))
          (ϖ • weightedIndicatorTable (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) f) Z) (IntegralProjectivePoint.weightLevelSet p (some 0)) := by
  subst hMKLe
  classical
  have hrows : IsDecreasingTable n (ϖ • weightedIndicatorTable (m := m) (fun i => 3 * (m - i)) f) := fun i => decreasing_scaled_indicator hf _
  have hinf : infinityShellPoint S n (ϖ • weightedIndicatorTable (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => sub2 (m + k) k m (Z ω)) =
      infinityShellPoint S n (ϖ • weightedIndicatorTable (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    obtain ⟨ℒ, hFlatSubcone, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun α ω => Z ω α) hDataZ
    let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
      ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
    have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
    have hu : ∀ α, ZeroEstimates.layeredDigitSum S n ((ϖ • weightedIndicatorTable (m := m + k)
        (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) (Fin.rev α)) (fun ω => Z ω α) ∈ ℒ :=
      fun α => hmem α _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (decreasing_scaled_indicator hf _))
    simp only [infinityShellPoint, ZeroEstimates.Cone.coneSum2, Function.comp_apply]
    rw [hFlatSubcone.finsetBoxSum_embedding i hu ?_]
    · refine finsetBoxSum_congr fun l _ => ?_
      simp only [Function.comp_apply]
      have hl := l.isLt
      have hRevVal2 : ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) = m - l := by rw [Fin.val_rev, hi]; omega
      have hRevVal : ((Fin.rev l : Fin (m + 1)) : ℕ) = m - l := by rw [Fin.val_rev]; omega
      have hScaledRel : (ϖ • weightedIndicatorTable (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev (i l)) = (ϖ • weightedIndicatorTable (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l) := by
        show ϖ • ((if ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev (i l) : ℕ)) else 0) •
          indicator2 f) = ϖ • ((4 * (m - (Fin.rev l : ℕ) + k)) • indicator2 f)
        have e : 4 * (m + k - (m - (l : ℕ))) = 4 * (m - (m - (l : ℕ)) + k) := by omega
        rw [hRevVal2, hRevVal, if_pos (Nat.sub_le m l), e]
      have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
        intro hd
        have h1 : p ∣ (k + (l : ℕ)).factorial := by
          rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
        have := ((Fact.out : p.Prime).dvd_factorial).1 h1
        omega
      have htSpec : (fun ω => sub2 (m + k) k m (Z ω) l) =
          fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * Z ω (i l) := by
        funext ω
        rw [ZMod.coe_unitOfCoprime]
        simp only [sub2]
        rw [dif_pos (by omega)]
        exact congrArg₂ (· * ·) (by rw [Nat.add_comm (l : ℕ) k])
          (congrArg (Z ω) (Fin.ext (by rw [hi]; show (l : ℕ) + k = k + l; omega)))
      rw [hScaledRel, htSpec]
      exact ZeroEstimates.Cone.layered_digit_sum_mul_unit S (decreasing_scaled_indicator hf _ :
        ZeroEstimates.IsDecreasingProfile n ((ϖ • weightedIndicatorTable (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l))) _
        (ProjectiveLineShells.Rational2.nondegenerate_coord_family hDataZ (i l))
    · intro α hα
      have := α.isLt
      have hlt : (α : ℕ) < k := by
        by_contra hSumLe23
        exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
      have hz : (ϖ • weightedIndicatorTable (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev α) = 0 := by
        show ϖ • ((if ((Fin.rev α : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev α : ℕ)) else 0) •
          indicator2 f) = 0
        rw [if_neg (by rw [Fin.val_rev]; omega), zero_smul, _root_.smul_zero]
      show ZeroEstimates.layeredDigitSum S n _ (fun ω => Z ω α) = 0
      rw [hz]
      exact ZeroEstimates.Cone.layered_digit_sum_zero S (ProjectiveLineShells.Rational2.nondegenerate_coord_family hDataZ α)
  have hFormRel : threePointFun S n (ϖ • weightedIndicatorTable (m := m) (fun i => 3 * (m - i)) f) (ϖ • weightedIndicatorTable (m := m) (fun i => 3 * (m - i)) f)
      (ϖ • weightedIndicatorTable (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => sub2 (m + k) k m (Z ω)) =
      threePointFun S n (shiftMonomialRows (m + k) k (ϖ • weightedIndicatorTable (m := m) (fun i => 3 * (m - i)) f))
        (shiftMonomialRows (m + k) k (ϖ • weightedIndicatorTable (m := m) (fun i => 3 * (m - i)) f))
        (ϖ • weightedIndicatorTable (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    funext w
    unfold threePointFun
    split_ifs
    · exact hinf
    · exact (eval_shift_eq_eval_extraction S hpr rfl hrows hDataZ (-2)).symm
    · exact (eval_shift_eq_eval_extraction S hpr rfl hrows hDataZ (-1)).symm
  unfold normalizedThreePointFibreInterp
  rw [hFormRel]

end ZetaTheory.IsSaturated2
