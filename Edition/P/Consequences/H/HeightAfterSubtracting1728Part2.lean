/- Reading edition
Bounds the logarithmic height of x − 1728 over a number field by the height of x plus log
3456.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart2
import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem height_sub_1728_le {K : Type} [Field K] [NumberField K] (x : K) : ht (x - 1728) ≤ ht x + Real.log 3456 := by
  have h1728 : ht (1728 : K) = Real.log 1728 := by
    have hc : (1728 : K) = ((1728 : ℤ) : K) := by norm_num
    rw [hc, ht_intCast2]
    norm_num
  have hLogSum : Real.log 1728 + Real.log 2 = Real.log 3456 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  calc ht (x - 1728) ≤ ht x + ht (1728 : K) + Real.log 2 := ht_sub_le x 1728
    _ = ht x + Real.log 3456 := by rw [h1728, add_assoc, hLogSum]

end ArithmeticResults
