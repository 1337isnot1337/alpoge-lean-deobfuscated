/- Reading edition
Combines exceptional prime bounds and extracts a common good prime to derive individual
and joint consequences of height transfer and Gram identities.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.C.ConeGenerationAndReduction

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.CommonPrimeTransfer
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

section ForMostGoodPrimes
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimePowerApproximationData d n)

theorem for_most_good_primes_and {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.ForMostGoodPrimes m q) (h' : S.ForMostGoodPrimes m' q') :
    S.ForMostGoodPrimes (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
    exact_mod_cast Finset.card_union_le B B'
  linarith

theorem exists_good_prime_of_card_lt {m : ℝ} {q : Nat.Primes → Prop} (h : S.ForMostGoodPrimes m q) (hlt : m < S.W.card) :
    ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra hNonzero
  push_neg at hNonzero
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact hNonzero P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end ForMostGoodPrimes

theorem paired_consequence_of_transfer : WittAdditionReduction := by
  intro _ _ hReductionInput2 A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := hReductionInput2 S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : Uniform2 (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.reduceFiltration P (y ⊞₂ y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.scheme_tensor_admissible P hP).add E a b hU]
  exact t

theorem single_estimate_of_common_prime : WittNormAndMomentReduction := by
  intro _ _ hLimitInput2 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := exists_good_prime_of_card_lt S (for_most_good_primes_and S h hF) hlt
  have hd : dist (A.reduceFiltration P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : Uniform2 (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := hLimitInput2 S P E a a hP hU
  have hm : (S.ζ P E a).firstMoment = 0 := (S.scheme_tensor_admissible P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |norm2 x - norm2 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← ArithmeticModel.norm_reduce P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.reduceFiltration P y.centerByFirstMoment = (A.reduceFiltration P y).centerByFirstMoment := by
      rw [show y.centerByFirstMoment = y.translate2 (-y.firstMoment) from rfl, ArithmeticModel.reduce_translate, ← ArithmeticModel.degree_reduce P y]
      rfl
    have hz : (S.ζ P E a).centerByFirstMoment = S.ζ P E a := by
      rw [show (S.ζ P E a).centerByFirstMoment = (S.ζ P E a).translate2 (-(S.ζ P E a).firstMoment) from rfl, hm, neg_zero]
      simp
    rw [← ArithmeticModel.norm_reduce P y.centerByFirstMoment, hc, ← hn, ← hz]
    exact (key _ _).trans ((Filtration2.dist_centerByFirstMoment_le (L := (A.res P).M.Sub Unit)
        (A.res P).mass _ _).trans hd)
  · have t := Filtration2.abs_firstMoment_sub_le_dist (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFiltration P y)
        (S.ζ P E a)
    rw [ArithmeticModel.degree_reduce, hm, sub_zero] at t
    exact t.trans hd

theorem joint_estimate_of_common_prime : WittDistanceAndGramReduction := by
  intro _ _ hReductionInput hLimitInput2 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    exists_good_prime_of_card_lt S (for_most_good_primes_and S (for_most_good_primes_and S (for_most_good_primes_and S h h') hF) (hReductionInput S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.reduceFiltration P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.reduceFiltration P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : Uniform2 (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, hDistanceAux⟩ := hLimitInput2 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := hLimitInput2 S P E b a hP hU
  have hReductionDistLe : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (ArithmeticModel.lipschitz_reduce (A := A) P).dist_le_mul y y'
  have hReductionPair := ArithmeticModel.inner_le_inner_reduce (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFiltration P y) (A.reduceFiltration P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← hDistanceAux]
    have hDistViaZetaB := abs_inner_sub_le_norm_mul_dist (A.reduceFiltration P y) (A.reduceFiltration P y') (S.ζ P E b)
    have hDistViaReducedY := abs_inner_sub_le_norm_mul_dist (S.ζ P E b) (A.reduceFiltration P y) (S.ζ P E a)
    rw [inner_comm (S.ζ P E b) (A.reduceFiltration P y), inner_comm (S.ζ P E b) (S.ζ P E a), hnb] at hDistViaReducedY
    rw [ArithmeticModel.norm_reduce] at hDistViaZetaB
    have hg : 0 ≤ weightDist S b 0 := Real.sqrt_nonneg _
    have m1 : norm2 y * dist (A.reduceFiltration P y') (S.ζ P E b) ≤ e' * norm2 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (normOf_nonneg _)
    have hWeightedDistLe : weightDist S b 0 * dist (A.reduceFiltration P y) (S.ζ P E a) ≤ e * weightDist S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have hFirstAbsBounds := abs_le.1 hDistViaZetaB
    have hSecondAbsBounds := abs_le.1 hDistViaReducedY
    rw [abs_le]
    constructor <;> linarith [hFirstAbsBounds.1, hFirstAbsBounds.2, hSecondAbsBounds.1, hSecondAbsBounds.2]

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.CommonPrimeTransfer
