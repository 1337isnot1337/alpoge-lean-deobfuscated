/- Reading edition
Transfers a lower bound for a prime field interpolation pairing to the algebraic closure
while accounting for errors in the interpolation data and paired element.
-/

module

public import P.Zeta.T.TranslationChartFibreTransfer

@[expose] public section

noncomputable section

namespace ZetaTheory.InterpolationGramBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.EvaluationPoints

open Classical in
theorem transfer_fibre_gram_lower_to_closure (w : ZeroEstimates.Setup2) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (fieldElement : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ pairing2 (fibreInterp (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) fieldElement)
    (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F) {δ δ' : ℝ} (hDeltaLower3 : 0 ≤ δ)
    (hz : ∀ v, dist (z (intLiftPoints P ν v)) ((w.core P).shiftIncrement (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).shiftIncrement fieldElement) ≤ δ') :
    b - (k * δ * norm2 y + δ' * ∑ v ∈ (Finset.univ.image fun v =>
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), norm2 (zc v)) ≤
      pairing2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P ν)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hCEq
  set imageSet : Finset (OnePoint (algClosureZMod P)) := Finset.univ.image (intLiftPoints P ν) with hNLeK
  set r := AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have hMapCast : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = intLiftPoints P ν v := fun v => by
    rw [hr, embedding_intCast]; rfl
  have hC : C.map r = imageSet := by
    rw [hCEq, hNLeK, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun t => (w.core P).shiftIncrement (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
    rw [hr, embedding_intCast]
  have e1 : pairing2 (fibreInterp (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) fieldElement =
      pairing2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ((w.core P).shiftIncrement fieldElement) := by
    rw [ZetaTheory.IsAdmissibleZeta.isPadicScaling.gram_fibre_interp_eq_lifted_gram w P C zc _ fieldElement, hC, hs]
  have hDeltaPrimeNonneg : 0 ≤ δ' := dist_nonneg.trans hy
  have hDistZZ : ∀ t ∈ imageSet, dist (z t) (z' t) ≤ δ := by
    intro t ht
    rw [hNLeK, Finset.mem_image] at ht
    obtain ⟨v, -, rfl⟩ := ht
    have : z' (intLiftPoints P ν v) = (w.core P).shiftIncrement (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
      rw [← hMapCast v]
      exact congrArg (fun x => (w.core P).shiftIncrement (zc x)) (hinv _)
    rw [this]; exact hz v
  have hcard : (imageSet.card : ℝ) ≤ k := by
    have h2 : imageSet.card ≤ k := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := intLiftPoints P ν)
    exact_mod_cast h2
  have hlip : dist (supportFiberLimit (P : ℕ) imageSet z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
      (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ≤ k * δ := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    calc ∑ t ∈ imageSet, dist (z t) (z' t) ≤ ∑ _t ∈ imageSet, δ := Finset.sum_le_sum hDistZZ
      _ = imageSet.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * δ := mul_le_mul_of_nonneg_right hcard hDeltaLower3
  have hn' : norm2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ≤ ∑ v ∈ C, norm2 (zc v) := by
    refine (norm_supportFiberLimit_le _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show norm2 ((w.core P).shiftIncrement (zc (Function.invFun r (r v)))) = norm2 (zc v)
    rw [hinv]
    exact (Core.gram_norm_pushforward (w.core P) (zc v) (zc v)).2
  have m1 := abs_inner_sub_le_norm_mul_dist y (supportFiberLimit (P : ℕ) imageSet z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
    (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
  have hFiberDistAux := abs_inner_sub_le_norm_mul_dist (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y ((w.core P).shiftIncrement fieldElement)
  rw [inner_comm y, inner_comm y] at m1
  have a1 := neg_abs_le (pairing2 (supportFiberLimit (P : ℕ) imageSet z ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y -
    pairing2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y)
  have a2 := neg_abs_le (pairing2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) y -
    pairing2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ((w.core P).shiftIncrement fieldElement))
  have hny := normOf_nonneg y
  have hNormYMulDistBound : norm2 y * dist (supportFiberLimit (P : ℕ) imageSet z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
      (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) ≤ norm2 y * (k * δ) :=
    mul_le_mul_of_nonneg_left hlip hny
  have hNormFiberMulDistBound : norm2 (supportFiberLimit (P : ℕ) imageSet z' ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) * dist y ((w.core P).shiftIncrement fieldElement) ≤
      (∑ v ∈ C, norm2 (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((normOf_nonneg _).trans hn')
  rw [e1] at hwit
  nlinarith

end ZetaTheory.InterpolationGramBounds
