/- Reading edition
Establishes primality of a constant uniformizer in a power series ring and studies
differential coefficients of primitive triples under nodal reduction.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open MvPolynomial Matrix

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.SeriesExpansion.BranchDifferentialIntegrality.NodalPowerSeriesIntegrality

open ArithmeticCore.MilnorWood2.PlaneCurveHeights

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma uniformizer_dvd_iff_residue_map_zero {ϖ : O} (hϖ : Irreducible ϖ) (h : PowerSeries O) :
    algebraMap O (PowerSeries O) ϖ ∣ h ↔ PowerSeries.map (IsLocalRing.residue O) h = 0 := by
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  constructor
  · rintro ⟨q, rfl⟩
    have h0 : IsLocalRing.residue O ϖ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, hmax]
      exact Ideal.mem_span_singleton_self ϖ
    rw [map_mul, PowerSeries.algebraMap_apply, PowerSeries.map_C]
    simp [h0]
  · intro h0
    have hc : ∀ n, ϖ ∣ PowerSeries.coeff n h := by
      intro n
      have : IsLocalRing.residue O (PowerSeries.coeff n h) = 0 := by
        simpa using congrArg (PowerSeries.coeff n) h0
      rwa [IsLocalRing.residue_eq_zero_iff, hmax, Ideal.mem_span_singleton] at this
    choose b hb using hc
    refine ⟨PowerSeries.mk b, ?_⟩
    ext n
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact hb n

private lemma prime_powerSeries_uniformizer {ϖ : O} (hϖ : Irreducible ϖ) : Prime (algebraMap O (PowerSeries O) ϖ) := by
  have hPiProp := uniformizer_dvd_iff_residue_map_zero hϖ
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C] at this
    exact hϖ.ne_zero (by simpa using this)
  · intro hu
    have h0 := (hPiProp _).mp dvd_rfl
    have hu' := hu.map (PowerSeries.map (IsLocalRing.residue O))
    rw [h0] at hu'
    exact not_isUnit_zero hu'
  · intro a b hab
    rw [hPiProp, map_mul] at hab
    rcases mul_eq_zero.mp hab with h | h
    · exact Or.inl ((hPiProp a).mpr h)
    · exact Or.inr ((hPiProp b).mpr h)

private lemma exists_max_common_power {A : Type} [CommRing A] (π : A) (f : Fin 3 → A)
    (h : ∃ k, ∃ l, ¬ π ^ (k + 1) ∣ f l) : ∃ e, (∀ l, π ^ e ∣ f l) ∧ ∃ l, ¬ π ^ (e + 1) ∣ f l := by
  classical
  refine ⟨Nat.find h, fun l => ?_, Nat.find_spec h⟩
  by_cases h0 : Nat.find h = 0
  · rw [h0, pow_zero]
    exact one_dvd _
  · have hFindMin := Nat.find_min h (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
    push Not at hFindMin
    rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    exact hFindMin l

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma derivation_aeval3 {A : Type} [CommRing A] [Algebra O A] (D : Derivation O A A)
    (Y : Fin 3 → A) (P : MvPolynomial (Fin 3) O) :
    D (aeval Y P) = ∑ k, aeval Y (pderiv k P) * D (Y k) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul]
    simp only [Fin.sum_univ_three, pderiv_X, map_mul, map_add]
    fin_cases n <;> simp <;> ring

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma eval_map_algebra_map_eq_aeval2 (Y : Fin 3 → PowerSeries O) (P : MvPolynomial (Fin 3) O) :
    eval Y (map (algebraMap O (PowerSeries O)) P) = aeval Y P := by
  rw [eval_map, aeval_def]

theorem nodal_branch_differential_integrality {K : Type} [Field K]
    (ι : PowerSeries O →+* K) (hι : Function.Injective ι) {δ : ℕ} {G : CoordDual O}
    (hG : G.IsHomogeneous δ) (hResidueSmooth : IsNodal2 (map (IsLocalRing.residue O) G))
    {Y : Fin 3 → PowerSeries O} (hY : ∀ p : PowerSeries O, Prime p → ∃ j, ¬ p ∣ Y j)
    (hEvalZero71 : eval Y (map (algebraMap O (PowerSeries O)) G) = 0)
    (hSmooth38 : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0) {t : K} (i : Fin 3)
    (ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l))
    {a : O} (ha : a ≠ 0) (hPowAux4 : t * ι (algebraMap O (PowerSeries O) a) ∈ ι.range) :
    t ∈ ι.range := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hπ : Prime (algebraMap O (PowerSeries O) ϖ) := prime_powerSeries_uniformizer hϖ
  set π : PowerSeries O := algebraMap O (PowerSeries O) ϖ with hPermDef
  set D := PowerSeries.derivative (R := O) with hDDef
  simp only [pderiv_map, eval_map_algebra_map_eq_aeval2] at hEvalZero71 hSmooth38 ht
  obtain ⟨j, hj⟩ := hY π hπ
  obtain ⟨partialWitness, hPartialSpec⟩ := hSmooth38
  have hfin : ∃ k, ∃ l, ¬ π ^ (k + 1) ∣ aeval Y (pderiv l G) := by
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit hPartialSpec
    exact ⟨n, partialWitness, hn⟩
  obtain ⟨e, he, l1, hNotDvd⟩ := exists_max_common_power π (fun l => aeval Y (pderiv l G)) hfin
  set w : Fin 3 → PowerSeries O := fun k => Y j * D (Y k) - D (Y j) * Y k with hw
  have hPowDvd : ∀ k, π ^ e ∣ w k := by
    by_contra hcon
    push Not at hcon
    obtain ⟨badIndex, hNotDvdW⟩ := hcon
    have hex : ∃ k, ∃ l, ¬ π ^ (k + 1) ∣ w l :=
      ⟨e, badIndex, fun h => hNotDvdW ((pow_dvd_pow π (Nat.le_succ e)).trans h)⟩
    obtain ⟨μ, hμ, hMuSpec, hMuMax⟩ := exists_max_common_power π w hex
    have hMuLt : μ < e := by
      by_contra hle
      push Not at hle
      exact hNotDvdW ((pow_dvd_pow π hle).trans (hμ badIndex))
    choose w0 hw0 using hμ
    have hNotDvdQuot : ¬ π ∣ w0 hMuSpec := by
      intro h
      apply hMuMax
      rw [hw0 hMuSpec, pow_succ]
      exact mul_dvd_mul_left _ h
    have hH : ∀ l, π ∣ ∑ k, aeval Y (pderiv k (pderiv l G)) * w0 k := by
      intro l
      obtain ⟨h, hh⟩ := he l
      have hD : D (aeval Y (pderiv l G)) = ∑ k, aeval Y (pderiv k (pderiv l G)) * D (Y k) :=
        derivation_aeval3 D Y _
      have hE : ∑ k, Y k * aeval Y (pderiv k (pderiv l G)) = (δ - 1) • aeval Y (pderiv l G) := by
        have := congrArg (aeval Y) (hG.pderiv (i := l)).sum_X_mul_pderiv
        simpa [map_sum, map_mul, aeval_X, map_nsmul] using this
      have hDerivEval : D (aeval Y (pderiv l G)) = π ^ e * D h := by
        rw [hh, Derivation.leibniz, hPermDef, ← map_pow, Derivation.map_algebraMap, smul_zero, add_zero,
          smul_eq_mul]
      have h1 : ∑ k, aeval Y (pderiv k (pderiv l G)) * w k =
          π ^ e * (Y j * D h - D (Y j) * ((δ - 1) • h)) := by
        have hsum : ∑ k, aeval Y (pderiv k (pderiv l G)) * w k =
            Y j * D (aeval Y (pderiv l G)) - D (Y j) * ∑ k, Y k * aeval Y (pderiv k (pderiv l G)) := by
          rw [hD]
          simp only [hw, Fin.sum_univ_three]
          ring
        rw [hsum, hE, hDerivEval, hh]
        simp only [nsmul_eq_mul]
        ring
      have h2 : ∑ k, aeval Y (pderiv k (pderiv l G)) * w k =
          π ^ μ * ∑ k, aeval Y (pderiv k (pderiv l G)) * w0 k := by
        simp only [hw0, Fin.sum_univ_three]
        ring
      have h3 : π ^ μ * π ∣ π ^ μ * ∑ k, aeval Y (pderiv k (pderiv l G)) * w0 k := by
        rw [← pow_succ, ← h2, h1]
        exact dvd_mul_of_dvd_left (pow_dvd_pow π hMuLt) _
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).mp h3
    let k := IsLocalRing.ResidueField O
    let L := FractionRing (PowerSeries k)
    let _ : Algebra k L := ((algebraMap (PowerSeries k) L).comp (PowerSeries.C (R := k))).toAlgebra
    let ψ : PowerSeries O →+* L :=
      (algebraMap (PowerSeries k) L).comp (PowerSeries.map (IsLocalRing.residue O))
    have hψ : ∀ h, ψ h = 0 ↔ π ∣ h := by
      intro h
      rw [uniformizer_dvd_iff_residue_map_zero hϖ]
      simp only [ψ, RingHom.comp_apply]
      exact IsFractionRing.to_map_eq_zero_iff
    have hResidueComp : (algebraMap k L).comp (IsLocalRing.residue O) = ψ.comp (algebraMap O (PowerSeries O)) := by
      ext a
      simp [ψ, RingHom.algebraMap_toAlgebra, PowerSeries.map_C]
    have hcomp : ∀ P : MvPolynomial (Fin 3) O,
        aeval (ψ ∘ Y) (map (IsLocalRing.residue O) P) = ψ (aeval Y P) := by
      intro P
      rw [aeval_def, eval₂_map, hResidueComp, aeval_def, eval₂_comp_left]
    have he1 : 1 ≤ e := by omega
    have hy := hResidueSmooth L (ψ ∘ Y) (ψ ∘ w0) j ?_ ?_ ?_ ?_ ?_
    · exact hNotDvdQuot ((hψ _).mp (congrFun hy hMuSpec))
    · exact fun h => hj ((hψ _).mp h)
    · have hWj : w j = 0 := by simp only [hw]; ring
      rw [hw0 j] at hWj
      have : w0 j = 0 := (mul_eq_zero.mp hWj).resolve_left (pow_ne_zero _ hπ.ne_zero)
      simp [this]
    · rw [hcomp, hEvalZero71, map_zero]
    · funext l
      simp only [evalGradient, pderiv_map, hcomp, Pi.zero_apply]
      exact (hψ _).mpr ((dvd_pow_self π (by omega)).trans (he l))
    · intro l _
      simp only [Function.comp_apply, pderiv_map, hcomp, ← map_mul, ← map_sum]
      exact (hψ _).mpr (hH l)
  obtain ⟨h1, hFactorEq⟩ := he l1
  have hNotDvdH1 : ¬ π ∣ h1 := by
    intro h
    apply hNotDvd
    rw [hFactorEq, pow_succ]
    exact mul_dvd_mul_left _ h
  have hCrossEq : Y j * (Y ⨯₃ fun k => D (Y k)) l1 = (Y ⨯₃ w) l1 := by
    simp only [hw, cross_apply]
    fin_cases l1 <;> simp <;> ring
  have hDvd13 : π ^ e ∣ Y j * (Y ⨯₃ fun k => D (Y k)) l1 := by
    rw [hCrossEq]
    simp only [cross_apply]
    fin_cases l1 <;> simp <;>
      exact dvd_sub (dvd_mul_of_dvd_right (hPowDvd _) _) (dvd_mul_of_dvd_right (hPowDvd _) _)
  obtain ⟨q, hq⟩ := hDvd13
  have hIotaPowNe : ∀ n, ι (π ^ n) ≠ 0 := fun n =>
    (map_ne_zero_iff ι hι).mpr (pow_ne_zero _ hπ.ne_zero)
  have key : t * ι (h1 * Y j) = ι (Y i ^ (δ - 3) * q) := by
    have h := ht l1
    rw [hFactorEq] at h
    apply mul_left_cancel₀ (hIotaPowNe e)
    calc ι (π ^ e) * (t * ι (h1 * Y j)) = (t * ι (π ^ e * h1)) * ι (Y j) := by
          simp only [map_mul]; ring
      _ = ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => D (Y k)) l1) * ι (Y j) := by rw [h]
      _ = ι (Y i ^ (δ - 3) * (Y j * (Y ⨯₃ fun k => D (Y k)) l1)) := by simp only [map_mul]; ring
      _ = ι (π ^ e) * ι (Y i ^ (δ - 3) * q) := by rw [hq]; simp only [map_mul]; ring
  obtain ⟨b, hb⟩ := hPowAux4
  obtain ⟨r, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hd : ¬ π ∣ h1 * Y j := fun h => (hπ.dvd_or_dvd h).elim hNotDvdH1 hj
  have hMulEq2 : b * (h1 * Y j) = algebraMap O (PowerSeries O) a * (Y i ^ (δ - 3) * q) := by
    apply hι
    rw [map_mul, hb, map_mul ι (algebraMap O (PowerSeries O) a), ← key]
    ring
  have hPowDvdB : π ^ r ∣ b := by
    apply hπ.pow_dvd_of_dvd_mul_right r hd
    rw [hMulEq2, hu, map_mul, map_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨b', hb'⟩ := hPowDvdB
  have hIotaEq : ι (π ^ r) * ι b' = ι (π ^ r) * (t * ι (algebraMap O (PowerSeries O) u)) := by
    rw [← map_mul, ← hb', hb, hu, map_mul, map_pow, map_mul, map_pow]
    ring
  have h2' := mul_left_cancel₀ (hIotaPowNe r) hIotaEq
  refine ⟨b' * algebraMap O (PowerSeries O) (↑u⁻¹ : O), ?_⟩
  rw [map_mul, h2', mul_assoc, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    map_one, map_one, mul_one]

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.SeriesExpansion.BranchDifferentialIntegrality.NodalPowerSeriesIntegrality
