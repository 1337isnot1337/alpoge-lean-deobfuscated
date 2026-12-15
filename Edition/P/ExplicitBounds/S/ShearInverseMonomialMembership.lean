/- Reading edition
Analyses the inverse shear on monomials, comparing with relation evaluations and an
auxiliary monomial, to show admissible low-weight monomials map into the auxiliary span
plus relations.
-/

import P.ExplicitBounds.C.CopyEmbeddingCompatibility
import P.ExplicitBounds.T.TorusDivisibilityAndWeightSplitting
import P.ExplicitBounds.S.ShearSubstitutionWeightBounds
import P.ExplicitBounds.S.ShearSupportAdmissibility

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

private theorem monomial_mem_weightAtMost {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {a : WittMultiIndex dep} {γ : ℝ} (h : indexWeight p ω a ≤ γ) :
    (monomial a (1 : K) : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun b hb => by rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem indexWeight_congr {p : ℕ} {ι : Type} {dep : ι → ℕ} {ω ω' : ι → ℝ} {a : WittMultiIndex dep}
    (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) : indexWeight p ω a = indexWeight p ω' a := by
  simp only [indexWeight, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v hWitness => by rw [h v hWitness]

private def collapseCoordIdx {r m : ℕ} (w : CoordIndex (uniformDepth r m)) :
    CoordIndex (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = ArithmeticCore.HeightElimination.AuxVar2.prodB then 1 else 0, w.1.2), w.2⟩

private theorem indexWeight_mapDomain_collapse (p : ℕ) {r m : ℕ} (A : WittMultiIndex (uniformDepth r m)) :
    indexWeight p 1 (A.mapDomain collapseCoordIdx) = indexWeight p 1 A := by
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  rfl

private def auxiliaryExponent (p r m : ℕ) : WittMultiIndex (uniformDepth r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1),
    Finsupp.single (zeroCoordIdx (ArithmeticCore.HeightElimination.AuxVar2.u v j)) ((ex r j - 1) * p ^ m)

private theorem frobenius_auxiliary_eq_monomial (p : ℕ) [Fact p.Prime] (r m : ℕ) :
    wittFrobeniusSubstitution p (uniformDepth r m) (PrimeFieldClosure p) (map (Int.castRingHom _) (ArithmeticCore.HeightElimination.auxiliary_structure_of_components r)) =
      monomial (auxiliaryExponent p r m) 1 := by
  simp only [auxiliaryExponent, monomial_sum_one, ← X_pow_eq_monomial, ArithmeticCore.HeightElimination.auxiliary_structure_of_components, map_prod, map_pow,
      map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [wittFrobeniusSubstitution, aeval_X, wittVariables, WittVector.coeff_mk, uniformDepth, Nat.add_sub_cancel,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [← pow_mul, mul_comm]
  rfl

private theorem smul_auxiliaryExponent_le (p r m G : ℕ) {R : WittMultiIndex (uniformDepth r m)}
    (hR : ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ex r j →
      (ex r j - 1) * G * p ^ m ≤ R (zeroCoordIdx (ArithmeticCore.HeightElimination.AuxVar2.u v j))) :
    G • auxiliaryExponent p r m ≤ R := by
  intro w
  simp only [Finsupp.smul_apply, smul_eq_mul, auxiliaryExponent, Finsupp.finsetSum_apply]
  by_cases hw : ∃ v j, zeroCoordIdx (ArithmeticCore.HeightElimination.AuxVar2.u v j) = w
  · obtain ⟨v, j, rfl⟩ := hw
    have hinj : ∀ v' j', zeroCoordIdx (m := m) (ArithmeticCore.HeightElimination.AuxVar2.u v' j') = zeroCoordIdx
        (ArithmeticCore.HeightElimination.AuxVar2.u v j) ↔
        v' = v ∧ j' = j := by
      refine fun v' j' => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
      simpa [zeroCoordIdx] using congrArg (fun w : CoordIndex (uniformDepth r m) => w.1.1) h
    simp only [Finsupp.single_apply, hinj]
    rw [Fintype.sum_eq_single v fun v' hWitness => by simp [hWitness],
      Fintype.sum_eq_single j fun j' hj => by simp [hj]]
    simp only [and_self, ↓reduceIte]
    rcases lt_or_ge (ex r j) 2 with he | he
    · simp [show ex r j - 1 = 0 by omega]
    · exact (le_of_eq (by ring)).trans (hR v j he)
  · simp only [not_exists] at hw
    simp [hw]

private theorem shearInverse_monomial_of_disjoint (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (b : WittMultiIndex (uniformDepth r m))
    (hb : ∀ w ∈ b.support, w.1.1 ∉ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset
        (ArithmeticCore.HeightElimination.AuxVar2 r))) :
    shearInverse p (PrimeFieldClosure p) r m (monomial b 1) = monomial b 1 := by
  rw [aeval_unique (shearInverse p (PrimeFieldClosure p) r m), aeval_monomial, monomial_eq, map_one, C_1,
    one_mul, one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  have hy := hb _ hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact congrArg (· ^ b w) (shearInverse_X_of_ne p r m w.1.1 w.1.2 w.2 hy.1 hy.2)

private theorem ev_relationFamily_monomial_eq (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (A : WittMultiIndex (uniformDepth r m))
    (hA : ∀ w ∈ A.support, w.1.1 ∈ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset
        (ArithmeticCore.HeightElimination.AuxVar2 r))) :
    ev (PrimeFieldClosure p) (fun _ : Fin 7 => m + 1) (relationWittTuple p (PrimeFieldClosure p) r m)
      (monomial (A.mapDomain collapseCoordIdx) 1) = shearInverse p (PrimeFieldClosure p) r m (monomial A 1) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _, aeval_unique (shearInverse p (PrimeFieldClosure p) r m), aeval_monomial, map_one,
    one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  obtain ⟨⟨y, j⟩, hj⟩ := w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA _ hw with rfl | rfl
  · exact congrArg (· ^ A _) (shearInverse_X_first_coord p r m j hj).symm
  · exact congrArg (· ^ A _) (shearInverse_X_second_coord p r m j hj).symm

private theorem shearInverse_monomial_mem (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hk : auxDegreeBound r s l m ≤ k) (a : WittMultiIndex (uniformDepth r m))
    (h₁ : indexWeight p 1 a ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * ((2 * ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ))
    (h₂ : indexWeight p (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB}) a ≤ ((2 * ArithmeticCore.HeightElimination.baseMultiplicity m *
        (l + s) : ℕ) : ℝ))
    (ha : admissibleMonomial p r s l m a) :
    shearInverse p (PrimeFieldClosure p) r m (monomial a 1) ∈
      (Submodule.span (PrimeFieldClosure p) {frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.energy ^ (ArithmeticCore.HeightElimination.baseMultiplicity m * (l
          - (2 * s + 1)))} ⊔
        relationSubspace p (PrimeFieldClosure p) r m k) *
          weightAtMost p (uniformDepth r m) _ 1 (auxDegreeBound r s l m) := by
  classical
  set D : ℝ := ((2 * ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s) : ℕ) : ℝ) with hD
  set G := ArithmeticCore.HeightElimination.baseMultiplicity m * (l - (2 * s + 1))
  set A := a.filter
      fun w => w.1.1 ∈ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r))
  set R := a.filter
      fun w => w.1.1 ∉ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r))
  have hAs : ∀ w ∈ A.support, w.1.1 ∈ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset
      (ArithmeticCore.HeightElimination.AuxVar2 r)) := fun w hw =>
    by_contra fun h => Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ h)
  have hRs : ∀ w ∈ R.support, w.1.1 ∉ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset
      (ArithmeticCore.HeightElimination.AuxVar2 r)) := fun w hw h =>
    Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ (not_not.2 h))
  have hAddSplit : A + R = a := Finsupp.filter_add_filter_not a _
  have hOneNonneg : ∀ y : ArithmeticCore.HeightElimination.AuxVar2 r, (0 : ℝ) ≤ (1 : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) y := fun _ => zero_le_one
  have hAa : indexWeight p (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB}) a = indexWeight p 1 A := by
    have hRestWeightZero : indexWeight p (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB}) R = 0 := by
      rw [indexWeight_congr (ω' := 0) fun w hw => by simp [indicatorWeight2, hRs w hw]]
      simp [indexWeight, Finsupp.weight_apply, Finsupp.sum]
    rw [← hAddSplit, multiIndexWeight_add, hRestWeightZero, add_zero, indexWeight_congr (ω' := 1) fun w hw => by simp [indicatorWeight2, hAs w hw]]
  have hAD : indexWeight p 1 A ≤ D := hAa ▸ h₂
  have hWeightSumBound : indexWeight p 1 A + indexWeight p 1 R ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * D := by rwa [← multiIndexWeight_add, hAddSplit]
  have hWeightANonneg := indexWeight_nonneg (p := p) hOneNonneg A
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hAddTwoLeSixPow : (r : ℝ) + 2 ≤ 6 * r ^ 4 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [pow_le_pow_left₀ zero_le_two this 3]
  have hAuxDegreeEq : (auxDegreeBound r s l m : ℝ) = 18 * r ^ 4 * D := by
    rw [hD, auxDegreeBound]; push_cast; ring
  have hScaledDLeK : 18 * (r : ℝ) ^ 4 * D ≤ k := hAuxDegreeEq ▸ (by exact_mod_cast hk)
  have hDLeScaledD : D ≤ 18 * (r : ℝ) ^ 4 * D := by nlinarith
  have hsplit : shearInverse p (PrimeFieldClosure p) r m (monomial a 1) =
      shearInverse p (PrimeFieldClosure p) r m (monomial A 1) * monomial R 1 := by
    rw [← hAddSplit, ← shearInverse_monomial_of_disjoint p r m R hRs, ← map_mul, monomial_mul_monomial,
      one_mul]
  have hShearMonomialMem : shearInverse p (PrimeFieldClosure p) r m (monomial A 1) ∈
      weightAtMost p (uniformDepth r m) (PrimeFieldClosure p) 1 (6 * r ^ 4 * indexWeight p 1 A) :=
    shearInverse_mem_weightAtMost p r m hr _ _ (monomial_mem_weightAtMost le_rfl)
  rcases ha with hz | hz
  ·
    have hI : shearInverse p (PrimeFieldClosure p) r m (monomial A 1) ∈ relationSubspace p (PrimeFieldClosure p) r m k := by
      rw [← ev_relationFamily_monomial_eq p r m A hAs, relationSubspace, ArithmeticCore.relationSpace]
      refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨mem_weightedDegGeOne.2 fun b hb => ?_,
        monomial_mem_weightAtMost ?_⟩)
      · rw [Finset.mem_singleton.1 (support_monomial_subset hb), indexWeight_mapDomain_collapse,
          ← hAa]
        exact hz
      · rw [indexWeight_mapDomain_collapse]
        linarith
    rw [hsplit]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right hI) (monomial_mem_weightAtMost ?_)
    rw [hAuxDegreeEq]
    nlinarith [mul_nonneg (sub_nonneg.2 hAddTwoLeSixPow) hD0]
  ·
    set E := auxiliaryExponent p r m
    set ψ := frobeniusVar p (PrimeFieldClosure p) r m ArithmeticCore.HeightElimination.AuxVar2.energy
    have hle : G • E ≤ R := smul_auxiliaryExponent_le p r m G fun v j he =>
      (hz v j he).trans_eq (Finsupp.filter_apply_pos _ _ (by simp [zeroCoordIdx])).symm
    set R' := R - G • E
    have hR' : G • E + R' = R := add_tsub_cancel_of_le hle
    have hWeightENonneg := indexWeight_nonneg (p := p) hOneNonneg E
    have hRestWeightSplit : (G : ℝ) * indexWeight p 1 E + indexWeight p 1 R' = indexWeight p 1 R := by
      rw [← hR', multiIndexWeight_add]
      simp only [indexWeight, map_nsmul, nsmul_eq_mul]
    have hOneLeK : 1 ≤ k := by
      refine le_trans (Nat.pos_of_ne_zero ?_) hk
      unfold auxDegreeBound ArithmeticCore.HeightElimination.baseMultiplicity
      have : 0 < l + s := by omega
      positivity
    have hrel : ψ - monomial E 1 ∈ relationSubspace p (PrimeFieldClosure p) r m k := by
      have := frobenius_rel_mem_relationSubspace p r m k 6 hOneLeK
      rw [show ArithmeticCore.HeightElimination.rel r 6 = X ArithmeticCore.HeightElimination.AuxVar2.energy - ArithmeticCore.HeightElimination.auxiliary_structure_of_components r from rfl, map_sub,
          map_X, map_sub, frobenius_auxiliary_eq_monomial] at this
      exact this
    have hψ : ψ ∈ weightAtMost p (uniformDepth r m) (PrimeFieldClosure p) 1 1 := by
      simpa [ψ, frobeniusVar] using frobeniusLift_mem_weightAtMost2 (p := p) (dep := uniformDepth r m)
        (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (PrimeFieldClosure p) (ArithmeticCore.HeightElimination.AuxVar2.energy : ArithmeticCore.HeightElimination.AuxVar2 r))
    have hMonomialFactor : (monomial R (1 : PrimeFieldClosure p)) = monomial E 1 ^ G * monomial R' 1 := by
      rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, hR']
    set S := ∑ i ∈ Finset.range G, ψ ^ i * monomial E 1 ^ (G - 1 - i)
    have hGeomSumMul : S * (ψ - monomial E 1) = ψ ^ G - monomial E 1 ^ G := geom_sum₂_mul _ _ _
    have hS : S ∈ weightAtMost p (uniformDepth r m) (PrimeFieldClosure p) 1 (G + G * indexWeight p 1 E) := by
      refine Submodule.sum_mem _ fun i hi => mem_weight_at_most_of_le
        (mul_mem_weightAtMost (pow_mem_weight_le hψ i) (pow_mem_weight_le (monomial_mem_weightAtMost le_rfl) _)) ?_
      have h₁ : (i : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hi).le
      have h₂ : ((G - 1 - i : ℕ) : ℝ) ≤ G := by exact_mod_cast by omega
      nlinarith
    set c := shearInverse p (PrimeFieldClosure p) r m (monomial A 1) * monomial R' 1
    have hc : c ∈ weightAtMost p (uniformDepth r m) (PrimeFieldClosure p) 1 (6 * r ^ 4 * indexWeight p 1 A + indexWeight p 1 R') :=
      mul_mem_weightAtMost hShearMonomialMem (monomial_mem_weightAtMost le_rfl)
    have hGLeD : (G : ℝ) ≤ D := by
      rw [hD]
      exact_mod_cast (Nat.mul_le_mul_left (ArithmeticCore.HeightElimination.baseMultiplicity m)
          (by omega : l - (2 * s + 1) ≤ 2 * (l + s))).trans
        (by ring_nf; rfl)
    have heq : shearInverse p (PrimeFieldClosure p) r m (monomial a 1) =
        ψ ^ G * c - (ψ - monomial E 1) * (S * c) := by
      rw [hsplit, hMonomialFactor]
      linear_combination c * hGeomSumMul
    rw [heq, hAuxDegreeEq]
    have hWeightGapMulNonneg := mul_nonneg (sub_nonneg.2 hAD) (by linarith : (0 : ℝ) ≤ 6 * r ^ 4 - 1)
    have hGapMulDNonneg := mul_nonneg (sub_nonneg.2 hAddTwoLeSixPow) hD0
    have hGE := mul_nonneg (Nat.cast_nonneg G) hWeightENonneg
    refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) (mem_weight_at_most_of_le hc ?_))
      (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (mem_weight_at_most_of_le (mul_mem_weightAtMost hS hc) ?_))
    · nlinarith
    · nlinarith

theorem shearInverse_mem_aux_sup (p : ℕ) [Fact p.Prime] (r s l m k : ℕ)
    (P : CoordPolynomial (PrimeFieldClosure p) (constantDepth 2 (m + 1))) (CoordinateFamily : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : auxDegreeBound r s l m ≤ k)
    (hP : P ∈ hasSizeBound p (PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s)
    (hE : ev (p := p) (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (torusPairFamily p (PrimeFieldClosure p) r m) P =
      (frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitA * frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitB) ^ gapExponent
          r s l m * CoordinateFamily) :
    CoordinateFamily ∈ (Submodule.span (PrimeFieldClosure p) {frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.energy ^ (ArithmeticCore.HeightElimination.baseMultiplicity m *
        (l - (2 * s + 1)))} ⊔
        relationSubspace p (PrimeFieldClosure p) r m k) *
      weightAtMost p (uniformDepth r m) _ 1 (auxDegreeBound r s l m) := by
  obtain ⟨preimage, hPreimage, h₁, h₂, h₃, h₄, h₅⟩ := exists_preimage_of_auxiliarySpace p r s l m P hr hl hp hP
  obtain rfl := eq_of_torus_pow_mul_eq p r m _ CoordinateFamily preimage (hE.symm.trans hPreimage)
  obtain ⟨hd, hDegreeAux⟩ := weightAtMost_pair_of_singletons p r s l m CoordinateFamily hr hl h₁ h₂ h₃ h₄ h₅
  obtain ⟨hs, hsab⟩ := shearForward_mem_weightAtMost p r m hr _ _ CoordinateFamily (Nat.cast_nonneg _) hd hDegreeAux
  have hPreimageEval := admissible_support_of_ev_eq p r s l m P CoordinateFamily hr hl hp hP hE
  rw [← shearInverse_shearForward p r m CoordinateFamily, (shearForward p (PrimeFieldClosure p) r m CoordinateFamily).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [show ∀ c : PrimeFieldClosure p, monomial a c = c • monomial a 1 from fun c => by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ (shearInverse_monomial_mem p r s l m k hr hl hk a ?_
    (mem_weightAtMost_iff.1 hsab a ha) (hPreimageEval a ha))
  have := mem_weightAtMost_iff.1 hs a ha
  push_cast at this ⊢
  linarith

end ArithBounds.AlgebraicStep
