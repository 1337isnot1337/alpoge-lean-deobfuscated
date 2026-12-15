/- Reading edition
Develops residue fields of the base valuation, their algebraic closedness, comap residue
algebras and Hensel-style separability, then characterises sup-norm compatibility through
linear independence of residues.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.R.ResidueTranscendenceOfGaussValuations

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.Constructions2
open Dual IsLocalRing Polynomial ResidueFieldReduction
open scoped NNReal

abbrev baseResidueField2 (s : FinitePlace5) : Type := ResidueField s.v.valuationSubring

theorem base_residue_field_isAlgClosed (s : FinitePlace5) : IsAlgClosed (baseResidueField2 s) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨P, hPp, hPdeg, hPMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ residue_surjective p)) hp
  have hinj : Function.Injective (algebraMap s.v.valuationSubring AlgebraicNumbers3) := Subtype.val_injective
  have hDegNe : (P.map (algebraMap s.v.valuationSubring AlgebraicNumbers3)).degree ≠ 0 := by
    refine (Polynomial.natDegree_pos_iff_degree_pos.1 ?_).ne'
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hPdeg]
    exact Irreducible.natDegree_pos hirr
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hDegNe
  have hint : IsIntegral s.v.valuationSubring r := ⟨P, hPMonic, by rw [← Polynomial.eval_map]; exact hr⟩
  obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue _ r', ?_⟩
  have h0 : P.eval r' = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hr
  rw [← hPp, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

theorem isSeparable_of_simple_root {K Y : Type} [Field K] [Field Y] [Algebra K Y] (L : IntermediateField K Y)
    (p : Y[X]) (hp : ∀ i, p.coeff i ∈ L) {t : Y} (h0 : p.eval t = 0) (h1 : p.derivative.eval t ≠ 0) :
    IsSeparable L t := by
  obtain ⟨liftPoly, hLiftMap⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L Y) p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩)
  have hLiftNe : liftPoly ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hLiftMap
    rw [← hLiftMap] at h1
    simp at h1
  have hAevalZero : aeval t liftPoly = 0 := by rw [aeval_def, ← eval_map, hLiftMap, h0]
  have hint : IsIntegral L t := (isAlgebraic_iff_isIntegral).1 ⟨liftPoly, hLiftNe, hAevalZero⟩
  obtain ⟨r, hr⟩ := minpoly.dvd L t hAevalZero
  have hm0 : ((minpoly L t).map (algebraMap L Y)).eval t = 0 := by
    rw [eval_map, ← aeval_def, minpoly.aeval]
  have hd : ((minpoly L t).map (algebraMap L Y)).derivative.eval t ≠ 0 := by
    intro h
    apply h1
    rw [← hLiftMap, hr, Polynomial.map_mul, Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, h, hm0,
      zero_mul, zero_mul, add_zero]
  have hNonzero : (minpoly L t).derivative ≠ 0 := by
    intro h
    apply hd
    rw [Polynomial.derivative_map, h, Polynomial.map_zero, eval_zero]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 hNonzero

section Valued
variable {X : Type} [Field X] [Algebra AlgebraicNumbers3 X] (s : FinitePlace5) (v : Valuation X ℝ≥0)
  (hc : ∀ c, v (algebraMap AlgebraicNumbers3 X c) = s.v c) {g : ℕ}

abbrev baseResidueAlgebra : Algebra (baseResidueField2 s) (ResidueField v.valuationSubring) :=
  (ResidueField.map (valuationSubringMap2 s v hc)).toAlgebra

theorem residue_aeval2 (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    (h : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) ≤ 1) :
    letI := baseResidueAlgebra s v hc
    residue v.valuationSubring ⟨_, h⟩ = MvPolynomial.aeval (residueCoordinates v U hU) (P.map (residue _)) := by
  letI := baseResidueAlgebra s v hc
  have he : (⟨_, h⟩ : v.valuationSubring) =
      MvPolynomial.eval₂ (valuationSubringMap2 s v hc) (fun i => (⟨U i, hU i⟩ : v.valuationSubring)) P :=
    Subtype.ext (coe_eval_two_frame s v hc U hU P).symm
  rw [he, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1

theorem gauss_aeval_eq_one_of_unit_coeff (U : Fin g → X) (hG : IsGaussValuation s.v v U) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    {d} (hd : s.v (P.coeff d : AlgebraicNumbers3) = 1) : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) = 1 := by
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d' _ => ?_) (Finset.le_sup_of_le (b := d) ?_ ?_)
  · rw [MvPolynomial.coeff_map]; exact (P.coeff d').2
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show (P.coeff d : AlgebraicNumbers3) = s.v.valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact zero_ne_one hd
  · rw [MvPolynomial.coeff_map]; exact hd.ge

theorem integral_coeffs_of_aeval_le_one (U : Fin g → X) (hG : IsGaussValuation s.v v U) (P : MvPolynomial (Fin g) AlgebraicNumbers3)
    (h : v (MvPolynomial.aeval U P) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, P = P'.map s.v.valuationSubring.subtype := by
  have hmem : P ∈ Set.range (MvPolynomial.map s.v.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [hG] at h
    exact (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd).trans h
  obtain ⟨P', hP'⟩ := hmem
  exact ⟨P', hP'.symm⟩

theorem mem_adjoin_of_mem3 (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : IsGaussValuation s.v v U) {y : X}
    (hy : y ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range U)) (hy1 : v y ≤ 1) :
    letI := baseResidueAlgebra s v hc
    residue v.valuationSubring ⟨y, hy1⟩ ∈
      IntermediateField.adjoin (baseResidueField2 s) (Set.range (residueCoordinates v U hU)) := by
  letI := baseResidueAlgebra s v hc
  set L := IntermediateField.adjoin (baseResidueField2 s) (Set.range (residueCoordinates v U hU))
  have hEvalBound : ∀ (P : MvPolynomial (Fin g) s.v.valuationSubring) h,
      residue v.valuationSubring ⟨MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype), h⟩ ∈ L := by
    intro P h
    rw [residue_aeval2 s v hc U hU P h]
    refine IntermediateField.algebra_adjoin_le_adjoin _ _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := ht
  by_cases hQ : Q = 0
  · have : (⟨_, hy1⟩ : v.valuationSubring) = 0 := Subtype.ext (by simp [hQ])
    rw [this, map_zero]
    exact zero_mem L
  obtain ⟨c, Q', hc0, hQProp, d, hd⟩ := GaussResidueTranscendence.exists_primitive_normalization2 s.v Q hQ
  have hAux := gauss_aeval_eq_one_of_unit_coeff s v U hG Q' hd
  have hFactor : MvPolynomial.aeval U Q = algebraMap AlgebraicNumbers3 X c * MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype) := by
    rw [hQProp, map_mul, MvPolynomial.aeval_C]
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have hValEq : v (MvPolynomial.aeval U Q) = s.v c := by rw [hFactor, map_mul, hAux, mul_one, hc]
  have hAevalNe : MvPolynomial.aeval U Q ≠ 0 := by
    intro h0; rw [h0, map_zero] at hValEq; exact hvc.ne' hValEq.symm
  have hP1 : v (MvPolynomial.aeval U (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
    have hy' : v (MvPolynomial.aeval U P) ≤ s.v c := by
      have h2 : v (MvPolynomial.aeval U P / MvPolynomial.aeval U Q) ≤ 1 := hy1
      rw [map_div₀, hValEq, div_le_one hvc] at h2
      exact h2
    rw [map_mul, MvPolynomial.aeval_C, map_mul, hc, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 hy'
  obtain ⟨P', hPFactorEq⟩ := integral_coeffs_of_aeval_le_one s v U hG _ hP1
  have hPFactor : MvPolynomial.aeval U P = algebraMap AlgebraicNumbers3 X c * MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype) := by
    rw [← hPFactorEq, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have hcMapNe : algebraMap AlgebraicNumbers3 X c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hValLeOne : v (MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype)) ≤ 1 := by
    rw [← hPFactorEq]; exact hP1
  have hQValLe : v (MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype)) ≤ 1 := hAux.le
  have hmul : (⟨_, hy1⟩ : v.valuationSubring) * ⟨_, hQValLe⟩ = ⟨_, hValLeOne⟩ := by
    apply Subtype.ext
    change MvPolynomial.aeval U P / MvPolynomial.aeval U Q * _ = _
    rw [hPFactor, hFactor, mul_div_mul_left _ _ hcMapNe, div_mul_cancel₀]
    intro h0
    rw [h0, map_zero] at hAux
    exact zero_ne_one hAux
  have hres := congrArg (residue v.valuationSubring) hmul
  rw [map_mul] at hres
  have hNonzero : residue v.valuationSubring ⟨_, hQValLe⟩ ≠ 0 := by
    rw [Ne, ResidueFieldReduction.residue_eq_zero_iff3]
    exact fun h => (lt_irrefl _ (hAux ▸ h))
  rw [← eq_div_iff hNonzero] at hres
  rw [hres]
  exact div_mem (hEvalBound P' hValLeOne) (hEvalBound Q' hQValLe)

theorem residue_separable (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : IsGaussValuation s.v v U) {x : X}
    (hx : v x ≤ 1) (q : X[X]) (hq : ∀ i, q.coeff i ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range U))
    (hCoeffLe18 : ∀ i, v (q.coeff i) ≤ 1) (h0 : v (q.eval x) < 1) (h1 : v (q.derivative.eval x) = 1) :
    letI := baseResidueAlgebra s v hc
    IsSeparable (IntermediateField.adjoin (baseResidueField2 s) (Set.range (residueCoordinates v U hU)))
      (residue v.valuationSubring ⟨x, hx⟩) := by
  letI := baseResidueAlgebra s v hc
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap v.valuationSubring X) q).2
      fun n => ⟨⟨q.coeff n, hCoeffLe18 n⟩, rfl⟩)
  have hLiftEval : ∀ (p : v.valuationSubring[X]) (z : v.valuationSubring),
      ((p.eval z : v.valuationSubring) : X) = (p.map (algebraMap v.valuationSubring X)).eval (z : X) := by
    intro p z
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (algebraMap v.valuationSubring X) z).symm
  refine isSeparable_of_simple_root _ (q'.map (residue _)) (fun i => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    have hCoeffEq : ((q'.coeff i : v.valuationSubring) : X) = q.coeff i := by
      rw [← hq', Polynomial.coeff_map]; rfl
    have : q'.coeff i = ⟨q.coeff i, hCoeffLe18 i⟩ := Subtype.ext hCoeffEq
    rw [this]
    exact mem_adjoin_of_mem3 s v hc U hU hG (hq i) (hCoeffLe18 i)
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom, ResidueFieldReduction.residue_eq_zero_iff3, hLiftEval, hq']
    exact h0
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, Ne, ResidueFieldReduction.residue_eq_zero_iff3, hLiftEval,
      ← Polynomial.derivative_map, hq', h1]
    exact lt_irrefl _

end Valued

section Embedding
variable {E Ω : Type} [Field E] [Field Ω] (w : Valuation Ω ℝ≥0) (f : E →+* Ω) {g : ℕ}

def valuationSubringComap : (w.comap f).valuationSubring →+* w.valuationSubring :=
  (f.comp (w.comap f).valuationSubring.subtype).codRestrict w.valuationSubring fun a => a.2

theorem valuationSubringComap_coe (a : (w.comap f).valuationSubring) : ((valuationSubringComap w f a : w.valuationSubring) : Ω) = f a := rfl

instance : IsLocalHom (valuationSubringComap w f) :=
  ⟨fun a ha => (ResidueFieldReduction.isUnit_iff_val_eq_one (w.comap f) a).2 ((ResidueFieldReduction.isUnit_iff_val_eq_one w _).1 ha)⟩

abbrev residueComapAlgebra : Algebra (ResidueField (w.comap f).valuationSubring) (ResidueField w.valuationSubring) :=
  (ResidueField.map (valuationSubringComap w f)).toAlgebra

theorem residues_algebraicIndependent_of_gauss (t : Fin g → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (h : letI := f.toAlgebra; IsGaussValuation (w.comap f) w t) :
    letI := residueComapAlgebra w f
    AlgebraicIndependent (ResidueField (w.comap f).valuationSubring) (residueCoordinates w t ht) := by
  letI := residueComapAlgebra w f
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective Q
  by_contra hNonzero
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNonzero
  rw [MvPolynomial.coeff_map, Ne, ResidueFieldReduction.residue_eq_zero_iff3, not_lt] at hd
  have hcoe : ((MvPolynomial.eval₂ (valuationSubringComap w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P :
      w.valuationSubring) : Ω) =
        (letI := f.toAlgebra; MvPolynomial.aeval t (P.map (w.comap f).valuationSubring.subtype)) := by
    letI := f.toAlgebra
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype (valuationSubringComap w f) _ P
  have hres : residue _ (MvPolynomial.eval₂ (valuationSubringComap w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P) =
      MvPolynomial.aeval (residueCoordinates w t ht) (P.map (residue _)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  rw [← hres, ResidueFieldReduction.residue_eq_zero_iff3, hcoe] at hQ
  letI := f.toAlgebra
  rw [h] at hQ
  refine absurd hQ (not_lt.2 (le_trans hd (Finset.le_sup_of_le (b := d) ?_ ?_)))
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show ((P.coeff d : (w.comap f).valuationSubring) : E) =
      (w.comap f).valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact absurd hd (by simp)
  · rw [MvPolynomial.coeff_map]
    rfl

end Embedding

section Free
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 Ω]
  (s : FinitePlace5) (w : Valuation Ω ℝ≥0) (a : F →ₐ[AlgebraicNumbers3] Ω) (b : E →ₐ[AlgebraicNumbers3] Ω)

theorem comap_valuation_algebraMap (hW : isValueCompatible s w) (c : AlgebraicNumbers3) : segmentPoint w a (algebraMap AlgebraicNumbers3 F c) = s.v c := by
  show w (a (algebraMap AlgebraicNumbers3 F c)) = _
  rw [a.commutes, hW.1]

theorem comap_le_one_of_orthonormal {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → AlgebraicNumbers3, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) (i : Fin n) :
    segmentPoint w a (x i) ≤ 1 := by
  have h := hx (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : AlgebraicNumbers3) : Fin n → AlgebraicNumbers3) j • x j = x i := by simp [Pi.single_apply]
  rw [hs] at h
  show w (a (x i)) ≤ 1
  rw [h]
  exact Finset.sup_le fun j _ => by by_cases hj : j = i <;> simp [hj]

theorem residues_linearIndependent_of_orthonormal (hW : isValueCompatible s w) {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → AlgebraicNumbers3, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i))
    (h1 : ∀ i, segmentPoint w a (x i) ≤ 1) :
    letI := baseResidueAlgebra s (segmentPoint w a) (comap_valuation_algebraMap s w a hW)
    LinearIndependent (baseResidueField2 s) (residueCoordinates (segmentPoint w a) x h1) := by
  letI := baseResidueAlgebra s (segmentPoint w a) (comap_valuation_algebraMap s w a hW)
  rw [Fintype.linearIndependent_iff]
  intro γ hγ i
  choose c hc using fun j => residue_surjective (γ j)
  have hsum : residue (segmentPoint w a).valuationSubring
      (∑ j, valuationSubringMap2 s (segmentPoint w a) (comap_valuation_algebraMap s w a hW) (c j) * ⟨x j, h1 j⟩) = 0 := by
    rw [map_sum, ← hγ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Algebra.smul_def, ← hc j, RingHom.algebraMap_toAlgebra, ResidueField.map_residue]
  rw [ResidueFieldReduction.residue_eq_zero_iff3] at hsum
  have hcoe : ((∑ j, valuationSubringMap2 s (segmentPoint w a) (comap_valuation_algebraMap s w a hW) (c j) * ⟨x j, h1 j⟩ :
      (segmentPoint w a).valuationSubring) : F) = ∑ j, (c j : AlgebraicNumbers3) • x j := by
    rw [AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  rw [hcoe] at hsum
  have hlt : Finset.univ.sup (fun j => s.v (c j : AlgebraicNumbers3)) < 1 := (hx fun j => (c j : AlgebraicNumbers3)) ▸ hsum
  rw [← hc i]
  exact (ResidueFieldReduction.residue_eq_zero_iff3 s.v (c i)).2
    (lt_of_le_of_lt (Finset.le_sup (f := fun j => s.v (c j : AlgebraicNumbers3)) (Finset.mem_univ i)) hlt)

theorem sup_norm_of_residue_independent (hW : isValueCompatible s w) {n : ℕ} (x : Fin n → F) (h1 : ∀ i, w (a (x i)) ≤ 1)
    (H : letI := residueComapAlgebra w (b : E →+* Ω)
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (residueCoordinates w (fun i => a (x i)) h1))
    (e : Fin n → E) : w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i)) := by
  letI := residueComapAlgebra w (b : E →+* Ω)
  set M := Finset.univ.sup fun i => w (b (e i)) with hM
  by_cases hMPos10 : M = 0
  · have he : ∀ i, b (e i) = 0 := fun i => by
      have h := Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i)
      simp only [← hM, hMPos10, nonpos_iff_eq_zero, Valuation.zero_iff] at h
      exact h
    simp [he, hMPos10]
  have hNonzero : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hMPos10 (by simp [hM, h])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hNonzero fun i => w (b (e i))
  obtain ⟨c, hc⟩ := hW.2 (b (e j))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, ← hj] at hc
    exact hMPos10 hc
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have hMEq : M = s.v c := hj.trans hc
  set e' : Fin n → E := fun i => algebraMap AlgebraicNumbers3 E c⁻¹ * e i with hOneLeE4
  have hbScaled : ∀ i, b (e' i) = algebraMap AlgebraicNumbers3 Ω c⁻¹ * b (e i) := fun i => by rw [hOneLeE4, map_mul, b.commutes]
  have hValLe : ∀ i, w.comap (b : E →+* Ω) (e' i) ≤ 1 := fun i => by
    show w (b (e' i)) ≤ 1
    rw [hbScaled, map_mul, hW.1, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 (hMEq ▸ Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i))
  have hj1 : w (b (e' j)) = 1 := by rw [hbScaled, map_mul, hW.1, map_inv₀, hc, inv_mul_cancel₀ hvc.ne']
  have hle : w (∑ i, a (x i) * b (e' i)) ≤ 1 :=
    w.map_sum_le fun i _ => by rw [map_mul]; exact mul_le_one' (h1 i) (hValLe i)
  have hNotLt : ¬ w (∑ i, a (x i) * b (e' i)) < 1 := by
    intro hlt
    have h0 : residue w.valuationSubring ⟨_, hle⟩ = 0 := (ResidueFieldReduction.residue_eq_zero_iff3 w _).2 hlt
    have hsum : (⟨_, hle⟩ : w.valuationSubring) =
        ∑ i, valuationSubringComap w (b : E →+* Ω) ⟨e' i, hValLe i⟩ * ⟨a (x i), h1 i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      show (∑ i, a (x i) * b (e' i)) = _
      exact Finset.sum_congr rfl fun i _ => mul_comm (a (x i)) (b (e' i))
    rw [hsum, map_sum] at h0
    have h2 := Fintype.linearIndependent_iff.1 H (fun i => residue _ ⟨e' i, hValLe i⟩)
      (Eq.trans (Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ResidueField.map_residue, map_mul]) h0) j
    rw [ResidueFieldReduction.residue_eq_zero_iff3] at h2
    exact lt_irrefl _ (hj1 ▸ h2)
  have hcc : algebraMap AlgebraicNumbers3 Ω c * algebraMap AlgebraicNumbers3 Ω c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hsum : ∑ i, a (x i) * b (e i) = algebraMap AlgebraicNumbers3 Ω c * ∑ i, a (x i) * b (e' i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbScaled]
    linear_combination -(a (x i) * b (e i)) * hcc
  rw [hsum, map_mul, hW.1, le_antisymm hle (not_lt.1 hNotLt), mul_one, hMEq]

theorem sup_norm_extension_of_residue_criterion (hW : isValueCompatible s w)
    (H : ∀ (n : ℕ) (x : Fin n → F) (h1 : ∀ i, segmentPoint w a (x i) ≤ 1),
      (letI := baseResidueAlgebra s (segmentPoint w a) (comap_valuation_algebraMap s w a hW);
        LinearIndependent (baseResidueField2 s) (residueCoordinates (segmentPoint w a) x h1)) →
      letI := residueComapAlgebra w (b : E →+* Ω);
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (residueCoordinates w (fun i => a (x i)) h1)) :
    PreservesOrthonormality s w a b := by
  intro n x hx e
  have h1 := comap_le_one_of_orthonormal s w a x hx
  exact sup_norm_of_residue_independent s w a b hW x h1
    (H n x h1 (residues_linearIndependent_of_orthonormal s w a hW x hx h1)) e

end Free

end ArithmeticCore.AbelianHeights2.Semistable2.Constructions2
