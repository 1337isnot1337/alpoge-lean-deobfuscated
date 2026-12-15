/- Reading edition
Combines polynomial size estimates, substitution identities, and weighted Witt vector span
bounds to establish the small parameter estimate.
-/

import P.Arithmetic.C.CutParameterTowerEstimates

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PeriodBounds ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead LeadingMinorPivotBounds BorderedMinorLinearCombination factorialBound)
open ArithmeticCore.UniformSelection.WittPolynomialInputs (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open ArithmeticCore.V.HeightBounds3.RationalExtensions (subst)
open StatementData (ht)
open Fintype (card)

namespace SmallParameterEstimate

theorem bounded_mono165 {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded2 g Q) (hg : g ≤ g') : Bounded2 g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem size_mono29 {σ : Type} {r : ℕ} {𝓛 : RationalPolynomialData σ r} {g g' : ℕ} (h : 𝓛.Size2 g) (hg : g ≤ g') : 𝓛.Size2 g' :=
  ⟨h.1.trans hg, fun i => bounded_mono165 (h.2.1 i) hg, fun i => bounded_mono165 (h.2.2 i) hg⟩

theorem auxiliary_polynomial_size_mono {γ ι ζ φ μ κ : Type} {𝒜 : IsBasis2 γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.Size2 g) (hg : g ≤ g') :
    𝒜.Size2 g' :=
  ⟨bounded_mono165 h.1 hg, fun j f i => bounded_mono165 (h.2.1 j f i) hg, fun j f => bounded_mono165 (h.2.2.1 j f) hg,
    fun i => bounded_mono165 (h.2.2.2 i) hg⟩

variable {s r : ℕ} {φ R : Type} [CommRing R] {P : Wiring s r φ} {z : SystemData2 s r φ R}

theorem parameter_size_mono {W T θ g g' : ℕ} (h : P.CutParameters W T θ g) (hg : g ≤ g') : P.CutParameters W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j => ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩

theorem energy_bound_with_mono {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.HoldsOnWiringData z q) : P.HoldsOnWiringData z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩

omit [CommRing R] in
theorem coordinate_bound_with_mono {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.allEntriesSatisfy z q) : P.allEntriesSatisfy z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩

theorem beta_ne_zero {F : Type} [Field F] {P : Wiring s r φ} {z : SystemData2 s r φ F} {D W T e t : ℕ}
    (hz : P.AdmissibleScale z D W T e t) (hu : P.HoldsOnWiringData z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) : z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm

theorem index_card_add_one_le {s r K : ℕ} (hK : s + r ≤ K) : card (SystemVarIndex s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [SystemVarIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith

theorem combined_size_le {K s r l D W len hIota3 hLiftId countBound2 Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3) (hIndexCard2 : hIota3 ≤ (hLiftId + 1) * (s + r + 2) ^ 3)
    (hMapped2 : hLiftId ≤ (W + 2) ^ (4 * K)) (hEBound3 : countBound2 + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + hIota3 + r * (s + 1) + (s + 1 + 1) * (hLiftId + 1) * (countBound2 + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : hIota3 ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := hIndexCard2.trans (by gcongr)
  have finiteness_branch_of_auxiliary_results : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have slotLabels : (s + 1 + 1) * (hLiftId + 1) * (countBound2 + 1) ≤ (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hEBound3
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith

theorem total_degree_subst_le {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) = C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX

theorem map_subst2 {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ) (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k))) (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this

theorem map_polynomial_system {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R'] (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (jacobian5 ρ).map f = jacobian5 fun i => (ρ i).map f := by
  unfold jacobian5
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

theorem witt_span_bound_mono (hL : PeriodRepresentation.weightedSpanLawsStatement) {c c' : ℕ} {a : WittVector p S} (h : WittWeightBound p K n w c a)
    (hc : c ≤ c') : WittWeightBound p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)

private theorem witt_span_bound_int_cast (hL : PeriodRepresentation.weightedSpanLawsStatement) (c : ℕ) (m : ℤ) : WittWeightBound p K n w c (m : WittVector p S) :=
  witt_span_bound_mono hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)

private theorem witt_span_bound_map_base (hL : PeriodRepresentation.weightedSpanLawsStatement) (a : WittVector p K) :
    WittWeightBound p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1

private theorem witt_span_bound_mul (hL : PeriodRepresentation.weightedSpanLawsStatement) {c c' : ℕ} {a b : WittVector p S} (ha : WittWeightBound p K n w c a)
    (hb : WittWeightBound p K n w c' b) : WittWeightBound p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

private theorem witt_span_bound_sum (hL : PeriodRepresentation.weightedSpanLawsStatement) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, WittWeightBound p K n w c (f i)) : WittWeightBound p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (WittWeightBound p K n w c) (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using witt_span_bound_int_cast hL (w := w) c 0) h

private theorem witt_span_bound_pow (hL : PeriodRepresentation.weightedSpanLawsStatement) {c : ℕ} {a : WittVector p S} (ha : WittWeightBound p K n w c a) (m : ℕ) :
    WittWeightBound p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_span_bound_int_cast hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact witt_span_bound_mul hL ih ha

private theorem witt_span_bound_prod (hL : PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, WittWeightBound p K n w (c i) (f i)) :
    WittWeightBound p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using witt_span_bound_int_cast hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_span_bound_mul hL (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Span

theorem witt_span_bound_mul_eval (hL : PeriodRepresentation.weightedSpanLawsStatement) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K) (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    WittWeightBound p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * evaluationHom2 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have hMap : ∀ v : γ ⊕ ι, WittWeightBound p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact witt_span_bound_mono hL (witt_span_bound_map_base hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : WittWeightBound p K n w (A.totalDegree : ℝ) (evaluationHom2 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold evaluationHom2
    rw [coe_eval₂Hom, eval₂_eq]
    refine witt_span_bound_sum hL _ _ fun d hd => ?_
    refine witt_span_bound_mono hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (witt_span_bound_mul hL (witt_span_bound_int_cast hL _ _) (witt_span_bound_prod hL _ _ _ fun i _ => witt_span_bound_pow hL (hMap i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact witt_span_bound_mul hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA

theorem polynomial_weight_bound_mono {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν] [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : JetCoeffIndex K (m + 1) (σ ⊕ ν)}
    (h : JacobianMultipleInThickening p m ρ θ k Q) (hk : k ≤ k') : JacobianMultipleInThickening p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), weightAtMost p dep K 1 (k : ℝ) ≤ weightAtMost p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩


end SmallParameterEstimate

open SmallParameterEstimate SmallParameterEstimate.CutParameters in
theorem small_component : SmallParameterEstimate := by
  intro hSL hFoundation hSpan4 hAuxiliaryPolynomials hFixedDegree hPlain hPairConstruction hChain7 F _ _ K k L s r 𝓛 c x V A J hk hKLe4 hs hr hK hSize2 hApprox hIndexJ hHeight
  by_contra hno
  obtain ⟨Y_eq_A, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * Y_eq_A := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + Y_eq_A) + 1 := ⟨_, rfl⟩
  obtain ⟨lift6, hyAux2⟩ : ∃ n, n = K * (K * (10 * K + 15 + Y_eq_A) + Y_eq_A + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, general_type_specialization_of_inputs, hDT, hApproximation, hKW, hθ, hT2, hB, hDegreeAux19⟩ := cut_parameter_bounds hk hKLe4 hs hr hK hyA hl hD hW hT hyAux2
  obtain ⟨matrixBlock_conj, hgAux2⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨ControlAssignment, hGAux2⟩ : ∃ n, n = importedProjectiveLevelBound (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, hGSq⟩ : ∃ n, n = importedProjectiveLevelBound 0 2 matrixBlock_conj := ⟨_, rfl⟩
  have hControlBound : ControlAssignment ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) := hGAux2 ▸ (hFoundation _).2.1 _ _
  have hGLower : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) := hGSq ▸ hgAux2 ▸ (hFoundation _).2.1 _ _
  obtain ⟨hFixX, hXAction⟩ : ∃ n, n = s + r + D + W + T + ControlAssignment + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨hShiftEq3, hgAux6⟩ : ∃ n, n = (hFixX + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) := ⟨_, rfl⟩
  obtain ⟨placeLabel, importedConstantH⟩ : ∃ n, n = (hShiftEq3 + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, hYComparison⟩ := expTower hk hKLe4 hs hr hK hyA hl hD hW hControlBound hGLower (hT ▸ hXAction) hgAux6 hY importedConstantH
  have hXC : hFixX + 2 ≤ hShiftEq3 := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (hFixX + 2); rw [hgAux6]; omega
  have hCF : hShiftEq3 + 2 ≤ placeLabel := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (hShiftEq3 + 2); rw [importedConstantH]; omega
  have hDegreeThreshold : placeLabel + 2 ≤ 2 ^ 2 ^ mainScaleExponent K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have hGTwoLe3 : G2 ≤ hFixX := by rw [hXAction]; omega
  have hXLocal : 2 ^ 2 ^ L ≤ hFixX := by rw [hXAction]; omega
  have hHeightNonneg7 : ∀ y : F, 0 ≤ ht y := fun y => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hHeightBound4 : 0 ≤ height2 c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => hHeightNonneg7 _)
  have hfe : 1 ≤ fieldConstant2 F := (hSL F).1 ▸ ((hSL F).2 1).1
  have hHeightScaleLe : fieldConstant2 F ≤ logDegreeDiscScale (2 ^ mainScaleExponent K k L s) F :=
    (hSL F).1 ▸ ((hSL F).2 1).2.2 _ Nat.one_le_two_pow
  have hJNonneg : 0 ≤ J := le_trans (by have := ((hSL F).2 (2 ^ mainScaleExponent K k L s)).1; positivity) hIndexJ

  have hTermNonneg : 0 < 2 ^ 2 ^ L := by positivity
  have hProductNonneg4 : 0 < 2 ^ l := by positivity
  have hJBound6 : ((importedProjectiveLevelBound 0 2 matrixBlock_conj : ℕ) : ℝ) * (height2 c + fieldConstant2 F) ≤ J := by
    refine le_trans ?_ hIndexJ
    rw [← hGSq]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ mainScaleExponent K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, hFixedDegreeSpec⟩ := hFixedDegree (2 ^ l) D
  obtain ⟨φ, hφ, P, hLengthAux, hSumMul, hPairZero⟩ := hPairConstruction F K k s r D W T (r * (l - Y_eq_A - 4)) lift6 matrixBlock_conj 𝓛 c x V A J hk hs hK hDT
    hApproximation hKW hθ hT2 (hgAux2 ▸ Nat.le_add_right _ _) (size_mono29 hSize2 (hgAux2 ▸ Nat.le_add_left _ _)) hApprox hJBound6 hHeight hno
  rw [← hGSq] at hSumMul
  obtain ⟨z₀, a₀, b₀, hzx, hAdmissible3, hUnitAux6, hInitialData2, hrel, hinf, hfin, horder⟩ := hPairZero e
  replace he : e ≤ ControlAssignment := by rw [hGAux2]; exact he
  obtain ⟨ι, hι, 𝒜, hCardIota, h𝒜, hConstLower, hPowUpper⟩ := hPlain s r D W T (r * (l - Y_eq_A - 4)) e G2 hFixX φ P 𝓛
    (parameter_size_mono hSumMul hGTwoLe3) (size_mono29 hSize2 hXLocal) (by rw [hXAction]; omega)
  obtain ⟨len, hlen, weightedColumnBlocks, hFrameCond, hLengthSpec⟩ := hFixedDegreeSpec s r W T (r * (l - Y_eq_A - 4)) (2 ^ l) G2 hShiftEq3 φ P
    (parameter_size_mono hSumMul (by omega)) hDT hB (by
      beta_reduce; rw [← hGAux2]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (hFixX + 2); omega)

  have hSubstTotalDegree : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r), (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (total_degree_subst_le c' _).trans (hSize2.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], placeLabel < p → ∀ c', 𝒜.HasWittStageChain p (2 ^ l + 1) placeLabel len weightedColumnBlocks c' := by
    intro p _ hp c' S _ _ activeSlot E
    dsimp only
    intro hE
    have hCp : hShiftEq3 < p := by omega
    obtain ⟨z, hzWitness, hzAux10, hzBound5, hzSpec6, hVanish7, hRhoBound17⟩ :=
      hConstLower (WittVector p S) (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S) (c' g)) activeSlot E hE
    obtain ⟨Q, hQa, hQAux2, hQAux⟩ := hAuxiliaryPolynomials p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (Fin s) (Fin r) (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l Y_eq_A (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => hSubstTotalDegree c' i) (by omega) le_rfl general_type_specialization_of_inputs hDegreeAux19
    rw [Fintype.card_fin, ← hW] at hQa hQAux2
    rw [← hD] at hQa
    have hStepAux3 : T - 1 = l + K * (10 * K + 15 + Y_eq_A) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (hFixX + 2) ^ 20 ∧
        a = E * evaluationHom2 (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S) (c' g)) activeSlot A) →
        WittWeightBound p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (2 ^ l + 1) (fun o : Option ι => o.elim E activeSlot) (hShiftEq3 : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact witt_span_bound_mono hSpan4 (witt_span_bound_mul_eval hSpan4 p _ _ c' activeSlot E A') (by omega)
    have hjEq2 : evalWittPolynomial p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) z.x (jacobian5 fun i => subst c' (𝓛.ρ i)) =
        eval z.x (jacobian5 fun i => subst (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [evalWittPolynomial, coe_eval₂Hom, eval₂_eq_eval_map, map_polynomial_system, map_subst2]
    have hc := hLengthSpec p hCp (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E activeSlot) (fun i => (hSubstTotalDegree c' i).trans (by omega)) hQa
      (polynomial_weight_bound_mono hQAux2 (by omega)) (by rw [hStepAux3]; exact hQAux) hzWitness
      (energy_bound_with_mono (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) hzAux10)
      (by obtain ⟨h1, a', h2, h3⟩ := hzBound5; rw [hjEq2]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (coordinate_bound_with_mono hq hzSpec6) placeLabel (by omega)
    have e1 : differenceChartEquations (fun i => (subst c' (𝓛.ρ i)).map (WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S))) z =
        fun i => evaluationHom2 (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S) (c' g)) activeSlot (𝒜.ρ i) := by
      funext i; simp only [map_subst2]; exact hRhoBound17 i
    have hBetaLe := fun j f => (hVanish7 j f).1
    have hBetaLower : ∀ j f, P.int_matrix_ext_of_mod_mul_vec z j f = fun i =>
        E * evaluationHom2 (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S) (c' g)) activeSlot (𝒜.z j f i) :=
      fun j f => funext (hVanish7 j f).2
    rw [e1] at hc
    simp only [hBetaLe, hBetaLower] at hc
    simpa only [add_tsub_cancel_right] using hc

  rw [← hGSq] at hAdmissible3 hInitialData2
  obtain ⟨t, hCeilLtSize, hD0, hValBetaLt, hRhoT⟩ := hPowUpper F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) hAdmissible3 hUnitAux6
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using hApprox.hRoots) hInitialData2
  have hSum17 : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (SystemVarIndex s r) + 1) ≤ Y := by
    have := combined_size_le hK hY hlen hCardIota hLengthAux (index_card_add_one_le (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have hGBound2 : (G2 : ℝ) ≤ placeLabel := by exact_mod_cast (by omega : G2 ≤ placeLabel)
  refine hChain7 𝓛.γ ι (SystemVarIndex s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜 (2 ^ l + 1) len Y placeLabel weightedColumnBlocks
    (Nat.succ_pos _) hSum17 (by omega) (by have := hSize2.1; omega) (auxiliary_polynomial_size_mono h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i => (hCeilLtSize i).trans (mul_le_mul_of_nonneg_right hGBound2 hJNonneg)) hD0 ?_
    (fun i => (hRhoT i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((placeLabel : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ mainScaleExponent K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((hSL F).2 _).2.2 _ hYComparison
    refine le_trans ?_ hIndexJ
    have h3 : 0 ≤ height2 c + logDegreeDiscScale ((Y + 2) ^ 10 ^ 20) F := add_nonneg hHeightBound4 (by linarith [((hSL F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (hValBetaLt j f).1
    rw [h, zero_div] at this
    exact beta_ne_zero hAdmissible3 hUnitAux6 j f this.symm
  · intro j w i; rw [(hValBetaLt j _).2 i]; exact hinf j w i
  · intro j w i; rw [(hValBetaLt j _).2 i]; exact hfin j w i
  · intro i _
    have hFun : (fun f => evaluationHom2 c t (𝒜.β (weightedColumnBlocks i) f) / evaluationHom2 c t 𝒜.D) = z₀.β (weightedColumnBlocks i) := funext fun f => (hValBetaLt _ f).1
    rw [hFun]
    exact horder (weightedColumnBlocks i) fun j' h => hFrameCond i j' h

end ArithmeticCore.FixedDegree2
