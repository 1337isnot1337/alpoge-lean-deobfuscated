/- Reading edition
Defines sector matrices and a polynomial in the parameter variable, then bounds the order
of vanishing of evaluated derivatives along that variable via support degrees.
-/

module

public import P.CoordinateModels.L.LocalJetVanishingAndAuxiliarySpaces

public import P.CoordinateModels.S.SectorDivisibilityByParameterPower

@[expose] public section

noncomputable section

namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing

open MvPolynomial

open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def sectorMatrix (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def sectorMatrixInv (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem sectorMatrix_mul_inverse (A : Type) [CommRing A] (v : Fin 3) : sectorMatrix A v * sectorMatrixInv A v = 1 := by
  fin_cases v <;> simp [sectorMatrix, sectorMatrixInv, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem action_sectorMatrix {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    WittAuxiliary.act2 (sectorMatrix (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [WittAuxiliary.act2, WittAuxiliary.constantLift, sectorMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem map_localJet_eq_action {S : Type} [CommRing S] [Algebra K S] (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (v : Fin 3)
    (e : ℕ) :
    CoordinateFamily.map φ (localJetTuple p K m v e) = WittAuxiliary.act2 (sectorMatrix (WittVector p K) v)
      ![CoordinateFamily.map φ (wittVariables p _ K) 1 ^ e * CoordinateFamily.map φ (wittVariables p _ K) 2, CoordinateFamily.map φ (wittVariables p _ K) 0] := by
  rw [action_sectorMatrix]
  funext i
  fin_cases v <;> fin_cases i <;> simp [localJetTuple, sig, CoordinateFamily.map]

variable (K m) in
def sector_and_auxiliary_inputs : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] (CoordPolynomial K (constantDepth 3 (m + 1)))[X] :=
  aeval fun v => if v = parameterCoord m then Polynomial.X else Polynomial.C (X v)

theorem eval_parameterSplit (Q : CoordPolynomial K (constantDepth 3 (m + 1))) : (sector_and_auxiliary_inputs K m Q).eval (X (parameterCoord m)) = Q := by
  have h : ((Polynomial.aeval (X (parameterCoord m))).restrictScalars K).comp (sector_and_auxiliary_inputs K m) = AlgHom.id K _ := by
    ext v
    by_cases hWitness : v = parameterCoord m <;> simp [sector_and_auxiliary_inputs, hWitness]
  simpa [Polynomial.coe_aeval_eq_eval] using DFunLike.congr_fun h Q

theorem le_exponent_of_X_pow_dvd {Q : CoordPolynomial K (constantDepth 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ sector_and_auxiliary_inputs K m Q)
    {a : WittMultiIndex (constantDepth 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (parameterCoord m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = monomial (Finsupp.single (parameterCoord m) M) 1 * R.eval (X (parameterCoord m)) := by
    rw [← X_pow_eq_monomial, ← eval_parameterSplit Q, hR]; simp
  rw [mem_support_iff, hQ, coeff_monomial_mul'] at ha
  split_ifs at ha with hle
  · simpa using Finsupp.le_def.1 hle (parameterCoord m)
  · exact absurd rfl ha

variable (K m) in
abbrev CoordinateFractionField : Type := FractionRing (CoordPolynomial K (constantDepth 3 (m + 1)))

variable (K m) in
def parameterSplitFrac : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] (CoordinateFractionField K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (CoordPolynomial K (constantDepth 3 (m + 1))) (CoordinateFractionField K m))).comp (sector_and_auxiliary_inputs K m)

theorem parameterSplitFrac_eq_map (Q : CoordPolynomial K (constantDepth 3 (m + 1))) :
    parameterSplitFrac K m Q = (sector_and_auxiliary_inputs K m Q).map (algebraMap _ (CoordinateFractionField K m)) := rfl

theorem le_exponent_of_X_pow_dvd_frac {Q : CoordPolynomial K (constantDepth 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ parameterSplitFrac K m Q)
    {a : WittMultiIndex (constantDepth 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (parameterCoord m) := by
  refine le_exponent_of_X_pow_dvd ?_ ha
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  have hd' := h d hd
  rw [parameterSplitFrac_eq_map, Polynomial.coeff_map] at hd'
  exact IsFractionRing.injective _ (CoordinateFractionField K m) (by rw [hd', map_zero])

theorem wittVariables_coeff_zero_map {S : Type} [CommRing S] (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (l : Fin 3) :
    (CoordinateFamily.map φ (wittVariables p (constantDepth 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  simp [CoordinateFamily.map, wittVariables]

theorem parameterSplitFrac_X : parameterSplitFrac K m (X (parameterCoord m)) = Polynomial.X := by
  simp [parameterSplitFrac_eq_map, sector_and_auxiliary_inputs]

theorem parameterSplitFrac_eval_zero_ne {v : CoordIndex (constantDepth 3 (m + 1))} (hWitness : v ≠ parameterCoord m) : (parameterSplitFrac K m (X v)).eval 0 ≠ 0 := by
  simpa [parameterSplitFrac_eq_map, sector_and_auxiliary_inputs, hWitness] using
    (map_ne_zero_iff _ (IsFractionRing.injective (O K (constantDepth 3 (m + 1))) (CoordinateFractionField K m))).2 (X_ne_zero v)

theorem vanishing_order_le_exponent [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : CoordPolynomial K (constantDepth 2 (m + 1))}
    (hP : WittAuxiliary.AuxVar (sectorMatrix (WittVector p K)) m μ₁ μ₂ T
      (rename (fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : WittMultiIndex (constantDepth 2 (m + 1))) {a : WittMultiIndex (constantDepth 3 (m + 1))}
    (ha : a ∈ (ev K _ (localJetTuple p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (parameterCoord m) := by
  haveI : Infinite (CoordinateFractionField K m) := Infinite.of_injective _ (algebraMap K (CoordinateFractionField K m)).injective
  obtain ⟨φ, hφ⟩ : ∃ φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* (CoordinateFractionField K m)[X], φ = parameterSplitFrac K m := ⟨_, rfl⟩
  have hConstEvalNeZero : ∀ l : Fin 3, l ≠ 1 → ((CoordinateFamily.map φ (wittVariables p _ K) l).coeff 0).eval 0 ≠ 0 := by
    intro l hl
    rw [wittVariables_coeff_zero_map, hφ]
    exact parameterSplitFrac_eval_zero_ne fun h => hl (congrArg (fun w : CoordIndex (constantDepth 3 (m + 1)) => w.1.1) h)
  have hd := X_pow_dvd_ev_deriv (k := CoordinateFractionField K m) (u := CoordinateFamily.map φ (wittVariables p _ K) 1) (u' := CoordinateFamily.map φ (wittVariables p _ K) 2)
    (l := CoordinateFamily.map φ (wittVariables p _ K) 0) hP v (sectorMatrix_mul_inverse _ v) he
    (by rw [wittVariables_coeff_zero_map, hφ]; exact parameterSplitFrac_X) (hConstEvalNeZero 2 (by decide)) (hConstEvalNeZero 0 (by decide)) I
  rw [← map_localJet_eq_action φ v e, hφ, ← ev_map_eq] at hd
  exact le_exponent_of_X_pow_dvd_frac hd ha

theorem indexWeight_constantDepth {d : ℕ} (I : WittMultiIndex (constantDepth d (m + 1))) : indexWeight p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [indexWeight, wt, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, constantDepth, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

theorem indexWeight_indicator_single {d : ℕ} (i : Fin d) (a : WittMultiIndex (constantDepth d (m + 1))) :
    indexWeight p (indicatorWeight2 {i}) a =
      (Finsupp.weight (WittAuxiliary.copyWeight p i) (a.mapDomain fun v : CoordIndex (constantDepth d (m + 1)) => v.1) : ℝ) /
        (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (f := fun v : CoordIndex (constantDepth d (m + 1)) => v.1)
      fun _ _ h => Subtype.ext h, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [indicatorWeight2, WittAuxiliary.copyWeight, coordWeight, Finset.mem_singleton, smul_eq_mul, nsmul_eq_mul, constantDepth]
  split_ifs <;> push_cast <;> field_simp <;> ring

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing
