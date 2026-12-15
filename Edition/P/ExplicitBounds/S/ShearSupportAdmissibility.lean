/- Reading edition
Computes the forward shear on torus evaluations, represents shifted terms through sign
vectors, and uses divisibility with an exponent inequality to show supports of sheared
polynomials are admissible.
-/

import P.ExplicitBounds.A.AlgebraicStepDefinitions
import P.ExplicitBounds.W.WittPolynomialWeightFiltration
import P.CoordinateModels.S.SevenSlotEmbeddingControl
import P.CoordinateModels.L.LocalJetsAndAuxiliaryPolynomialSpaces

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open AuxiliaryTheory.CoordinateModels (sig)
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex ex_bounds)

private theorem ringHom_map_aeval {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f :=
  comp_aeval_apply u φ.toIntAlgHom f

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem ev_comp_aeval_wittVariables {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ}
    (z : CoordinateFamily p ι S) (f : κ → MvPolynomial ι ℤ) (Q : CoordPolynomial K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (wittVariables p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun k => ?_) Q
  rw [CoordinateFamily.map, ringHom_map_aeval, ringHom_map_aeval, ringHom_map_aeval]
  congr 2
  funext i
  exact truncate_map_ev_genericWitt (K := K) (dep := fun _ : ι => n) z i

private theorem le_exponent_of_X_pow_dvd2 {ι : Type} {dep : ι → ℕ} {A : CoordPolynomial K dep} {v : CoordIndex dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : WittMultiIndex dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := exists_add_of_mem_mul_support ha
  rw [X_pow_eq_monomial] at hb
  simp [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem single_add_mem_support_X_pow_mul {ι : Type} {dep : ι → ℕ} {Q : CoordPolynomial K dep}
    (v : CoordIndex dep) (k : ℕ) {a : WittMultiIndex dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rwa [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul, ← mem_support_iff]

private theorem coeff_zero_pow_dvd_ev_sig2 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : CoordinateFamily p (Fin 3) S) {Q : CoordPolynomial K (constantDepth 2 (m + 1))}
    (hQ : ev K _ (localJetTuple p K m v e) Q ∈ supportLowerBound p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (constantDepth 2 (m + 1)) (fun k => sig v e z (SevenSlotEmbedding.exists_fourth_roots k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (parameterCoord m) ^ M ∣ ev K _ (localJetTuple p K m v e) Q := SevenSlotEmbedding.exists_X_pow_mul_of_support_le fun a ha => by
    have h2 : g ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SevenSlotEmbedding.exists_fourth_roots k)) =
        sig v e y (SevenSlotEmbedding.exists_fourth_roots k) := fun y k => by
    simpa using SevenSlotEmbedding.map_sig v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] _).toRingHom X k
  have h3 : localJetTuple p K m v e = fun k => aeval (wittVariables p (constantDepth 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SevenSlotEmbedding.exists_fourth_roots k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  have h2 := map_dvd (ev K (constantDepth 3 (m + 1)) z) h1
  rw [map_pow, ev_X, h3, ev_comp_aeval_wittVariables] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem wittVariables_coeff_zero (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    (wittVariables p (uniformDepth r m) K y).coeff 0 = X (zeroCoordIdx y) := by
  simp [wittVariables, WittVector.coeff_mk, zeroCoordIdx]

omit [Fact p.Prime] in
private theorem frobeniusVar_eq_X_pow (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    frobeniusVar p K r m y = X (zeroCoordIdx y) ^ p ^ m := by
  rw [frobeniusVar, transferMap, aeval_X, wittVariables_coeff_zero]
  rfl

private theorem shearForward_X_of_ne {y : ArithmeticCore.HeightElimination.AuxVar2 r} (h0 : y ≠ ArithmeticCore.HeightElimination.AuxVar2.prodA) (h1
    : y ≠ ArithmeticCore.HeightElimination.AuxVar2.prodB) :
    shearForward p K r m (X (zeroCoordIdx y)) = X (zeroCoordIdx y) := by
  rw [shearForward, ev_X]
  change (if y = ArithmeticCore.HeightElimination.AuxVar2.prodA then _ else if y = ArithmeticCore.HeightElimination.AuxVar2.prodB then _ else wittVariables p
      (uniformDepth r m) K y).coeff 0 =
    _
  simp only [h0, h1, ↓reduceIte, wittVariables_coeff_zero]

variable (p K r m) in
private def shearForwardFamily : CoordinateFamily p (Fin 2) (CoordPolynomial K (uniformDepth r m)) :=
  ![wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r * aeval (wittVariables p (uniformDepth r m) K)
      (shiftPolyFirst r),
    wittVariables p (uniformDepth r m) K ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * aeval (wittVariables p (uniformDepth r m) K) (shiftPolySecond
            r)]

private theorem shearForward_ev_torusPair (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    shearForward p K r m (ev K (constantDepth 2 (m + 1)) (torusPairFamily p K r m) P) =
      ev K (constantDepth 2 (m + 1)) (shearForwardFamily p K r m + torusPairFamily p K r m) P := by
  have h1 : torusPairFamily p K r m = fun k => aeval (wittVariables p (uniformDepth r m) K)
      ((![X ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r * X ArithmeticCore.HeightElimination.AuxVar2.prodA, X ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * X
          ArithmeticCore.HeightElimination.AuxVar2.prodB] : Fin 2 → MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [torusPairFamily]
  conv_lhs => rw [h1, shearForward, ev_comp_aeval_wittVariables]
  congr 2
  funext k
  fin_cases k <;> simp [shearForwardFamily, torusPairFamily] <;> ring

private theorem torusPair_witt_degree_bound (k : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration (uniformDepth r m) K (m + 1) {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} (0 :
        CoordinateFamily p (ArithmeticCore.HeightElimination.AuxVar2 r) K)) (-1) m
      (torusPairFamily p K r m k) := by
  have h : ∀ y : ArithmeticCore.HeightElimination.AuxVar2 r, WittAuxiliary.HasWittDegreeBound (vanishingFiltration (uniformDepth r m) K (m + 1) {ArithmeticCore.HeightElimination.AuxVar2.prodA,
      ArithmeticCore.HeightElimination.AuxVar2.prodB}
      (0 : CoordinateFamily p (ArithmeticCore.HeightElimination.AuxVar2 r) K)) (if y ∈ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset
          (ArithmeticCore.HeightElimination.AuxVar2 r)) then -1 else 0) m
      (wittVariables p (uniformDepth r m) K y) := fun y => by
    simpa [CoordinateFamily.map] using sub_const_vanishing_degree_bound (dep := uniformDepth r m) (K := K) (n := m + 1)
      {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} (0 : CoordinateFamily p (ArithmeticCore.HeightElimination.AuxVar2 r) K) y (Nat.lt_succ_self
          m)
  fin_cases k
  · exact (((h ArithmeticCore.HeightElimination.AuxVar2.unitA).pow r).mul (h ArithmeticCore.HeightElimination.AuxVar2.prodA)).of_eq2 (by simp)
  · exact (((h ArithmeticCore.HeightElimination.AuxVar2.unitB).pow r).mul (h ArithmeticCore.HeightElimination.AuxVar2.prodB)).of_eq2 (by simp)

private theorem exists_sig_representation (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    ∃ z : CoordinateFamily p (Fin 3) (CoordPolynomial K (uniformDepth r m)), z 1 = wittVariables p (uniformDepth r m) K
        (ArithmeticCore.HeightElimination.AuxVar2.u v j) ∧
      shearForwardFamily p K r m = fun k => sig v (ex r j) z (SevenSlotEmbedding.exists_fourth_roots k) := by
  set w := wittVariables p (uniformDepth r m) K
  obtain ⟨c, hc⟩ : ∃ c, aeval w (ArithmeticCore.HeightElimination.scale2 r v) = w (ArithmeticCore.HeightElimination.AuxVar2.u v j) ^ ex r j * c := by
    rw [ArithmeticCore.HeightElimination.scale2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have hEvalTensorZeroMul : aeval w (shiftPolyFirst r) = aeval w (ArithmeticCore.HeightElimination.scale2 r 0) *
      (aeval w (ArithmeticCore.HeightElimination.scale2 r 2) * w (ArithmeticCore.HeightElimination.AuxVar2.q 1) + w ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * aeval w
          (ArithmeticCore.HeightElimination.scale2 r 1) * w (ArithmeticCore.HeightElimination.AuxVar2.q 2)) := by
    simp [shiftPolyFirst]
  have hEvalTensorOneMul : aeval w (shiftPolySecond r) = aeval w (ArithmeticCore.HeightElimination.scale2 r 1) *
      (aeval w (ArithmeticCore.HeightElimination.scale2 r 2) * w (ArithmeticCore.HeightElimination.AuxVar2.q 0) - w ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r * aeval w
          (ArithmeticCore.HeightElimination.scale2 r 0) * w (ArithmeticCore.HeightElimination.AuxVar2.q 2)) := by
    simp [shiftPolySecond]
  have sig_eq : ∀ (e : ℕ) (x y z : WittVector p (CoordPolynomial K (uniformDepth r m))),
      (fun k => sig 0 e ![x, y, z] (SevenSlotEmbedding.exists_fourth_roots k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (SevenSlotEmbedding.exists_fourth_roots k)) = ![x, y ^ e * z] ∧
      (fun k => sig 2 e ![x, y, z] (SevenSlotEmbedding.exists_fourth_roots k)) = ![y ^ e * z - x, x] := fun _ _ _ _ =>
    ⟨by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl,
      by funext k; fin_cases k <;> rfl⟩
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · refine ⟨![w ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * aeval w (shiftPolySecond r), w (ArithmeticCore.HeightElimination.AuxVar2.u 0 j), c * w
      ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r *
      (aeval w (ArithmeticCore.HeightElimination.scale2 r 2) * w (ArithmeticCore.HeightElimination.AuxVar2.q 1) + w ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * aeval w
          (ArithmeticCore.HeightElimination.scale2 r 1) * w (ArithmeticCore.HeightElimination.AuxVar2.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).1, shearForwardFamily, hEvalTensorZeroMul, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring
  · refine ⟨![w ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r * aeval w (shiftPolyFirst r), w (ArithmeticCore.HeightElimination.AuxVar2.u 1 j), c *
      w ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r *
      (aeval w (ArithmeticCore.HeightElimination.scale2 r 2) * w (ArithmeticCore.HeightElimination.AuxVar2.q 0) - w ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r * aeval w
          (ArithmeticCore.HeightElimination.scale2 r 0) * w (ArithmeticCore.HeightElimination.AuxVar2.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.1, shearForwardFamily, hEvalTensorOneMul, hc]
    refine congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons ?_ rfl)
    ring
  · refine ⟨![w ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * aeval w (shiftPolySecond r), w (ArithmeticCore.HeightElimination.AuxVar2.u 2 j), c *
      (w ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r * aeval w (ArithmeticCore.HeightElimination.scale2 r 0) * w (ArithmeticCore.HeightElimination.AuxVar2.q 1) + w
          ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * aeval w (ArithmeticCore.HeightElimination.scale2 r 1) *
        w (ArithmeticCore.HeightElimination.AuxVar2.q 0))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.2, shearForwardFamily, hEvalTensorZeroMul, hEvalTensorOneMul, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring

private theorem exponent_budget_inequality {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

private theorem admissibleMonomial.of_single_add {s l : ℕ} {y : ArithmeticCore.HeightElimination.AuxVar2 r}
    (h0 : y ∉ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r))) (h1 : ∀ v j,
        y ≠ ArithmeticCore.HeightElimination.AuxVar2.u v j) {N : ℕ}
    {a : WittMultiIndex (uniformDepth r m)}
    (h : admissibleMonomial p r s l m (Finsupp.single (zeroCoordIdx y) N + a)) :
    admissibleMonomial p r s l m a := by
  refine h.imp (fun h => ?_) fun h v j hj => ?_
  · have e : indexWeight p (indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r)))
        (Finsupp.single (zeroCoordIdx (m := m) y) N) = 0 := by
      rw [indexWeight, Finsupp.weight_single]
      change N • (indicatorWeight2 _ y * _) = 0
      simp [indicatorWeight2, h0]
    rwa [multiIndexWeight_add, e, zero_add] at h
  · have ne : zeroCoordIdx (m := m) (ArithmeticCore.HeightElimination.AuxVar2.u v j) ≠ zeroCoordIdx y :=
      fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    simpa [Finsupp.single_eq_of_ne ne] using h v j hj

theorem admissible_support_of_ev_eq (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : CoordPolynomial (PrimeFieldClosure p) (constantDepth 2 (m + 1))) (CoordinateFamily : CoordPolynomial (PrimeFieldClosure p) (uniformDepth r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hP : P ∈ hasSizeBound p (PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ)
        : ℝ) s)
    (hE : ev (p := p) (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (torusPairFamily p (PrimeFieldClosure p) r m) P =
      (frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitA * frobeniusVar p _ r m ArithmeticCore.HeightElimination.AuxVar2.unitB) ^ gapExponent
          r s l m * CoordinateFamily) :
    ∀ a ∈ (shearForward p (PrimeFieldClosure p) r m CoordinateFamily).support, admissibleMonomial p r s l m a := by
  classical
  intro a ha
  have h1 := congrArg (shearForward p (PrimeFieldClosure p) r m) hE
  rw [shearForward_ev_torusPair, ev_add_taylor _ _ P subset_rfl, frobeniusVar_eq_X_pow, frobeniusVar_eq_X_pow, map_mul,
    map_pow, map_mul, map_pow, map_pow, shearForward_X_of_ne (by simp) (by simp),
    shearForward_X_of_ne (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul,
    mul_assoc] at h1
  have h2 := single_add_mem_support_X_pow_mul (zeroCoordIdx ArithmeticCore.HeightElimination.AuxVar2.unitA)
    (p ^ m * gapExponent r s l m)
    (single_add_mem_support_X_pow_mul (zeroCoordIdx ArithmeticCore.HeightElimination.AuxVar2.unitB) (p ^ m * gapExponent r s
        l m) ha)
  rw [← h1] at h2
  refine .of_single_add (y := ArithmeticCore.HeightElimination.AuxVar2.unitB) (N := p ^ m * gapExponent r s l m)
      (by simp) (by simp)
    (.of_single_add (y := ArithmeticCore.HeightElimination.AuxVar2.unitA) (N := p ^ m * gapExponent r s l m)
        (by simp) (by simp) ?_)
  generalize Finsupp.single _ _ + (Finsupp.single _ _ + a) = a' at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ indexWeight p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := exists_add_of_mem_mul_support hI
    have h3 := SevenSlotEmbedding.translate_ev_monomial_mem_weightAtLeast (dep := uniformDepth r m) (fun _ => le_rfl)
      (torusPair_witt_degree_bound (p := p) (K := PrimeFieldClosure p) (r := r) (m := m)) I
    rw [translate_witt_zero, AlgHom.id_apply] at h3
    have h4 := mem_weightedDegGeOne.1 h3 c hc
    have h5 := indexWeight_nonneg (p := p) (SevenSlotEmbedding.indicatorWeight_nonneg ({ArithmeticCore.HeightElimination.AuxVar2.prodA,
        ArithmeticCore.HeightElimination.AuxVar2.prodB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r))) b
    rw [multiIndexWeight_add]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := exists_sig_representation (p := p) (K := PrimeFieldClosure p) (m := m) v j
    have h3 := mem_vanishingConditions_iff.1 ((mem_auxiliary_space_iff.1 hP).2 v (ex r j) (by omega) (ex_bounds (by omega) j).2) I
    have h4 := coeff_zero_pow_dvd_ev_sig2
      (M := (ex r j - 1) * (ArithmeticCore.HeightElimination.baseMultiplicity m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := exponent_budget_inequality (T := ArithmeticCore.HeightElimination.baseMultiplicity m) (e := ex r j) (l := l) (s := s) (m := m) (x :=
          indexWeight p 1 I)
        (by rw [ArithmeticCore.HeightElimination.baseMultiplicity]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [ArithmeticCore.HeightElimination.baseMultiplicity] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, wittVariables_coeff_zero, ← hb] at h4
    exact le_exponent_of_X_pow_dvd2 (h4.mul_right _) hI

end ArithBounds.AlgebraicStep
