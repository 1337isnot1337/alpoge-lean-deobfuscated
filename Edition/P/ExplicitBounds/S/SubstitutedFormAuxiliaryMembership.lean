/- Reading edition
For bivariate h of totalDegree ≤ δ, the Frobenius lift of h(a, c-a) has weight ≤ δ
and, if that of h is in auxiliaryProductSpace (2≤r, 2s+1≤l, r^2<p, auxDegreeBound≤k,
τ≥0), lies via torusPairPoly in weighted span(auxiliaryGenerators) ⊔ relationSubspace.
-/

import P.ExplicitBounds.S.ShearInverseMonomialMembership
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

theorem substFormCopy_eq_rename (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (i : Fin d) :
    substFormCopy K d r h i =
      rename (fun y => (y, i))
        (aeval (![X ArithmeticCore.HeightElimination.AuxVar2.a, X ArithmeticCore.HeightElimination.AuxVar2.c - X ArithmeticCore.HeightElimination.AuxVar2.a]  :
          Fin 2 → MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) K)
          h) := by
  rw [substFormCopy, comp_aeval_apply]
  exact congrArg (fun f => aeval f h) (funext fun j => by fin_cases j <;> simp)

section Scheme3

variable {p : ℕ} {K : Type} [Field K] {r m : ℕ}

private def torusPairPoly (K : Type) [Field K] (r : ℕ) : Fin 2 → MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) K :=
  ![X ArithmeticCore.HeightElimination.AuxVar2.unitA ^ r * X ArithmeticCore.HeightElimination.AuxVar2.prodA, X ArithmeticCore.HeightElimination.AuxVar2.unitB ^ r * X
      ArithmeticCore.HeightElimination.AuxVar2.prodB]

private theorem frobenius_lift_X_eq_coeff_zero_pow (y : ArithmeticCore.HeightElimination.AuxVar2 r) :
    wittFrobeniusSubstitution p (uniformDepth r m) K (X y) = (wittVariables p (uniformDepth r m) K y).coeff 0 ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]

private theorem ev_frobenius_X {ι S : Type} [CommRing S] [Algebra K S] (ζ : CoordinateFamily p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (wittVariables p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [wittVariables, WittVector.coeff_mk]
  rw [wittFrobeniusSubstitution, aeval_X, this, map_pow, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem ev_torusPair_frobenius [Fact p.Prime] (h : MvPolynomial (Fin 2) K) :
    ev K (constantDepth 2 (m + 1)) (torusPairFamily p K r m) (wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) K h) =
      wittFrobeniusSubstitution p (uniformDepth r m) K (aeval (torusPairPoly K r) h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, ev_frobenius_X]
  fin_cases i <;>
    simp only [torusPairFamily, torusPairPoly, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_pow, frobenius_lift_X_eq_coeff_zero_pow,
      ← WittVector.constantCoeff_apply] <;>
    ring

private theorem frobenius_substVar_mem [Fact p.Prime] (j : Fin 2) :
    wittFrobeniusSubstitution p (uniformDepth r m) K ((![X ArithmeticCore.HeightElimination.AuxVar2.a, X ArithmeticCore.HeightElimination.AuxVar2.c - X ArithmeticCore.HeightElimination.AuxVar2.a] :
            Fin 2 → MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) K) j) ∈
      weightAtMost p (uniformDepth r m) K 1 1 := by
  have hj : ((![X ArithmeticCore.HeightElimination.AuxVar2.a, X ArithmeticCore.HeightElimination.AuxVar2.c - X ArithmeticCore.HeightElimination.AuxVar2.a] : Fin 2 →
      MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) K) j).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
  simpa using frobeniusLift_mem_weightAtMost2 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem frobenius_torusPairPoly_mem [Fact p.Prime] (j : Fin 2) :
    wittFrobeniusSubstitution p (uniformDepth r m) K (torusPairPoly K r j) ∈ weightAtMost p (uniformDepth r m) K 1 ((r : ℝ) + 1) := by
  have hj : (torusPairPoly K r j).IsHomogeneous (1 * r + 1) := by
    fin_cases j <;> exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  simpa using frobeniusLift_mem_weightAtMost2 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem frobenius_subst_sub_mem_relation [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) {δ : ℕ} (hh : h.totalDegree ≤ δ) :
    wittFrobeniusSubstitution p (uniformDepth r m) _
              (aeval (![X ArithmeticCore.HeightElimination.AuxVar2.a, X ArithmeticCore.HeightElimination.AuxVar2.c - X ArithmeticCore.HeightElimination.AuxVar2.a] : Fin 2 →
                  MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) (PrimeFieldClosure p)) h) -
            wittFrobeniusSubstitution p (uniformDepth r m) _ (aeval (torusPairPoly (PrimeFieldClosure p) r) h) ∈
      relationSubspace p (PrimeFieldClosure p) r m k * weightAtMost p (uniformDepth r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have e₀ : (![X ArithmeticCore.HeightElimination.AuxVar2.a, X ArithmeticCore.HeightElimination.AuxVar2.c - X ArithmeticCore.HeightElimination.AuxVar2.a] 0 : MvPolynomial
      (ArithmeticCore.HeightElimination.AuxVar2 r) (PrimeFieldClosure p)) - torusPairPoly (PrimeFieldClosure p) r 0 =
      map (Int.castRingHom _) (ArithmeticCore.HeightElimination.rel r 2) := by
    simp [ArithmeticCore.HeightElimination.rel, torusPairPoly]
  have e₁ : (![X ArithmeticCore.HeightElimination.AuxVar2.a, X ArithmeticCore.HeightElimination.AuxVar2.c - X ArithmeticCore.HeightElimination.AuxVar2.a] 1 : MvPolynomial
      (ArithmeticCore.HeightElimination.AuxVar2 r) (PrimeFieldClosure p)) - torusPairPoly (PrimeFieldClosure p) r 1 =
      map (Int.castRingHom _) (ArithmeticCore.HeightElimination.rel r 4) + map (Int.castRingHom _) (ArithmeticCore.HeightElimination.rel r 3) :=
          by
    simp [ArithmeticCore.HeightElimination.rel, torusPairPoly]
    ring
  rw [comp_aeval_apply, comp_aeval_apply]
  refine aeval_sub_aeval_mem_mul_weight_at_most _ (by positivity) _ _
    (fun j => mem_weight_at_most_of_le (frobenius_substVar_mem j) (le_add_of_nonneg_left r.cast_nonneg))
    frobenius_torusPairPoly_mem (Fin.forall_fin_two.2 ⟨?_, ?_⟩) h δ hh <;>
    refine mem_mul_weightAtMost_zero _ ?_ <;> rw [← map_sub]
  · rw [e₀]
    exact frobenius_rel_mem_relationSubspace p r m k 2 hk
  · rw [e₁, map_add]
    exact add_mem (frobenius_rel_mem_relationSubspace p r m k 4 hk)
      (frobenius_rel_mem_relationSubspace p r m k 3 hk)

private theorem mem_weightAtMost_of_indicator_bounds [Fact p.Prime] {Q : CoordPolynomial K (uniformDepth r m)}
    (τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) {A B : ℝ}
    (h₁ : Q ∈ weightAtMost p (uniformDepth r m) K (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA}) A)
    (h₂ : Q ∈ weightAtMost p (uniformDepth r m) K (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodB}) A)
    (h₃ : Q ∈ weightAtMost p (uniformDepth r m) K (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitA}) B)
    (h₄ : Q ∈ weightAtMost p (uniformDepth r m) K (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitB}) B)
    (h₅ : Q ∈ weightAtMost p (uniformDepth r m) K (indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB,
        ArithmeticCore.HeightElimination.AuxVar2.unitA, ArithmeticCore.HeightElimination.AuxVar2.unitB}ᶜ)) 0) :
    Q ∈ weightAtMost p (uniformDepth r m) K τ (τ ArithmeticCore.HeightElimination.AuxVar2.prodA * A + τ ArithmeticCore.HeightElimination.AuxVar2.prodB * A + τ
        ArithmeticCore.HeightElimination.AuxVar2.unitA * B + τ ArithmeticCore.HeightElimination.AuxVar2.unitB * B) := by
  set S := ∑ y, τ y
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => hτ y
  set w : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ :=
      fun x => τ ArithmeticCore.HeightElimination.AuxVar2.prodA * indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA} x + τ ArithmeticCore.HeightElimination.AuxVar2.prodB * indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodB} x +
    τ ArithmeticCore.HeightElimination.AuxVar2.unitA * indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitA} x + τ ArithmeticCore.HeightElimination.AuxVar2.unitB * indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitB}
        x + S * indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB, ArithmeticCore.HeightElimination.AuxVar2.unitA, ArithmeticCore.HeightElimination.AuxVar2.unitB}ᶜ x
    with hw
  have hle : ∀ x, τ x ≤ w x := by
    intro x
    by_cases h : x ∈ ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB, ArithmeticCore.HeightElimination.AuxVar2.unitA,
        ArithmeticCore.HeightElimination.AuxVar2.unitB} : Finset (ArithmeticCore.HeightElimination.AuxVar2 r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [hw, indicatorWeight2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hx : τ x ≤ S := Finset.single_le_sum (fun y _ => hτ y) (Finset.mem_univ x)
      simpa [hw, indicatorWeight2, h₁, h₂, h₃, h₄] using hx
  refine mem_weightAtMost_iff.2 fun a ha => (indexWeight_mono hle a).trans ?_
  have e : indexWeight p w a = τ ArithmeticCore.HeightElimination.AuxVar2.prodA * indexWeight p (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodA}) a + τ
      ArithmeticCore.HeightElimination.AuxVar2.prodB * indexWeight p (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.prodB}) a +
      τ ArithmeticCore.HeightElimination.AuxVar2.unitA * indexWeight p (indicatorWeight2 {ArithmeticCore.HeightElimination.AuxVar2.unitA}) a + τ ArithmeticCore.HeightElimination.AuxVar2.unitB * indexWeight p (indicatorWeight2
          {ArithmeticCore.HeightElimination.AuxVar2.unitB}) a +
      S * indexWeight p (indicatorWeight2 ({ArithmeticCore.HeightElimination.AuxVar2.prodA, ArithmeticCore.HeightElimination.AuxVar2.prodB, ArithmeticCore.HeightElimination.AuxVar2.unitA,
          ArithmeticCore.HeightElimination.AuxVar2.unitB}ᶜ)) a := by
    simp only [hw, indexWeight_eq_sum_support, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h₁ a ha) (hτ ArithmeticCore.HeightElimination.AuxVar2.prodA),
    mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h₂ a ha) (hτ ArithmeticCore.HeightElimination.AuxVar2.prodB),
    mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h₃ a ha) (hτ ArithmeticCore.HeightElimination.AuxVar2.unitA),
    mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h₄ a ha) (hτ ArithmeticCore.HeightElimination.AuxVar2.unitB),
    mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h₅ a ha) hS]

private theorem has_witt_degree_bound_pair_entry [Fact p.Prime] (j : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) (PrimeFieldClosure p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (torusPairFamily p (PrimeFieldClosure p) r m j) := by
  have hu (y : ArithmeticCore.HeightElimination.AuxVar2 r) : WittAuxiliary.HasWittDegreeBound (weightFiltration p (uniformDepth r m) (PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (wittVariables p (uniformDepth r m) (PrimeFieldClosure p) y) :=
    (genericWitt_degreeBound Finset.univ y m).of_eq2 (by simp)
  fin_cases j
  · exact (((hu ArithmeticCore.HeightElimination.AuxVar2.unitA).pow r).mul (hu ArithmeticCore.HeightElimination.AuxVar2.prodA)).of_eq2 (by push_cast; ring)
  · exact (((hu ArithmeticCore.HeightElimination.AuxVar2.unitB).pow r).mul (hu ArithmeticCore.HeightElimination.AuxVar2.prodB)).of_eq2 (by push_cast; ring)

private theorem ev_torusPair_mem_span_aux [Fact p.Prime] {s l k : ℕ} (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : auxDegreeBound r s l m ≤ k) (τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : CoordPolynomial (PrimeFieldClosure p) (constantDepth 2 (m + 1))}
    (hx : x ∈ auxiliaryProductSpace p (PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (torusPairFamily p _ r m) x ∈
      Submodule.span (PrimeFieldClosure p) (auxiliaryGenerators p r s l m k τ) *
        weightAtMost p (uniformDepth r m) _ 1 (2 * gapExponent r s l m + ((r : ℝ) + 1) * δ) := by
  suffices auxiliaryProductSpace p (PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (PrimeFieldClosure p) (auxiliaryGenerators p r s l m k τ) *
        weightAtMost p (uniformDepth r m) _ 1 (2 * gapExponent r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (torusPairFamily p _ r m)).toLinearMap from this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, A, hA, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  obtain ⟨auxPoly, hE, h₁, h₂, h₃, h₄, h₅⟩ := exists_preimage_of_auxiliarySpace p r s l m P hr hl hp hP
  have hProductBound : (r + 1) * (2 * ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s)) ≤ auxDegreeBound r s l m :=
    Nat.mul_le_mul_right _ (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) r; omega)
  have hAuxGenMem : auxPoly ∈ auxiliaryGenerators p r s l m k τ :=
    ⟨quotient_mem_aux_sup_mul_weightAtMost p r s l m k P auxPoly hr hl hp hk hP hE,
      mem_weight_at_most_of_le (weightAtMost_pair_of_singletons p r s l m auxPoly hr hl h₁ h₂ h₃ h₄ h₅).1
        (by exact_mod_cast hProductBound),
      mem_weightAtMost_of_indicator_bounds τ hτ h₁ h₂ h₃ h₄ h₅⟩
  have hX (y : ArithmeticCore.HeightElimination.AuxVar2 r) : frobeniusVar p (PrimeFieldClosure p) r m y ∈ weightAtMost p (uniformDepth r m) (PrimeFieldClosure p) 1 1 :=
      by
    unfold frobeniusVar
    simpa using frobeniusLift_mem_weightAtMost2 (p := p) (fun _ => Nat.le_add_left 1 m)
      (isHomogeneous_X (PrimeFieldClosure p) y)
  have hAppliedBound := SevenSlotEmbedding.ev_mem_weightAtMost (fun _ => le_rfl) (has_witt_degree_bound_pair_entry (r := r)) hA
  rw [hE, mul_assoc, mul_left_comm]
  refine Submodule.mul_mem_mul (Submodule.subset_span hAuxGenMem)
    (mem_weight_at_most_of_le (mul_mem_weightAtMost (pow_mem_weight_le (mul_mem_weightAtMost (hX _) (hX _)) _) hAppliedBound) (le_of_eq ?_))
  push_cast
  ring

end Scheme3

theorem frobenius_substForm_mem_weightAtMost (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    wittFrobeniusSubstitution p (uniformDepth r m) K (aeval (![X ArithmeticCore.HeightElimination.AuxVar2.a, X ArithmeticCore.HeightElimination.AuxVar2.c - X
            ArithmeticCore.HeightElimination.AuxVar2.a] : Fin 2 → MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) K)
            h) ∈
      weightAtMost p (uniformDepth r m) K 1 δ := by
  rw [comp_aeval_apply]
  simpa using aeval_mem_weightAtMost_of_totalDegree zero_le_one _ frobenius_substVar_mem h δ hh

theorem frobenius_substForm_mem_aux_sup (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : auxDegreeBound r s l m ≤ k) (τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ) (hh : h.totalDegree ≤ δ)
    (hFrobeniusLiftMem : wittFrobeniusSubstitution p _ (PrimeFieldClosure p) h ∈ auxiliaryProductSpace p (PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    wittFrobeniusSubstitution p (uniformDepth r m) _
            (aeval (![X ArithmeticCore.HeightElimination.AuxVar2.a, X ArithmeticCore.HeightElimination.AuxVar2.c - X ArithmeticCore.HeightElimination.AuxVar2.a] : Fin 2 →
                MvPolynomial (ArithmeticCore.HeightElimination.AuxVar2 r) (PrimeFieldClosure p)) h) ∈
      Submodule.span _ (auxiliaryGenerators p r s l m k τ) *
          weightAtMost p (uniformDepth r m) _ 1 (2 * gapExponent r s l m + ((r : ℝ) + 1) * δ) ⊔
        relationSubspace p _ r m k * weightAtMost p (uniformDepth r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have hk₁ : 1 ≤ k := le_trans (Nat.mul_pos (by positivity) (Nat.mul_pos
    (by unfold ArithmeticCore.HeightElimination.baseMultiplicity; positivity) (by omega))) hk
  have hE := ev_torusPair_mem_span_aux hr hl hp hk τ hτ δ hFrobeniusLiftMem
  rw [ev_torusPair_frobenius] at hE
  have hsum := add_mem (Submodule.mem_sup_right (frobenius_subst_sub_mem_relation hk₁ h hh))
    (Submodule.mem_sup_left hE)
  rwa [sub_add_cancel] at hsum

end ArithBounds.AlgebraicStep
