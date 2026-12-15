/- Reading edition
Embeds univariate polynomials over multivariate integer polynomials with a weighted extra
variable, proves weighted homogeneity of the images, builds a cone from a projection lift
and states its size and height bounds.
-/

module
public import P.AbelianHeights.P.ProjectionLiftInterfaces
public import P.AbelianHeights.E.EffectiveThetaConeAndFrameBounds
public import P.AbelianHeights.C.ConeHeightAndThetaLiftingConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype

def polyToMv {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : MvPolynomial (σ ⊕ Unit) ℤ :=
  q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr ()))

def extraVarWeight (σ : Type) (wt : ℕ) : σ ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => wt


namespace GradedHeightReduction

theorem aeval_polyToMv {σ S : Type} [CommRing S] (q : Polynomial (MvPolynomial σ ℤ)) (t : σ → S) (y : S) :
    aeval (Sum.elim t fun _ => y) (polyToMv q) = q.eval₂ (aeval (R := ℤ) t).toRingHom y := by
  rw [polyToMv, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · ext <;> simp
  · simp

theorem pderiv_inr_polyToMv {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) :
    pderiv (Sum.inr ()) (polyToMv q) = polyToMv (Polynomial.derivative q) := by
  have h0 : ∀ a : MvPolynomial σ ℤ, pderiv (Sum.inr ()) (rename Sum.inl a : MvPolynomial (σ ⊕ Unit) ℤ) = 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, pderiv_X]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [polyToMv, Polynomial.eval₂_add, Polynomial.derivative_add, map_add] at *; rw [hp, hq]
  | monomial k a =>
    simp only [polyToMv, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, h0, pderiv_X_self]
    cases k with
    | zero => simpa using h0 a
    | succ k =>
      simp [Polynomial.eval₂_monomial, h0, Polynomial.derivative_monomial]
      ring

theorem isWeightedHomogeneous_rename {σ τ R : Type} [CommSemiring R] {e : σ → τ} (he : Function.Injective e)
    {w : σ → ℕ} {w' : τ → ℕ} (hw : ∀ i, w' (e i) = w i) {P : MvPolynomial σ R} {D : ℕ}
    (hP : P.IsWeightedHomogeneous w D) : (rename e P).IsWeightedHomogeneous w' D := by
  classical
  intro c hc
  rw [← MvPolynomial.mem_support_iff, support_rename_of_injective he, Finset.mem_image] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  rw [← hP (MvPolynomial.mem_support_iff.1 hc')]
  simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, hw, add_mul]

theorem polyToMv_isWeightedHomogeneous {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {wt D : ℕ}
    (hq : ∀ i, q.coeff i = 0 ∨ ∃ d, d + i * wt = D ∧ (q.coeff i).IsHomogeneous d) :
    (polyToMv q).IsWeightedHomogeneous (extraVarWeight σ wt) D := by
  rw [polyToMv, Polynomial.eval₂_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rcases hq i with h | ⟨d, hd, h⟩
  · simp [h, isWeightedHomogeneous_zero]
  · rw [← hd]
    refine (isWeightedHomogeneous_rename Sum.inl_injective (w' := extraVarWeight σ wt) (fun _ => rfl) h).mul ?_
    have := (isWeightedHomogeneous_X (R := ℤ) (extraVarWeight σ wt) (Sum.inr ())).pow i
    simpa [extraVarWeight, mul_comm] using this

theorem weightedComponent_mem_span_of_homogeneous {σ : Type} {w : σ → ℕ} {F : MvPolynomial σ ℤ} {D : ℕ}
    (hF : F.IsWeightedHomogeneous w D) {G : MvPolynomial σ ℤ} (hG : G ∈ Ideal.span {F}) (m : ℕ) :
    weightedHomogeneousComponent w m G ∈ Ideal.span {F} := by
  classical
  obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hG
  clear hG
  induction H using MvPolynomial.induction_on' with
  | monomial d c =>
    have h := (isWeightedHomogeneous_monomial w d c rfl).mul hF
    rw [weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h)]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact zero_mem _
  | add p q hp hq => rw [add_mul, map_add]; exact add_mem hp hq

end GradedHeightReduction

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

namespace GradedHeightReduction
variable {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : WeightedAlgebraicPresentation s ρ w θ u v n)

theorem polyToMv_F_weightedHomogeneous :
    (polyToMv π.F).IsWeightedHomogeneous (extraVarWeight _ π.wt) (π.F.natDegree * π.wt) := by
  refine polyToMv_isWeightedHomogeneous fun i => ?_
  by_cases hi : i ≤ π.F.natDegree
  · exact Or.inr ⟨_, by rw [← add_mul, Nat.sub_add_cancel hi], π.homogeneous.2.1 i hi⟩
  · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

theorem polyToMv_derivative_weightedHomogeneous :
    (polyToMv (Polynomial.derivative π.F)).IsWeightedHomogeneous (extraVarWeight _ π.wt)
      ((π.F.natDegree - 1) * π.wt) := by
  refine polyToMv_isWeightedHomogeneous fun i => ?_
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ π.F.natDegree
  · refine Or.inr ⟨(π.F.natDegree - (i + 1)) * π.wt, by rw [← add_mul]; congr 1; omega, ?_⟩
    have hc : ((i : MvPolynomial (Fin (n + 2)) ℤ) + 1).IsHomogeneous 0 := by
      simpa using isHomogeneous_C (Fin (n + 2)) ((i : ℤ) + 1)
    simpa using (π.homogeneous.2.1 (i + 1) hi).mul hc
  · left
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem polyToMv_num_weightedHomogeneous (k : ι) :
    (polyToMv (π.num (some k))).IsWeightedHomogeneous (extraVarWeight _ π.wt) π.Δ.totalDegree := by
  simpa using polyToMv_isWeightedHomogeneous (π.homogeneous.2.2 (some k))

end GradedHeightReduction

open GradedHeightReduction

def WeightedAlgebraicPresentation.cone2 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : WeightedAlgebraicPresentation s ρ w θ u v n) (m : ℕ) : Cone where
  θ := Fin (n + 2)
  η := Unit
  Φ := γ × α
  A := Unit
  wt := fun _ => π.wt
  I := Ideal.span {polyToMv π.F}
  blockOfSubmodules := fun _ hG m => weightedComponent_mem_span_of_homogeneous (polyToMv_F_weightedHomogeneous π) hG m
  integral := fun y => ⟨π.F, π.monic.1, by cases y; exact Ideal.subset_span rfl⟩
  k₁ := 2 * m * π.Δ.totalDegree
  W := fun f : γ × α => (polyToMv (π.num (some (v f.1))) * polyToMv (π.num (some (θ f.2)))) ^ m
  weightedHomogeneous := fun f => by
    have := ((polyToMv_num_weightedHomogeneous π (v f.1)).mul (polyToMv_num_weightedHomogeneous π (θ f.2))).pow m
    rw [show 2 * m * π.Δ.totalDegree = m • (π.Δ.totalDegree + π.Δ.totalDegree) by rw [smul_eq_mul]; ring]
    exact this
  bound := fun _ => {Sum.inr ()}
  eqn := fun _ _ => polyToMv π.F
  genMem := fun _ _ => Ideal.subset_span rfl
  Δ := fun _ => rename Sum.inl π.Δ * polyToMv (Polynomial.derivative π.F)
  homogeneous2 := fun _ =>
    ⟨_, (isWeightedHomogeneous_rename Sum.inl_injective (w' := extraVarWeight _ π.wt) (fun _ => rfl)
      π.homogeneous.1).mul (polyToMv_derivative_weightedHomogeneous π)⟩
  dvd2 := fun _ => by
    refine (dvd_of_eq ?_).trans (dvd_mul_left _ _)
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp) ⟨Sum.inr (), Finset.mem_singleton_self _⟩]
    exact pderiv_inr_polyToMv π.F
  span := fun _ _ hG => Ideal.mul_mem_left _ _ (Ideal.span_mono
    (by rintro _ rfl; exact ⟨⟨Sum.inr (), Finset.mem_singleton_self _⟩, rfl⟩) hG)

def coneSizeBound (s m c : ℕ) : ℕ := c + 2 ^ ((m + 1) * (3 * s + 3) ^ 2)

def projectionCone_bounded : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]
  (s ρ n m N : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : WeightedAlgebraicPresentation s ρ w θ u v n),
  coneSizeBound s m (card γ * card α) ≤ N → (π.cone2 m).HasComplexityAtMost N

def projectionCone_wittBound : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]
  (s ρ b n m p₀ : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : WeightedAlgebraicPresentation s ρ w θ u v n),
  (∃ a, w (θ a) = 1) → 0 < m → π.Approximation3 b p₀ →
    (π.cone2 m).RegularFunctionsWithPrimeBound 1 m (b * m + (π.F.natDegree - 1) * π.wt)
      fun _ => p₀ + b * m + π.F.natDegree * π.wt

def exceptional_of_vanishing_offset : Prop := ∀ (G : ℕ → ℕ) (E : IndependentParameterField) (s s' : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K)
  (T : E.τ → ι) (off : MvPolynomial ι ℤ) (F : Type) [Field F] (x : ι → F), Good G → Specialization12.TranscendenceBasisAlgSize G →
  E.StructuralData s w → w ∘ T = E.y → Bounded2 s' off → aeval w off ≠ 0 → Specialises2 w x → aeval x off = 0 →
    Exceptional2 (G^[3] (s + s')) (x ∘ T)

def heightBoundFromLinearForms : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι α β γ : Type) [Fintype α] [Fintype β]
  [Fintype γ] (r ρ s₀ m : ℕ) (x : ι → F) (θ : α → ι) (u : β → ι) (v : γ → ι) (t : Fin r → F)
  (ℓ : Fin r → β × α × α → ℤ) (D : F) (ε C : ℝ), D ≠ 0 → (∃ a, x (θ a) ≠ 0) → x ∘ u ≠ 0 → x ∘ v ≠ 0 → 0 < m →
  0 ≤ ε → ε * (ρ + 1) ≤ 1 → 0 ≤ C → (∀ j q, (ℓ j q).natAbs ≤ s₀) →
  (∀ j, t j = ∑ q, (ℓ j q : F) * (x (u q.1) * x (θ q.2.1) ^ ρ * x (θ q.2.2))) →
  logHeight (fun f : γ × α => (D * x (v f.1) * (D * x (θ f.2))) ^ m) / finrank ℚ F ≤
      (m + ε) * logHeight t / finrank ℚ F + (Real.log |(discr F : ℝ)| / finrank ℚ F + C) →
    logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / m +
        finrank ℚ F * (C + 2 * Real.log (card (β × α × α)) + 2 * Real.log (s₀ + 1))

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
