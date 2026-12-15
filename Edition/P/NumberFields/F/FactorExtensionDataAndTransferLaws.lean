/- Reading edition
Defines auxiliary factor variables, relations and height parameters, formulates Witt
vanishing transfer laws and derives balanced multiples from a fractional ideal
approximation hypothesis.
-/

import P.NumberFields.W.WittVanishingAndRuleInequalities

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination

abbrev ExtendedVariable (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev ExtendedRelation (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def extendedPoint4 (z : ι → R) (U V : Fin s → R) : ExtendedVariable ι s → R := Sum.elim z (Sum.elim U V)

def extendedRelations4 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : ExtendedRelation κ s →
    MvPolynomial (ExtendedVariable ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def extendedStageVariable (u : ℕ → ι) (s : ℕ) : ℕ → ExtendedVariable ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def extendedWeight2 (τ : ι → ℝ) : ExtendedVariable ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def extendedDegreeBound2 (k : ℕ) : ℕ := 8 * k ^ 2

def balanceConstant (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)

def IsBalancedAt {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, balanceConstant F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * balanceConstant F * c

def reindexWittCoordinates (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    CoordPolynomial K (fun _ : ι => n) →ₐ[K] CoordPolynomial K (fun _ : ι' => n) :=
  rename fun v : CoordIndex (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : CoordIndex (fun _ : ι' => n))

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory MvPolynomial NumberField HeightElimination

def FractionalIdealApproximation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F)
      (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, balanceConstant F * N w ≤ w u ∧ w u ≤ 3 * balanceConstant F * N w

def BalancedMultipleExistence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ IsBalancedAt (u * v) (Real.exp (logNorm2 u))

def BalancedElementBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ balanceConstant F * c →
      IsBalancedAt x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * balanceConstant F * c ∧
    Real.log (balanceConstant F * c) ≤ logNorm2 x ∧ logNorm2 x ≤ Real.log (3 * balanceConstant F * c)

def BoundedFactorization2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm2 u ≤ logNorm2 U ∧
    logHouse U ≤ logHouse u + Real.log (9 * balanceConstant F) ∧ logHouse V ≤ logHouse u + Real.log (9 * balanceConstant F) ∧
    logHouse M ≤ Real.log (9 * balanceConstant F ^ 2) ∧ logNorm2 M ≤ Real.log (9 * balanceConstant F ^ 2)

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def NullSpaceMapCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : CoordPolynomial K (fun _ : ν => n) →ₐ[K] CoordPolynomial K (fun _ : ν' => n)) (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ν => n))
    (r' : CoordinateFamily p κ' (CoordPolynomial K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → CoordPolynomial K fun _ : ν => n) (U' : ℕ → φ → CoordPolynomial K fun _ : ν' => n),
    (weightAtMost p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weightAtMost p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (weightAtMost p (fun _ : ν => n) K 1 k ⊓ weightAtMost p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weightAtMost p (fun _ : ν' => n) K 1 k' ⊓ weightAtMost p (fun _ : ν' => n) K τ' (γ' j)) →
    (relationSpace p K n k r).map ψ.toLinearMap ≤ relationSpace p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (weightAtMost p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ relationSpace p K n k' r') * weightAtMost p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def WeightReindexingBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
      (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (weightAtMost p (fun _ : ι => n) K ω γ).map (reindexWittCoordinates K n f).toLinearMap ≤
        weightAtMost p (fun _ : ι' => n) K ω' (c * γ) ∧
    (weightAtLeast p (fun _ : ι => n) K ω γ).map (reindexWittCoordinates K n f).toLinearMap ≤
        weightAtLeast p (fun _ : ι' => n) K ω' (c * γ)

def WittCoordinateEvaluationReindexing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S]
      (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : CoordinateFamily p ι' S) (G : CoordPolynomial K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (reindexWittCoordinates K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def FrobeniusLiftReindexing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    reindexWittCoordinates K n f (wittFrobeniusSubstitution p (fun _ : ι => n) K (X l)) = wittFrobeniusSubstitution p (fun _ : ι' => n) K (X (f l))

def WittEvaluationReindexing2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (ResidueClosureWittVectors p)),
    eval₂ (WittVector.map C) (wittVariables p (fun _ : ι' => n) (PrimeCoordinates.PrimeFieldClosure p)) (rename f P) =
      WittVector.map (reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n f).toRingHom
        (eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) P)

def RelationSpaceReindexing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι')
      (e : κ → κ')
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (r' : CoordinateFamily p κ' (CoordPolynomial K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (reindexWittCoordinates K n f).toRingHom (r i)) →
    (relationSpace p K n k r).map (reindexWittCoordinates K n f).toLinearMap ≤ relationSpace p K n k' r'

def FactorRelationPowerTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ)
      (r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ν => n)) (i : κ)
    (m : ResidueClosureWittVectors p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (wittVariables p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p))
        (C m * X a - X b * X c) →
    Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) (X a) ^ g} *
        weightAtMost p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ≤
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) (X b) ^ g} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k' r) * weightAtMost p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k'

def FactorExtensionVanishingDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → ResidueClosureWittVectors p)
      (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → ResidueClosureWittVectors p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    vanishesOnWittNullSpace p n s k' (extendedPoint4 z U V) (extendedRelations4 ρ u m) (extendedStageVariable u s) g (extendedWeight2 τ)
        (fun j => γ j / 2) →
    vanishesOnWittNullSpace p n s k z ρ u g τ γ

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory MvPolynomial NumberField HeightElimination

def ExtendedPointHeightBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * balanceConstant F) ≤ J / 4 →
    (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, logHouse (U j) ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧
      logHouse (V j) ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F)) →
    ∀ l, logHouse (extendedPoint4 z U V l) ≤ extendedWeight2 τ l * (2 * J) ∧ extendedWeight2 τ l ≤ 1 / 4

def ExtendedRelationBounds2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, hasDegreeAndHeightBound k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * logHouse (m j) ≤ 2 * J) →
    ∀ i, hasDegreeAndHeightBound (extendedDegreeBound2 k) Q' (2 * J) (extendedRelations4 ρ u m i) ∧ eval (extendedPoint4 z U V) (extendedRelations4 ρ u m i) = 0

def ExtendedStageAndNormBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * balanceConstant F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm2 (z (u j)) / J)) →
    M ≠ 0 → logNorm2 M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      logNorm2 (z (u j)) ≤ logNorm2 (U j) ∧ logNorm2 (m j) ≤ Real.log (9 * balanceConstant F ^ 2)) →
    (∀ j < s, g j ≤ extendedDegreeBound2 k ∧
      (∀ φ : F →+* ℂ, house ((extendedPoint4 z U V (extendedStageVariable u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((extendedPoint4 z U V (extendedStageVariable u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (extendedDegreeBound2 k : ℝ) ≤
          g j * (logNorm2 (extendedPoint4 z U V (extendedStageVariable u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ logNorm2 (M * ∏ j, m j) ≤ (extendedDegreeBound2 k : ℝ) * (2 * J)

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory NumberField HeightElimination

namespace BalancedMultiples

lemma balance_constant_pos (F : Type) [Field F] [NumberField F] : 0 < balanceConstant F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold balanceConstant
  positivity

lemma abs_norm_span_singleton_le_prod_exp {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logNorm2 u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, logNorm2, mul_div_cancel₀ _ hd.ne', integerLogHeight,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end BalancedMultiples

theorem balanced_multiple_of_ideal_approx : ∀ (_ : FractionalIdealApproximation), BalancedMultipleExistence := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F))
      (fun _ => Real.exp (logNorm2 u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _)
        (BalancedMultiples.abs_norm_span_singleton_le_prod_exp u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (BalancedMultiples.balance_constant_pos F) (Real.exp_pos _)))

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open NumberField

private lemma house_le_of_forall_embedding_norm_le {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma abs_int_norm_eq_prod_places {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma abs_norm_bounds_of_balanced {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ)
    (hc : 1 ≤ balanceConstant F * c)
    (hx : IsBalancedAt x c) :
    (balanceConstant F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * balanceConstant F * c) ^ Module.finrank ℚ F := by
  rw [abs_int_norm_eq_prod_places, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem balanced_element_bounds : BalancedElementBounds := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * balanceConstant F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * balanceConstant F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have hHouseLe : house (x : F) ≤ 3 * balanceConstant F * c := house_le_of_forall_embedding_norm_le _ hB hconj
  obtain ⟨hlo, hhi⟩ := abs_norm_bounds_of_balanced x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have hLogNormEq : ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [ArithmeticCore.integerLogHeight, max_eq_right hN1]
  refine ⟨fun φ => ?_, hHouseLe, ?_, ?_⟩
  · refine hHouseLe.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [ArithmeticCore.NumberFields.logNorm2, hLogNormEq, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [ArithmeticCore.NumberFields.logNorm2, hLogNormEq, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open NumberField Module
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

namespace IdealSheafHeightBounds

theorem log_balance_constant_eq (F : Type) [Field F] [NumberField F] :
    Real.log (balanceConstant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold balanceConstant
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem balance_constant_pos (F : Type) [Field F] [NumberField F] : 0 < balanceConstant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold balanceConstant
  positivity

end IdealSheafHeightBounds

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem null_space_map_of_stage_bounds : NullSpaceMapCriterion := by
  intro p _ K _ ν ν' κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup, Submodule.sup_mul,
          Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply]
        have hA := hU j hjs f
        have hS : Submodule.span K {U' j f} ⊔ relationSpace p K n k' r' ≤
            Submodule.span K {U' j f} ⊔ relationSpace p K n k' r' ⊔ null p K n k' r' τ' γ' U' j :=
                le_sup_left
        exact hA.trans (mul_le_mul' hS le_rfl)
      · exact (mul_le_mul' h0 hD).trans (mul_le_mul' (le_sup_right.trans le_sup_left) le_rfl)
      · exact (mul_le_mul' ih' hD).trans (mul_le_mul' le_sup_right le_rfl)
  exact key s le_rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem ev_reindex_witt_coordinates : WittCoordinateEvaluationReindexing := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end
