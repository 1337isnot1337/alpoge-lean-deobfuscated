/- Reading edition
Records that bound, exceptionality, column exchange and generic sequence conditions are
monotone in their size parameter, stable under maps and restrictions, and descend from
sum-indexed coordinates to the left summand.
-/

module
public import P.AbelianHeights.A.ArchimedeanBoundInterfaces
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype Matrix

theorem bounded_mono203 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem univariateCoefficientBound_mono16 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono203 h (hq.2 k)⟩

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : Exceptional2 e t) : Exceptional2 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, bounded_mono203 h hb, hz⟩

theorem exceptional_map3 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {t : σ → A}
    (ht : Exceptional2 e t) : Exceptional2 e (f ∘ t) := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  refine ⟨H, h0, hb, ?_⟩
  have : aeval (f ∘ t) H = f (aeval t H) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [this, hz, map_zero]

theorem restrictedPolynomial_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : Specialization12.BoundedGeneratorsAfterInvertingFactorial g I) : Specialization12.BoundedGeneratorsAfterInvertingFactorial g' I := by
  obtain ⟨f, hf, hfProp⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, bounded_mono203 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded2]⟩
  · obtain ⟨a, ha⟩ := hfProp F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

variable {𝒞 : Cone} {g : ℕ} {𝓗 : ConePolynomialData 𝒞 g}

theorem sized_mono {s s' : ℕ} (h : s ≤ s') (hS : 𝓗.Sized2 s) : 𝓗.Sized2 s' where
  baseLe3 := hS.baseLe3.trans h
  forms2 := ⟨fun f => bounded_mono203 h (hS.forms2.1 f), fun E => bounded_mono203 h (hS.forms2.2.1 E),
    fun a e e' c => bounded_mono203 h (hS.forms2.2.2.1 a e e' c), fun α => bounded_mono203 h (hS.forms2.2.2.2 α)⟩
  generated := restrictedPolynomial_mono h hS.generated
  integral := fun y =>
    let ⟨q, hq, hb, hI⟩ := hS.integral y
    ⟨q, hq, univariateCoefficientBound_mono16 h hb, hI⟩

theorem columnExchange_mono {b s s' : ℕ} (h : s ≤ s') (hC : 𝓗.HasWeightedFrobeniusRelations b s) : 𝓗.HasWeightedFrobeniusRelations b s' :=
  fun p _ hp => hC p (h.trans_lt hp)

theorem forGenericSequence_mono {s s' : ℕ} (h : s ≤ s') {E : IndependentParameterField} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {shiftDerivation : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hG : ForGenericSequence s E w a₀ T shiftDerivation x v) : ForGenericSequence s' E w a₀ T shiftDerivation x v where
  weightedColumnBlocks := ⟨hG.weightedColumnBlocks.1.trans h, hG.weightedColumnBlocks.2.1.trans h, fun l => exceptional_mono h (hG.weightedColumnBlocks.2.2 l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  specialises := hG.specialises

theorem specialises_comp {τ τ' K F : Type} [CommRing K] [CommRing F] (f : τ' → τ) {w : τ → K} {w' : τ → F}
    (h : Specialises2 w w') : Specialises2 (w ∘ f) (w' ∘ f) := fun P hP => by
  have := h (rename f P) (by rw [aeval_rename]; exact hP)
  rwa [aeval_rename] at this

theorem genericSequence_restrict_inl {s : ℕ} {E : IndependentParameterField} [DecidableEq E.τ] {θ η F : Type} [Fintype θ] [Fintype η] [Field F]
    {w : θ ⊕ η → E.K} {a₀ : θ} {T : E.τ → θ} {shiftDerivation : E.τ → Derivation ℚ E.K E.K} {x : θ ⊕ η → F}
    {v : E.τ → θ ⊕ η → F} (hG : ForGenericSequence s E w (.inl a₀) (.inl ∘ T) shiftDerivation x v) :
    ForGenericSequence s E (w ∘ .inl) a₀ T shiftDerivation (x ∘ .inl) (fun t => v t ∘ .inl) where
  weightedColumnBlocks := ⟨hG.weightedColumnBlocks.1, le_trans (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _) hG.weightedColumnBlocks.2.1,
    fun l => hG.weightedColumnBlocks.2.2 (.inl l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  specialises := by
    have := specialises_comp (Sum.map Sum.inl (Prod.map id Sum.inl)) hG.specialises
    convert this using 1 <;> funext q <;> rcases q with q | q <;> rfl

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
