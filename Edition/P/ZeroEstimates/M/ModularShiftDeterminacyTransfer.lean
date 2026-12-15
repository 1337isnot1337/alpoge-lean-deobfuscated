/- Reading edition
Transfers modular-reduction approximation bounds under an integer-multiple shift along one
coordinate, showing the shifted lift and auxiliary variables are determined by the
corresponding modular linear combination and remaining coordinates.
-/

module

public import P.ZeroEstimates.F.FiberFamilyErrorBound
public import P.ZeroEstimates.F.FiniteLabelMatchingAndRecoding
public import P.ZeroEstimates.T.TriangularModularRecursion
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
  [DecidableEq σ₁] (j : σ₁)

theorem exists_shifted_import_determination {τ : ℝ} {M : ℕ} [NeZero M] {bound12 indexType2 : Type} [Fintype bound12] [Fintype indexType2] (X : SampleDomain → ZMod M)
    (T₀ : SampleDomain → bound12) (T₁ : SampleDomain → indexType2) (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω))
    (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (hV : V none = lift2 X)
    (hVLeft : ∀ a, Loc (V (some (.inl a))) ∧ determinedBy (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ determinedBy (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)) (hE : Bounds5 τ E V) (v' : ℤ)
    (hWrapProb : prob (fun ω => lift2 (shift2 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠
      lift2 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    ∃ (R₀ : SampleDomain → σ₀ → ZMod (p ^ n)) (R₁ : SampleDomain → σ₁ → ZMod (p ^ n)) (R₂ : SampleDomain → ZMod (p ^ n))
      (E'' : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)) (Z₀ : SampleDomain → bound12) (Z₁ : SampleDomain → indexType2) (Z₂ : SampleDomain → ZMod M),
      Uniform2 (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      Indep (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      Uniform2 (fun ω α => E'' α ω) ∧
      Uniform2 (fun ω => ((E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω),
        ((fun a => E'' (some (.inl a)) ω), Z₀ ω), ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))) ∧
      (∀ (s : ZMod (p ^ n)) α, prob (fun ω => rowShear2 E none (some (.inr j)) s α ω ≠
        rowShear2 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) ∧
      determinedBy (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) (pair2 T₁ R₁) ∧
      determinedBy (pair2 T₁ R₁) (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) ∧
      determinedBy (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω))
        (fun ω => (shift2 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω)) ∧
      determinedBy (fun ω => (shift2 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω))
        (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω)) := by
  classical
  have hDeterminedFactors : ∀ {Γ : Type} {Z : SampleDomain → Γ} {V' : SampleDomain → ℤ}, determinedBy V' Z → ∃ g : Γ → ℤ, ∀ ω, V' ω = g (Z ω) := by
    intro Γ Z V' h
    refine ⟨fun c => if hc : ∃ ω, Z ω = c then V' hc.choose else 0, fun ω => ?_⟩
    have hc : ∃ ω', Z ω' = Z ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_cond_eq_true (eq_true hc)]
    exact h _ _ hc.choose_spec.symm
  choose g₀ hg₀ using fun a => hDeterminedFactors (hVLeft a).2
  choose g₁ hg₁ using fun b' => hDeterminedFactors (hV₁ b').2
  have hTauNonneg : 0 ≤ τ := le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_nonneg _) (hE.2 none)
  have hUnionBound : ∀ B C : SampleDomain → Prop, prob (fun ω => B ω ∨ C ω) ≤ prob B + prob C :=
    fun B C => AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or fun ω hB hC h => h.elim hB hC
  have hPairDetermined : ∀ {A B C D : Type} {Z₁ : SampleDomain → A} {Z₂ : SampleDomain → B} {Y₁ : SampleDomain → C} {Y₂ : SampleDomain → D},
      determinedBy Z₁ Y₁ → determinedBy Z₂ Y₂ → determinedBy (pair2 Z₁ Z₂) (pair2 Y₁ Y₂) :=
    fun h₁ h₂ ω ω' h => Prod.ext (h₁ ω ω' (congrArg Prod.fst h)) (h₂ ω ω' (congrArg Prod.snd h))
  have hTripleAux : ∀ {A B C : Type} {Z₁ : SampleDomain → A} {Z₂ : SampleDomain → B} {Z₃ : SampleDomain → C},
      determinedBy Z₁ Z₂ → determinedBy Z₂ Z₃ → determinedBy Z₁ Z₃ := fun h h' ω ω' e => h ω ω' (h' ω ω' e)
  set shiftedX := shift2 X (fun ω => v' * V (some (.inr j)) ω) with hXs
  have hShiftedXEq : ∀ ω, shiftedX ω = X ω + ((v' * g₁ j (T₁ ω) : ℤ) : ZMod M) := by
    intro ω
    simp only [hXs, shift2, hg₁ j ω]
  have hShiftedTripleNondeg : Uniform2 fun ω => (shiftedX ω, T₀ ω, T₁ ω) := by
    let shiftEquiv : ZMod M × bound12 × indexType2 ≃ ZMod M × bound12 × indexType2 :=
      { toFun := fun y => (y.1 + ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        invFun := fun y => (y.1 - ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    have e : (fun ω => (shiftedX ω, T₀ ω, T₁ ω)) = fun ω => shiftEquiv (X ω, T₀ ω, T₁ ω) :=
      funext fun ω => by simp [shiftEquiv, hShiftedXEq ω]
    rw [e]
    exact nondegenerate_comp_equiv hNondegData shiftEquiv
  have hLocJoint : Loc (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := Loc.pair2 hE.1.1 hNondegData.1
  obtain ⟨R, hRNondeg, hRIndep⟩ :=
    AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) hLocJoint
  have hShiftedTripleDetermined : determinedBy (fun ω => (shiftedX ω, T₀ ω, T₁ ω)) (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, hX, h0, h1⟩ := h
    simp only [hShiftedXEq, hX, h0, h1]
  have hShiftedTripleIndepR : Indep (fun ω => (shiftedX ω, T₀ ω, T₁ ω)) R := Indep.mono hRIndep.symm hShiftedTripleDetermined (factors_through_self R)
  have hU : Uniform2 (pair2 (fun ω => (shiftedX ω, T₀ ω, T₁ ω)) R) := nondegenerate_pair_iff.2 ⟨hShiftedTripleNondeg, hRNondeg, hShiftedTripleIndepR⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : SampleDomain → ZMod (p ^ n), R₂ = fun ω => (R ω).1 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : SampleDomain → σ₀ → ZMod (p ^ n), R₀ = fun ω => (R ω).2.1 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : SampleDomain → σ₁ → ZMod (p ^ n), R₁ = fun ω => (R ω).2.2 := ⟨_, rfl⟩
  have hP : Uniform2 (pair2 (pair2 shiftedX R₂) (pair2 (pair2 T₀ R₀) (pair2 T₁ R₁))) := by
    let jointEquiv : (ZMod M × bound12 × indexType2) × (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) ≃
        (ZMod M × ZMod (p ^ n)) × (bound12 × (σ₀ → ZMod (p ^ n))) × (indexType2 × (σ₁ → ZMod (p ^ n))) :=
      { toFun := fun u => ((u.1.1, u.2.1), (u.1.2.1, u.2.2.1), (u.1.2.2, u.2.2.2))
        invFun := fun w => ((w.1.1, w.2.1.1, w.2.2.1), (w.1.2, w.2.1.2, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hR₂, hR₀, hR₁]
    exact nondegenerate_comp_equiv hU jointEquiv
  obtain ⟨hP₂, hNondegZeroOne, hi₂⟩ := nondegenerate_pair_iff.1 hP
  obtain ⟨hP₀, hP₁, hi₀₁⟩ := nondegenerate_pair_iff.1 hNondegZeroOne
  obtain ⟨hNondegTwoLeft, hNondegTwoRight, hIndepTwo⟩ := nondegenerate_pair_iff.1 hP₂
  obtain ⟨hNondegZeroLeft, hNondegZeroRight, hi₀'⟩ := nondegenerate_pair_iff.1 hP₀
  obtain ⟨hNondegOneLeft, hNondegOneRight, hIndepOne⟩ := nondegenerate_pair_iff.1 hP₁
  obtain ⟨E₀, hEZeroDef⟩ : ∃ E₀ : SampleDomain → σ₀ → ZMod (p ^ n), E₀ = fun ω a => E (some (.inl a)) ω := ⟨_, rfl⟩
  obtain ⟨E₁, hEOneDef⟩ : ∃ E₁ : SampleDomain → σ₁ → ZMod (p ^ n), E₁ = fun ω b => E (some (.inr b)) ω := ⟨_, rfl⟩
  obtain ⟨sumVar, hSumVarDef⟩ : ∃ sumVar : SampleDomain → ZMod (p ^ n),
      sumVar = fun ω => E none ω + (v' : ZMod (p ^ n)) * E (some (.inr j)) ω := ⟨_, rfl⟩
  obtain ⟨kappaZero, hKappaZeroDef⟩ : ∃ kappaZero : bound12 → σ₀ → ZMod (p ^ n), kappaZero = fun t a => ((g₀ a t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : indexType2 → σ₁ → ZMod (p ^ n), κ₁ = fun t b => ((g₁ b t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨approxMap, hApproxMapDef⟩ : ∃ approxMap : ZMod M → ZMod (p ^ n), approxMap = fun x => (((x.val : ℕ) : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  have hEZeroNondeg : Uniform2 E₀ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₀ → ZMod (p ^ n)) :=
      { toFun := fun e a => e (some (.inl a)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [hEZeroDef]
    exact hE.1.comp (uniform_fibers_surjective_add_hom f fun c => ⟨fun α => Option.elim α 0 (Sum.elim c 0), rfl⟩)
  have hEOneNondeg : Uniform2 E₁ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₁ → ZMod (p ^ n)) :=
      { toFun := fun e b => e (some (.inr b)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [hEOneDef]
    exact hE.1.comp (uniform_fibers_surjective_add_hom f fun c => ⟨fun α => Option.elim α 0 (Sum.elim 0 c), rfl⟩)
  have hSumNondeg : Uniform2 sumVar := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ ZMod (p ^ n) :=
      AddMonoidHom.mk' (fun e => e none + (v' : ZMod (p ^ n)) * e (some (.inr j)))
        (fun a b => by simp only [Pi.add_apply]; ring)
    rw [hSumVarDef]
    exact hE.1.comp (uniform_fibers_surjective_add_hom f fun c => ⟨fun α => Option.elim α c 0, by simp [f]⟩)

  have hEZeroMismatchBound : prob (fun ω => E₀ ω ≠ kappaZero (T₀ ω)) ≤ Fintype.card σ₀ * τ := by
    refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun ω h => ?_) (le_trans (measure_finset_exists_le_sum Finset.univ
      (fun a ω => E (some (.inl a)) ω ≠ project2 (p ^ n) (V (some (.inl a))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun a => by rw [hEZeroDef, hKappaZeroDef]; simp only [hc a (Finset.mem_univ a), project2, hg₀ a ω])
    · calc ∑ a ∈ Finset.univ, prob (fun ω => E (some (.inl a)) ω ≠ project2 (p ^ n) (V (some (.inl a))) ω)
          ≤ ∑ _a ∈ (Finset.univ : Finset σ₀), τ := Finset.sum_le_sum fun a _ => hE.2 _
        _ = Fintype.card σ₀ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ₁ : prob (fun ω => E₁ ω ≠ κ₁ (T₁ ω)) ≤ Fintype.card σ₁ * τ := by
    refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun ω h => ?_) (le_trans (measure_finset_exists_le_sum Finset.univ
      (fun b ω => E (some (.inr b)) ω ≠ project2 (p ^ n) (V (some (.inr b))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun b => by rw [hEOneDef, hκ₁]; simp only [hc b (Finset.mem_univ b), project2, hg₁ b ω])
    · calc ∑ b ∈ Finset.univ, prob (fun ω => E (some (.inr b)) ω ≠ project2 (p ^ n) (V (some (.inr b))) ω)
          ≤ ∑ _b ∈ (Finset.univ : Finset σ₁), τ := Finset.sum_le_sum fun b _ => hE.2 _
        _ = Fintype.card σ₁ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSumMismatchBound : prob (fun ω => sumVar ω ≠ approxMap (shiftedX ω)) ≤ 3 * τ := by
    refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono (B := fun ω => E none ω ≠ project2 (p ^ n) (V none) ω ∨
      (E (some (.inr j)) ω ≠ project2 (p ^ n) (V (some (.inr j))) ω ∨
        lift2 shiftedX ω ≠ lift2 X ω + v' * V (some (.inr j)) ω)) fun ω h => ?_) ?_
    · by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      apply h
      have hShiftedValCastEq : (((shiftedX ω).val : ℤ) : ZMod (p ^ n)) =
          ((lift2 X ω + v' * V (some (.inr j)) ω : ℤ) : ZMod (p ^ n)) := by
        rw [← h3]; rfl
      rw [hSumVarDef, hApproxMapDef]
      simp only
      rw [h1, h2, hShiftedValCastEq, hV]
      simp only [project2, lift2]
      push_cast
      ring
    · refine le_trans (hUnionBound _ _) (le_trans (add_le_add le_rfl (hUnionBound _ _)) ?_)
      have := hE.2 none
      have := hE.2 (some (.inr j))
      linarith
  obtain ⟨mapOne, Z₁, hu₁, hf₁, hb₁, hp₁⟩ := exists_nondegenerate_pair_recoding hNondegOneLeft hNondegOneRight hIndepOne κ₁ hEOneNondeg hτ₁
  obtain ⟨mapZero, Z₀, hMapZeroSpec, hf₀, hb₀, hp₀⟩ := exists_nondegenerate_pair_recoding hNondegZeroLeft hNondegZeroRight hi₀' kappaZero hEZeroNondeg hEZeroMismatchBound
  obtain ⟨mapTwo, Z₂, hMapTwoSpec, hPairTwoDetermined, hbL, hpL⟩ := exists_nondegenerate_pair_recoding hNondegTwoLeft hNondegTwoRight hIndepTwo approxMap hSumNondeg hSumMismatchBound
  obtain ⟨E'', hEUpdatedDef⟩ : ∃ E'' : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n), E'' = fun α => Option.elim α
      (fun ω => mapTwo ω - (v' : ZMod (p ^ n)) * mapOne ω j)
      (Sum.elim (fun a ω => mapZero ω a) (fun b ω => mapOne ω b)) := ⟨_, rfl⟩
  have hEUpdatedNone : ∀ ω, E'' none ω = mapTwo ω - (v' : ZMod (p ^ n)) * mapOne ω j := fun ω => by rw [hEUpdatedDef]; rfl
  have hEUpdatedLeft : ∀ a ω, E'' (some (.inl a)) ω = mapZero ω a := fun a ω => by rw [hEUpdatedDef]; rfl
  have hEUpdatedRight : ∀ b ω, E'' (some (.inr b)) ω = mapOne ω b := fun b ω => by rw [hEUpdatedDef]; rfl
  have hEUpdatedSum : ∀ ω, E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω = mapTwo ω := fun ω => by
    rw [hEUpdatedNone, hEUpdatedRight]; ring
  have hPairsZeroOneIndep : Indep (pair2 mapZero Z₀) (pair2 mapOne Z₁) := Indep.mono hi₀₁ hf₀ hf₁
  have hPairTwoIndep : Indep (pair2 mapTwo Z₂) (pair2 (pair2 mapZero Z₀) (pair2 mapOne Z₁)) := Indep.mono hi₂ hPairTwoDetermined (hPairDetermined hf₀ hf₁)
  refine ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR₂, hR₀, hR₁]; exact hRNondeg
  · rw [hR₂, hR₀, hR₁]; exact hRIndep.symm
  · let g : ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n)) →+ (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) :=
      AddMonoidHom.mk' (fun w α => Option.elim α (w.1 - (v' : ZMod (p ^ n)) * w.2.2 j) (Sum.elim w.2.1 w.2.2))
        (fun a b => by
          funext α
          rcases α with _ | s
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Option.elim]; ring
          · rcases s with a' | b' <;> rfl)
    have hg : Function.Surjective g := fun e => ⟨(e none + (v' : ZMod (p ^ n)) * e (some (.inr j)),
      fun a => e (some (.inl a)), fun b => e (some (.inr b))), by
        funext α
        rcases α with _ | s
        · simp [g]
        · rcases s with a' | b' <;> rfl⟩
    have hW : Uniform2 (pair2 mapTwo (pair2 mapZero mapOne)) :=
      nondegenerate_pair_iff.2 ⟨nondegenerate_fst_of_pair hMapTwoSpec, nondegenerate_pair_iff.2 ⟨nondegenerate_fst_of_pair hMapZeroSpec, nondegenerate_fst_of_pair hu₁,
        Indep.mono hPairsZeroOneIndep (fst_factors_through_pair mapZero Z₀) (fst_factors_through_pair mapOne Z₁)⟩,
        Indep.mono hPairTwoIndep (fst_factors_through_pair mapTwo Z₂) (hPairDetermined (fst_factors_through_pair mapZero Z₀) (fst_factors_through_pair mapOne Z₁))⟩
    have e : (fun ω α => E'' α ω) = ⇑g ∘ pair2 mapTwo (pair2 mapZero mapOne) := by
      funext ω α
      rcases α with _ | s
      · simp [g, hEUpdatedNone]
      · rcases s with a' | b'
        · simp [g, hEUpdatedLeft]
        · simp [g, hEUpdatedRight]
    rw [e]
    exact hW.comp (uniform_fibers_surjective_add_hom g hg)
  · simp only [hEUpdatedSum]
    simp only [hEUpdatedLeft, hEUpdatedRight]
    exact nondegenerate_pair_iff.2 ⟨hMapTwoSpec, nondegenerate_pair_iff.2 ⟨hMapZeroSpec, hu₁, hPairsZeroOneIndep⟩, hPairTwoIndep⟩

  · intro s α
    have hAgreementOfMatches : ∀ ω, sumVar ω = approxMap (shiftedX ω) → mapTwo ω = approxMap (shiftedX ω) → E₀ ω = kappaZero (T₀ ω) → mapZero ω = kappaZero (T₀ ω) →
        E₁ ω = κ₁ (T₁ ω) → mapOne ω = κ₁ (T₁ ω) → ∀ β, E'' β ω = E β ω := by
      intro ω h1 h2 h3 h4 h5 hMapOneMatch β
      rcases β with _ | a | b
      · rw [hEUpdatedNone, h2, ← h1, hMapOneMatch, ← h5, hSumVarDef, hEOneDef]
        ring
      · rw [hEUpdatedLeft, h4, ← h3, hEZeroDef]
      · rw [hEUpdatedRight, hMapOneMatch, ← h5, hEOneDef]
    have hEqOfAgreement : ∀ ω, (∀ β, E'' β ω = E β ω) → rowShear2 E none (some (.inr j)) s α ω =
        rowShear2 E'' none (some (.inr j)) s α ω := by
      intro ω h
      simp only [rowShear2, Function.update_apply]
      split_ifs <;> simp only [h]
    calc prob (fun ω => rowShear2 E none (some (.inr j)) s α ω ≠ rowShear2 E'' none (some (.inr j)) s α ω)
        ≤ prob (fun ω => sumVar ω ≠ approxMap (shiftedX ω) ∨ mapTwo ω ≠ approxMap (shiftedX ω) ∨ E₀ ω ≠ kappaZero (T₀ ω) ∨
            mapZero ω ≠ kappaZero (T₀ ω) ∨ E₁ ω ≠ κ₁ (T₁ ω) ∨ mapOne ω ≠ κ₁ (T₁ ω)) :=
          AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun ω h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (hEqOfAgreement ω (hAgreementOfMatches ω hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2))
      _ ≤ 3 * τ + (3 * τ + (Fintype.card σ₀ * τ + (Fintype.card σ₀ * τ +
            (Fintype.card σ₁ * τ + Fintype.card σ₁ * τ)))) := by
          refine le_trans (hUnionBound _ _) (add_le_add hSumMismatchBound (le_trans (hUnionBound _ _) (add_le_add hpL
            (le_trans (hUnionBound _ _) (add_le_add hEZeroMismatchBound (le_trans (hUnionBound _ _) (add_le_add hp₀
              (le_trans (hUnionBound _ _) (add_le_add hτ₁ hp₁)))))))))
      _ ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
          rw [Fintype.card_option, Fintype.card_sum]
          push_cast
          have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₀)) hTauNonneg
          have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₁)) hTauNonneg
          nlinarith
  · simp only [hEUpdatedRight]
    exact hf₁
  · simp only [hEUpdatedRight]
    exact hb₁
  · simp only [hEUpdatedSum, hEUpdatedLeft]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hPairTwoDetermined ω ω' (by simp only [pair2, h1, h2])
    have b := hf₀ ω ω' (by simp only [pair2, h3, h4])
    simp only [pair2, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩
  · simp only [hEUpdatedSum, hEUpdatedLeft]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hbL ω ω' (by simp only [pair2, h1, h2])
    have b := hb₀ ω ω' (by simp only [pair2, h3, h4])
    simp only [pair2, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩

end ZeroEstimates
