/- Reading edition
Uses the bracket identity and absence of nonzero exact combinations to decompose suitable
differentials over an algebraic extension generated from finitely many invariant elements.
-/

module
public import P.Consequences.C.ClosedLogFormsAndInvariantDerivations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.InvariantDifferentialDecomposition
open Module

variable {E L : Type} [Field E] [Field L] [Algebra E L] {g : ℕ} (w : Derivation E L L →ₗ[L] (Fin g → L))

theorem value_derivative_mem_range_swap (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u : Derivation E L L} (hs : ∃ s : Derivation E L L, (fun i => D (w u i)) = w s) :
    ∃ s : Derivation E L L, (fun i => u (w D i)) = w s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun i => ?_⟩
  have h1 := hC D u i
  have h2 : D (w u i) = w s i := congrFun hs i
  rw [map_sub, Pi.sub_apply, ← h1, ← h2]
  ring

theorem preserves_range_iff_value_derivatives (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D : Derivation E L L} :
    PreservesFormImage (⇑w) D ↔ ∀ t : Derivation E L L, ∃ s : Derivation E L L, (fun i => t (w D i)) = w s :=
  ⟨fun hD t => value_derivative_mem_range_swap w hC (hD t), fun hD u => value_derivative_mem_range_swap w hC (hD u)⟩

theorem preserves_range_of_value_derivative (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u s : Derivation E L L} (hD : PreservesFormImage (⇑w) D) (hu : PreservesFormImage (⇑w) u)
    (hs : (fun i => D (w u i)) = w s) : PreservesFormImage (⇑w) s := by
  rw [preserves_range_iff_value_derivatives w hC] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨coeffTwo2, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + coeffTwo2, funext fun i => ?_⟩
  have e1 : t (w u i) = w s1 i := congrFun h1 i
  have e2 : D (w s1 i) = w s2 i := congrFun h2 i
  have hCommutator : ⁅t, D⁆ (w u i) = w coeffTwo2 i := congrFun h3 i
  have hDs : D (w u i) = w s i := congrFun hs i
  rw [map_add, Pi.add_apply, ← hDs, ← e2, ← e1, ← hCommutator, Derivation.commutator_apply]
  ring

def rangePreservingDerivations : Submodule L (Derivation E L L) where
  carrier := {D | PreservesFormImage (⇑w) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun i => by simp [← congrFun hs i, ← congrFun hs' i]⟩
  zero_mem' u := ⟨0, funext fun i => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun i => by simp [← congrFun hs i]⟩

theorem range_preservers_of_no_exact_forms [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (hTrivial3 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0)
    (C : IntermediateField E L) (hN : ∀ D : Derivation E L L, PreservesFormImage (⇑w) D ↔ ∀ f ∈ C, D f = 0)
    (hConstants6 : ∀ f, (∀ D : Derivation E L L, PreservesFormImage (⇑w) D → D f = 0) → f ∈ C) :
    ImageSpannedOverBase (⇑w) (PreservesFormImage (⇑w)) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Submodule L (Fin g → L), W = (rangePreservingDerivations w).map w := ⟨_, rfl⟩
  have hMemW : ∀ x, x ∈ W ↔ ∃ D : Derivation E L L, PreservesFormImage (⇑w) D ∧ w D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E L L, PreservesFormImage (⇑w) D → ∀ x ∈ W, (fun i => D (x i)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (hMemW x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (hMemW _).2 ⟨s, preserves_range_of_value_derivative w hC hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, hSpanExpansion⟩ := FieldDerivations.exists_coordinate_basis W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    hConstants6 _ fun D hD => ExactFormsToStableDerivations.pivot_basis_constant_of_stable_range he hδ hSpanExpansion D (hstab D hD) s a
  have hVanish3 : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨coeffTwo, hTwoSpec⟩ := FieldDerivations.exists_derivation_extension (K := L) D'
    obtain ⟨digitSum, hDigitSum⟩ : ∃ f : Fin g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have hDerivDigit : ∀ a, D' (digitSum a) = -μ a := by
      intro a
      rw [hDigitSum, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have hSumZero : ∀ x ∈ W, ∑ a, algebraMap C L (digitSum a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (hSpanExpansion x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [hDigitSum, map_sub, map_sum, apply_ite (algebraMap C L), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : L, s0 = ∑ a, algebraMap C L (digitSum a) * w coeffTwo a := ⟨_, rfl⟩
    have key : ∀ v : Derivation C L L, v s0 = ∑ a, μ a • w (v.restrictScalars E) a := by
      intro v
      set inputCoord : Derivation E L L := v.restrictScalars E with hvBound
      have hInputZero : ∀ f ∈ C, inputCoord f = 0 := fun f hf => v.map_algebraMap ⟨f, hf⟩
      have hPreserves : PreservesFormImage (⇑w) inputCoord := (hN inputCoord).2 hInputZero
      have hBracket8 : PreservesFormImage (⇑w) ⁅inputCoord, coeffTwo⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, hInputZero f hf, map_zero, sub_zero]
        have : coeffTwo f = algebraMap C L (D' ⟨f, hf⟩) := hTwoSpec ⟨f, hf⟩
        rw [this]
        exact hInputZero _ (SetLike.coe_mem _)
      have hw1 := hSumZero _ ((hMemW _).2 ⟨inputCoord, hPreserves, rfl⟩)
      have hApplied := hSumZero _ ((hMemW _).2 ⟨_, hBracket8, rfl⟩)
      have hValueEq : ∀ a, v (algebraMap C L (digitSum a) * w coeffTwo a) =
          coeffTwo (algebraMap C L (digitSum a) * w inputCoord a) + μ a • w inputCoord a +
            algebraMap C L (digitSum a) * w ⁅inputCoord, coeffTwo⁆ a := by
        intro a
        have hc : v (w coeffTwo a) - coeffTwo (w inputCoord a) = w ⁅inputCoord, coeffTwo⁆ a := hC inputCoord coeffTwo a
        have hl : coeffTwo (algebraMap C L (digitSum a)) = -algebraMap C L (μ a) := by rw [hTwoSpec, hDerivDigit, map_neg]
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => hValueEq a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, hApplied, map_zero, zero_add, add_zero]
    have h0 := hTrivial3 C s0 μ key
    obtain ⟨D, hD, hDEq⟩ := (hMemW _).1 (he t)
    obtain ⟨v, hv⟩ := FieldDerivations.exists_derivation_over_of_vanishes (C := C) D (fun f => (hN D).1 hD _ f.2)
    have hRestrict : v.restrictScalars E = D := Derivation.ext fun x => hv x
    have h1 := h0 v
    rw [key, hRestrict] at h1
    have hsum : ∑ a, μ a • w D a = algebraMap C L (D' ⟨e t j, heC t j⟩) := by
      have hwD : ∀ a, w D a = e t a := fun a => congrFun hDEq a
      simp only [hwD, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C L).injective (h1.trans (map_zero _).symm)
  choose e' hwD using fun s a => ExactFormsToStableDerivations.exists_algebra_map_eq_of_is_algebraic (C := C)
    (FieldDerivations.isAlgebraic_of_derivations_zero (K := C) fun D' => hVanish3 D' s a)
  have hee : ∀ s, (fun a => algebraMap E L (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C L, hwD]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := hSpanExpansion _ ((hMemW _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span L (Set.range fun j a => algebraMap E L (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E L (e' s a)) ∈ (W : Set (Fin g → L))
      rw [hee s]
      exact he s
    exact (hMemW t).1 (hle ht)

theorem exists_invariant_differential_decomp [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (hTrivial3 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0) :
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin g → E, (∀ v : Fin g → E, (∃ D, w D = fun i => algebraMap E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L), (∀ j, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (t j) ∧
          IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j) := by
  classical
  obtain ⟨m, e, σ, he, hδ, hSpanExpansion⟩ := FieldDerivations.exists_coordinate_basis (LinearMap.range w)
  set Y : Finset L := Finset.univ.image fun p : Fin m × Fin g => e p.1 p.2
  have hMemY : ∀ s a, e s a ∈ Y := fun s a => Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩
  refine ⟨Y, ?_, ?_⟩
  · intro τ hτ y hy
    obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨D, hD⟩ := he s
    obtain ⟨D', hD'⟩ := hτ D
    have hmem : (fun i => τ (e s i)) ∈ LinearMap.range w := ⟨D', by rw [← hD', hD]⟩
    have h := congrFun (hSpanExpansion _ hmem) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, apply_ite τ, map_one, map_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h
  · intro μ hμ
    have hst : ∀ D : Derivation E L L, PreservesFormImage (⇑w) D ↔ ∀ s a, D (e s a) = 0 := by
      intro D
      constructor
      · intro hD
        refine ExactFormsToStableDerivations.pivot_basis_constant_of_stable_range he hδ hSpanExpansion D ?_
        rintro x ⟨u, rfl⟩
        obtain ⟨s, hs⟩ := hD u
        exact ⟨s, hs.symm⟩
      · intro hD u
        obtain ⟨s, hs⟩ := ExactFormsToStableDerivations.derivative_mem_of_basis_constant he hSpanExpansion D hD (LinearMap.mem_range_self _ u)
        exact ⟨s, hs.symm⟩
    set F := IntermediateField.adjoin E (Y : Set L)
    haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
    have hMemF : ∀ s a, e s a ∈ F := fun s a => IntermediateField.subset_adjoin E _ (hMemY s a)
    have hPreservesIff : ∀ D : Derivation E L L, PreservesFormImage (⇑w) D ↔ ∀ y ∈ Y, D y = 0 := by
      intro D
      rw [hst]
      constructor
      · intro hD y hy
        obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
        exact hD s a
      · intro hD s a
        exact hD _ (hMemY s a)
    let C : IntermediateField E L := (algebraicClosure F L).restrictScalars E
    have hN : ∀ D : Derivation E L L, PreservesFormImage (⇑w) D ↔ ∀ f ∈ C, D f = 0 := by
      intro D
      rw [hPreservesIff]
      constructor
      · intro hD f hf
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
        exact FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := (Y : Set L)) hD hf
      · intro hD y hy
        apply hD
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin E _ hy⟩ : F)
    have hConstants6 : ∀ f, (∀ D : Derivation E L L, PreservesFormImage (⇑w) D → D f = 0) → f ∈ C := by
      intro f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      refine FieldDerivations.isAlgebraic_of_derivations_zero fun D => ?_
      refine hf (D.restrictScalars E) ((hPreservesIff _).2 fun y hy => ?_)
      exact D.map_algebraMap ⟨y, IntermediateField.subset_adjoin E _ hy⟩
    obtain ⟨m', c, hc⟩ := range_preservers_of_no_exact_forms w hC hTrivial3 C hN hConstants6
    let φ : (Fin g → L) →ₗ[L] L := ∑ i, algebraMap E L (μ i) • LinearMap.proj i
    have hφ : ∀ x, φ x = ∑ i, μ i • x i := fun x => by
      simp [φ, Algebra.smul_def]
    have hSumVanish : ∀ D, PreservesFormImage (⇑w) D → ∑ i, μ i • w D i = 0 := by
      intro D hD
      have hle : Submodule.span L (Set.range fun j a => algebraMap E L (c j a)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        obtain ⟨coeffCoord, -, hCoeffSpec⟩ := (hc _).2 (Submodule.subset_span ⟨j, rfl⟩)
        have h := hμ (c j) ⟨coeffCoord, hCoeffSpec⟩
        change φ _ = 0
        rw [hφ]
        simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
      have h := hle ((hc (w D)).1 ⟨D, hD, rfl⟩)
      rw [LinearMap.mem_ker, hφ] at h
      exact h
    obtain ⟨N, y, hy⟩ : ∃ (N : ℕ) (y : Fin N → F), IsTranscendenceBasis E y := by
      have hgen : IntermediateField.adjoin E
          (Set.range fun p : (Y : Set L) => (⟨p, IntermediateField.subset_adjoin E _ p.2⟩ : F)) = ⊤ := by
        apply F.lift_injective
        rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
        refine congrArg (IntermediateField.adjoin E) ?_
        ext x
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
          exact p.2
        · intro hx
          exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      exact FieldDerivations.exists_finite_transcendence_basis (C := F) (K := F) hgen
    obtain ⟨b, hb⟩ := FieldDerivations.exists_dual_derivation_basis2 (K := L) hy
    choose u hu using fun j => FieldDerivations.exists_derivation_extension4 (K := L) (b j)
    have huy : ∀ j k, u j (y k : L) = if j = k then 1 else 0 := fun j k => by
      rw [← hb j k, ← hu j]
      rfl
    have hPreservesForm : ∀ D : Derivation E L L, (∀ k, D (y k : L) = 0) → PreservesFormImage (⇑w) D := by
      intro D hD
      rw [hst]
      intro s a
      have h := FieldDerivations.derivation_zero_of_algebraic_adjoin (D.compAlgebraMap F) (S := Set.range y)
        (x := ⟨e s a, hMemF s a⟩) (by rintro _ ⟨k, rfl⟩; exact hD k) (hy.isAlgebraic_field.isAlgebraic _)
      simpa [Derivation.compAlgebraMap_apply] using h
    refine ⟨N, fun j => ∑ i, μ i • w (u j) i, fun j => (y j : L), fun j => ⟨?_, ?_⟩, fun D => ?_⟩
    · refine FieldDerivations.isAlgebraic_of_derivations_zero (E := F) fun D => ?_
      set restrictedDeriv : Derivation E L L := D.restrictScalars E
      have hVanish : ∀ k, restrictedDeriv (y k : L) = 0 := fun k => D.map_algebraMap (y k)
      have hBracket8 : PreservesFormImage (⇑w) ⁅restrictedDeriv, u j⁆ := hPreservesForm _ fun k => by
        rw [Derivation.commutator_apply, huy, hVanish, map_zero, sub_zero]
        split_ifs <;> simp
      have h1 := hSumVanish restrictedDeriv (hPreservesForm restrictedDeriv hVanish)
      have h2 := hSumVanish _ hBracket8
      show restrictedDeriv (∑ i, μ i • w (u j) i) = 0
      have h4 : ∀ i, restrictedDeriv (μ i • w (u j) i) = μ i • (u j (w restrictedDeriv i)) + μ i • w ⁅restrictedDeriv, u j⁆ i := fun i => by
        rw [Derivation.map_smul, ← smul_add]
        congr 1
        rw [← hC restrictedDeriv (u j) i]
        ring
      rw [map_sum, Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, h2, add_zero]
      have h3 : ∑ i, μ i • u j (w restrictedDeriv i) = u j (∑ i, μ i • w restrictedDeriv i) := by
        rw [map_sum]
        simp only [Derivation.map_smul]
      rw [h3, h1, map_zero]
    · exact isAlgebraic_algebraMap (y j)
    · set D' : Derivation E L L := D - ∑ j, D (y j : L) • u j with hD'
      have hDerivYZero : ∀ k, D' (y k : L) = 0 := fun k => by
        simp [hD', huy]
      have h := hSumVanish D' (hPreservesForm D' hDerivYZero)
      have hw : w D' = w D - ∑ j, D (y j : L) • w (u j) := by
        rw [hD', map_sub, map_sum]
        simp only [map_smul]
      rw [hw] at h
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_sub,
        Finset.sum_sub_distrib] at h
      rw [sub_eq_zero] at h
      rw [h]
      simp only [Finset.smul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring

end ArithmeticResults.LogCotangent2.InvariantDifferentialDecomposition
