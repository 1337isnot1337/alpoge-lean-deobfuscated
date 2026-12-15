/- Reading edition
Shows that an element of the extended function field killed by every derivation trivial on
the original field lies in its image, via linear combinations of a basis and constant
descent.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2

namespace DerivationDescentToBase

open IntermediateField
open scoped Classical

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] (i : k →+* k') (j : F →+* F')

theorem derivation_smul_of_map_eq_zero {d' : Derivation ℤ k' k'} {D : Derivation ℤ F' F'} (hD : ExtendsDerivation d' D)
    (hj : ∀ a, D (j a) = 0) (c : k') (a : F) : D (c • j a) = d' c • j a := by
  rw [Algebra.smul_def, Derivation.leibniz, hj, hD, smul_zero, zero_add, smul_eq_mul,
    Algebra.smul_def, mul_comm]

theorem derivation_linearCombination_eq {ι : Type} (v : ι → F) {d' : Derivation ℤ k' k'} {D : Derivation ℤ F' F'}
    (hD : ExtendsDerivation d' D) (hj : ∀ a, D (j a) = 0) (c : ι →₀ k') :
    D (Finsupp.linearCombination k' (j ∘ v) c) =
      Finsupp.linearCombination k' (j ∘ v) (Finsupp.mapRange d' (map_zero d') c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => derivation_smul_of_map_eq_zero j hD hj _ _

theorem mem_range_of_constant_derivations_vanish [CharZero k] [IsAlgClosed k] (hChartRed : ChartDerivationReduction) {c : k'}
    (hc : ∀ d' : Derivation ℤ k' k', (∀ x, d' (i x) = 0) → d' c = 0) : c ∈ Set.range i := by
  let _ := i.toAlgebra
  have halg : IsAlgebraic k c := ((hChartRed k k').2 c).2 hc
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible (k := k)
    (minpoly.irreducible halg.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one (A := k) (x := c) h1
  exact ⟨y, hy⟩

variable {i j}

theorem linearCombination_mem_range {ι : Type} (v : ι → F)
    (hc : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)) (c : ι →₀ k')
    (h : ∀ s, c s ∈ Set.range i) : Finsupp.linearCombination k' (j ∘ v) c ∈ Set.range j := by
  choose e he using h
  refine ⟨∑ s ∈ c.support, algebraMap k F (e s) * v s, ?_⟩
  rw [map_sum, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, hc, he, Algebra.smul_def]
  rfl

theorem adjoin_mem_linearCombination_range {ι : Type} (v : ι → F)
    (hSpanRange2 : ∀ a, j a ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v))) {x : F'}
    (hx : x ∈ Algebra.adjoin k' (Set.range j)) :
    x ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v)) := by
  have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin k' (Set.range j)) := hx
  rw [Algebra.adjoin_eq_span] at hx'
  refine Submodule.span_le.2 ?_ hx'
  intro y hy
  have hClosureLeRange : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j.toMonoidHom := by
    rw [Submonoid.closure_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  obtain ⟨a, rfl⟩ := hClosureLeRange hy
  exact hSpanRange2 a

theorem mem_range_of_derivations_vanish [CharZero k] [IsAlgClosed k] {ι : Type} (v : ι → F)
    (hChartRed : ChartDerivationReduction) (hc : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a))
    (hgen : adjoin k' (Set.range j) = ⊤) (hli : LinearIndependent k' (j ∘ v))
    (hSpanRange2 : ∀ a, j a ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v)))
    (hlift : ∀ d' : Derivation ℤ k' k', (∀ x, d' (i x) = 0) →
      ∃ D : Derivation ℤ F' F', ExtendsDerivation d' D ∧ ∀ a, D (j a) = 0)
    (f : F') (hf : ∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'), ExtendsDerivation d' D →
      (∀ a, D (j a) = 0) → D f = 0) : f ∈ Set.range j := by
  have hinj : Function.Injective (Finsupp.linearCombination k' (j ∘ v)) := hli
  have hconst : ∀ p : ι →₀ k', (∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'),
      ExtendsDerivation d' D → (∀ a, D (j a) = 0) → D (Finsupp.linearCombination k' (j ∘ v) p) = 0) →
      Finsupp.linearCombination k' (j ∘ v) p ∈ Set.range j := by
    intro p hp
    refine linearCombination_mem_range v hc p fun s => mem_range_of_constant_derivations_vanish i hChartRed fun d' hd' => ?_
    obtain ⟨D, hD, hDExtends⟩ := hlift d' hd'
    have h0 := hp d' D hD hDExtends
    rw [derivation_linearCombination_eq j v hD hDExtends] at h0
    have h1 := hinj (h0.trans (map_zero _).symm)
    simpa using DFunLike.congr_fun h1 s
  obtain ⟨r, hr, s, hs, hfx⟩ := mem_adjoin_iff_div.1 (hgen ▸ mem_top : f ∈ adjoin k' (Set.range j))
  by_cases hs0 : s = 0
  · exact ⟨0, by rw [hfx, hs0, div_zero, map_zero]⟩
  obtain ⟨q₀, hq₀⟩ := adjoin_mem_linearCombination_range v hSpanRange2 hs
  obtain ⟨p₀, hp₀⟩ := adjoin_mem_linearCombination_range v hSpanRange2 hr
  have hex : ∃ n, ∃ p q : ι →₀ k', Finsupp.linearCombination k' (j ∘ v) q ≠ 0 ∧
      f * Finsupp.linearCombination k' (j ∘ v) q = Finsupp.linearCombination k' (j ∘ v) p ∧
      q.support.card = n :=
    ⟨_, p₀, q₀, hq₀ ▸ hs0, by rw [hq₀, hp₀, hfx, div_mul_cancel₀ r hs0], rfl⟩
  obtain ⟨p, q, hPairSpec, hpq, hn⟩ := Nat.find_spec hex
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    exact hPairSpec (map_zero _)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, q s₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hQNeZero (Finsupp.ext h)
  have hu : (q s₀)⁻¹ ≠ 0 := inv_ne_zero hs₀
  have hLinearCombinationNeZero : Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q) ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero hu hPairSpec
  have hpq' : f * Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q) =
      Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • p) := by
    rw [map_smul, map_smul, mul_smul_comm, hpq]
  have hsupp : ((q s₀)⁻¹ • q).support = q.support := Finsupp.support_smul_eq hu
  have hNormalizedOne2 : ((q s₀)⁻¹ • q) s₀ = 1 := by
    rw [Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hs₀]
  have hDerivationComparison : ∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'), ExtendsDerivation d' D →
      (∀ a, D (j a) = 0) → D (Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q)) = 0 := by
    intro d' D hD hDExtends
    by_contra hNonzero
    have h1 := congrArg D hpq'
    rw [Derivation.leibniz, hf d' D hD hDExtends, smul_zero, add_zero, smul_eq_mul] at h1
    rw [derivation_linearCombination_eq j v hD hDExtends] at hNonzero h1
    rw [derivation_linearCombination_eq j v hD hDExtends] at h1
    have hlt : (Finsupp.mapRange d' (map_zero d') ((q s₀)⁻¹ • q)).support.card <
        Nat.find hex := by
      rw [← hn, ← hsupp]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset Finsupp.support_mapRange).2 ⟨s₀, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff, hNormalizedOne2]
        exact one_ne_zero
      · rw [Finsupp.mem_support_iff, not_not, Finsupp.mapRange_apply, hNormalizedOne2,
          Derivation.map_one_eq_zero]
    exact Nat.find_min hex hlt ⟨_, _, hNonzero, h1, rfl⟩
  obtain ⟨a, ha⟩ := hconst _ hDerivationComparison
  obtain ⟨a', ha'⟩ := hconst ((q s₀)⁻¹ • p) fun d' D hD hDExtends => by
    rw [← hpq', Derivation.leibniz, hf d' D hD hDExtends, hDerivationComparison d' D hD hDExtends, smul_zero, smul_zero,
      add_zero]
  refine ⟨a' / a, ?_⟩
  rw [map_div₀, ha, ha', ← hpq', mul_div_cancel_right₀ _ hLinearCombinationNeZero]

end DerivationDescentToBase

open DerivationDescentToBase in
theorem derivation_descent_step_holds : DerivationDescentStep := by
  unfold DerivationDescentStep DerivationDescent
  intro _ hChartRed hA k F k' F' _ _ _ hF _ _ _ _ i j hE f hf
  have := hF.isAlgClosed2
  have := hF.charZero3
  obtain ⟨-, -, -, hli, -, -, -, hExtensionAux⟩ := hA k F k' F' i j hE
  set b := Module.Basis.ofVectorSpace k F
  refine mem_range_of_derivations_vanish b hChartRed hE.comm hE.gen (hli _ _ b.linearIndependent) ?_ ?_ f hf
  · intro a
    rw [Finsupp.range_linearCombination]
    have h := b.linearCombination_repr a
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [← h, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Algebra.smul_def, map_mul, hE.comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro d' hd'
    obtain ⟨D, hD, hDExtends⟩ := hExtensionAux 0 0 d' (fun c => by simp) (fun c => by simp [hd'])
    exact ⟨D, hD, fun a => by simp [hDExtends]⟩

end ArithmeticCore.ValuedFunctionFields.curve2
