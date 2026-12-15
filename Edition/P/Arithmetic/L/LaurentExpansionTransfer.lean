/- Reading edition
Shows order bounds and Laurent coefficients are preserved by embeddings matching orders at
places, and combines imported hypotheses to transfer expansion data through base change.
-/

import P.Arithmetic.L.LaurentExpansionAtPlacePart2

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.LaurentExpansion2

open ArithmeticCore.ValuedFunctionFields

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F']

omit [IsCurveFunctionField k F] in
theorem order_bound_iff_of_preserving (j : F →+* F') (P : Place5 k F) (P' : Place5 k' F')
    (hP : ∀ f, P'.order3 (j f) = P.order3 f) (n : ℤ) (f : F) : P'.OrderAtLeast3 n (j f) ↔ P.OrderAtLeast3 n f := by
  unfold Place5.OrderAtLeast3
  rw [hP, map_eq_zero_iff j j.injective]

theorem expansion_coeff_map [IsCurveFunctionField k' F'] (hL : FunctionFieldInputs) (i : k →+* k') (j : F →+* F')
    (hc : ∀ c, j (algebraMap k F c) = algebraMap k' F' (i c)) (P : Place5 k F) (P' : Place5 k' F')
    (hP : ∀ f, P'.order3 (j f) = P.order3 f) {z : F} (hz : P.order3 z = 1) (f : F) (l : ℤ) :
    P'.laurentCoeff (j z) l (j f) = i (P.laurentCoeff z l f) := by
  by_cases hl : l < P.order3 f
  · have hl' : l < P'.order3 (j f) := by rwa [hP]
    simp [Place5.laurentCoeff, hl, hl']
  have hz' : P'.order3 (j z) = 1 := by rw [hP, hz]
  have he := congrArg j (laurent_expansion_eq P hz f ((l - P.order3 f).toNat + 1))
  simp only [map_add, map_sum, map_mul, map_zpow₀, hc] at he
  have hg := (order_bound_iff_of_preserving j P P' hP 0 _).mpr (regular_expansion_remainder hL P hz f ((l - P.order3 f).toNat + 1))
  exact (hL.latticeSpec k' F' P' (j z) (j f) _ (P.order3 f) _ (fun l => i (P.laurentCoeff z l f)) hz' hg
    (by omega) he).2 l (by simp only [Finset.mem_Ico]; omega)

end Ext

theorem expansion_transfer_holds (hL : FunctionFieldInputs) (hA : ScalarExtensionBasics) (hB : FrameExtensionExists) : FlatnessPairingTransport := by
  intro k F k' F' _ _ _ _ _ _ _ _ i j hE d a d' a' hl hl' hc
  obtain ⟨hAdm, -, -, -, hPointCases, hex, -, -⟩ := hA k F k' F' i j hE
  have hgen : ∀ P' : Place5 k' F', (∀ f, P'.OrderAtLeast3 0 (j f)) → ∀ z, P'.order3 z = 1 → P'.OrderAtLeast3 0 (a' z) := by
    intro P' hP' z hz
    refine regular_derivative_of_uniformizer hL P' d' a' hl' (Algebra.adjoin k' (Set.range j)).toSubring ?_ ?_ ?_ hz
    · intro f hf
      refine Algebra.adjoin_induction (p := fun x _ => a' x ∈ Algebra.adjoin k' (Set.range j))
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        rw [hc]
        exact Algebra.subset_adjoin ⟨a g, rfl⟩
      · intro c
        rw [hl' c]
        exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro x y hx hy hx' hy'
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx hy') (mul_mem hy hx')
    · intro f hf
      refine (hL.hMemIff k' F' P' f).mp ?_
      refine Algebra.adjoin_induction (p := fun x _ => x ∈ P'.R) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        exact (hL.hMemIff k' F' P' _).mpr (hP' g)
      · exact P'.algebraMapMem
      · intro x y _ _ hx hy
        exact add_mem hx hy
      · intro x y _ _ hx hy
        exact mul_mem hx hy
    · intro y
      have hy : y ∈ IntermediateField.adjoin k' (Set.range j) := by rw [hE.gen]; trivial
      exact IntermediateField.mem_adjoin_iff_div.mp hy
  refine ⟨⟨fun hF P' => ?_, fun hF' P => ?_⟩, ?_⟩
  · rcases hPointCases P' with ⟨P, hP⟩ | hg
    · have hz := P.order_uniformizer hL.valNeZero
      have hz' : P'.order3 (j P.uniformizer5) = 1 := by rw [hP, hz]
      have h1 : P'.OrderAtLeast3 0 (a' (j P.uniformizer5)) := by
        rw [hc]
        exact (order_bound_iff_of_preserving j P P' hP 0 _).mpr (hF P)
      exact regular_deriv_of_change_uniformizer hL P' d' a' hl' hz' (P'.order_uniformizer hL.valNeZero) h1
    · exact hgen P' hg _ (P'.order_uniformizer hL.valNeZero)
  · obtain ⟨P', hP', -⟩ := hex P
    have hz' : P'.order3 (j P.uniformizer5) = 1 := by rw [hP', P.order_uniformizer hL.valNeZero]
    have h1 := regular_deriv_of_change_uniformizer hL P' d' a' hl' (P'.order_uniformizer hL.valNeZero) hz' (hF' P')
    rw [hc] at h1
    exact (order_bound_iff_of_preserving j P P' hP' 0 _).mp h1
  intro X X' hx q hq
  obtain ⟨X'', hx'', hXD, hR''⟩ := hB k F k' F' i j hE X
  have hXEq : X' = X'' := by
    have hD := hL.valInv k' F' X''.D X'.D X''.x X''.hD
    rw [hx'', ← hx, X'.hD, one_smul] at hD
    have hxx : X'.x = X''.x := by rw [hx, hx'']
    cases X'
    cases X''
    simp only [Frame.mk.injEq]
    exact ⟨hxx, hD⟩
  subst hXEq
  have hq' : j q ∈ X'.R 2 0 := by
    rw [hR'' 2]
    exact Submodule.subset_span ⟨q, hq, rfl⟩
  let φ : Place5 k F → Place5 k' F' := fun P => (hex P).exists.choose
  have hφ : ∀ P f, (φ P).order3 (j f) = P.order3 f := fun P => (hex P).exists.choose_spec
  have hinj : Function.Injective φ := by
    intro P Q h
    have hPQ : ∀ f, P.order3 f = Q.order3 f := fun f => by rw [← hφ P f, ← hφ Q f, h]
    apply Place5.ext_of_valuation_subring_eq
    ext f
    rw [hL.hMemIff k F P f, hL.hMemIff k F Q f]
    unfold Place5.OrderAtLeast3
    rw [hPQ]
  have hsub : ∀ P' ∈ Function.support
      (fun P' : Place5 k' F' => X'.residue4 P' (j q * a' P'.uniformizer5 / X'.D P'.uniformizer5)),
      P' ∈ Set.range φ := by
    intro P' hPMem
    rcases hPointCases P' with ⟨P, hP⟩ | hg
    · exact ⟨P, (hex P).unique (hφ P) hP⟩
    · exact absurd (residue_eq_zero_of_regular_derivation hL X' a' hq' P' (P'.order_uniformizer hL.valNeZero)
        (hgen P' hg _ (P'.order_uniformizer hL.valNeZero))) hPMem
  have hFormula : ∀ P : Place5 k F, X'.residue4 (φ P) (j q * a' (φ P).uniformizer5 / X'.D (φ P).uniformizer5) =
      i (X.residue4 P (q * a P.uniformizer5 / X.D P.uniformizer5)) := by
    intro P
    have hz := P.order_uniformizer hL.valNeZero
    have hw : (φ P).order3 (j P.uniformizer5) = 1 := by rw [hφ, hz]
    have hz' := (φ P).order_uniformizer hL.valNeZero
    rw [residue_indep_of_uniformizer hL X' d' a' hl' hq' (φ P) hz' hw]
    unfold Frame.residue4
    rw [hL.latticeDual k' F' X' (φ P) _ _ _ hz' hw, hc, hXD, ← map_mul, ← map_div₀, ← map_div₀]
    exact expansion_coeff_map hL i j hE.comm P (φ P) (hφ P) hz _ _
  unfold derivationResidueSum
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range φ)
    (fun P' hP' => ⟨fun _ => hsub P' hP', fun _ => trivial⟩), finsum_mem_range hinj,
    finsum_congr hFormula]
  exact (i.toAddMonoidHom.map_finsum_of_injective i.injective _).symm

end ArithmeticCore.ValuedFunctionFields.curve2.LaurentExpansion2

namespace ArithmeticCore.ValuedFunctionFields.curve2

theorem expansion_transfer_fact : FlatnessTransportStep := fun hL hA hB => LaurentExpansion2.expansion_transfer_holds hL hA hB

end ArithmeticCore.ValuedFunctionFields.curve2
