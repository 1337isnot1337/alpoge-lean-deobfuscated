/- Reading edition
Uses dimension bounds to express a function as a quotient of polynomial sums in two field
generators with explicitly bounded exponents.
-/

import P.Vojta.D.DivisorWeightAndGenusBound

noncomputable section
namespace ArithmeticCore.Vojta.BoundedRationalRepresentation
open ValuedFunctionFields IntermediateField DivisorSpaces DivisorWeightGenus
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : FunctionFieldInputs)

omit [IsCurveFunctionField k K] in
theorem degree_add2 (A B : Divisor2 k K) : (A + B).indexWeight = A.indexWeight + B.indexWeight := by
  unfold Divisor2.indexWeight; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [IsCurveFunctionField k K] in
theorem finrank_le_of_submodule_le {S T : Submodule k K} [FiniteDimensional k T] (h : S ≤ T) :
    Module.finrank k S ≤ Module.finrank k T :=
  LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

include L

theorem exists_bounded_monomial_sum_ratio {x y : K} (hP : degreeAxiomsHold) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : functionDegree k y ≤ n) (f : K) (D : ℕ) (hD : functionDegree k f + (n + 1) ^ 2 ≤ D) :
    ∃ c c' : Fin (D + 1) × Fin (Module.finrank k⟮x⟯ K) → k,
      (∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≠ 0 ∧
      f = (∑ p, c p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
        ∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  set N := Module.finrank k⟮x⟯ K with hNSpec
  have hN1 : 0 < N := by omega
  let v : Fin (D + 1) × Fin N → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  by_cases hf : f = 0
  · refine ⟨0, fun p => if p = (0, ⟨0, hN1⟩) then 1 else 0, ?_, ?_⟩
    · simp
    · simp [hf]
  obtain ⟨divX, hDivXProp, hDivXDeg, hxE⟩ := (hPl.le x (functionDegree k x)).mp le_rfl
  obtain ⟨divY, hDivYProp, hDivYDeg, hyE⟩ := (hPl.le y (functionDegree k y)).mp le_rfl
  obtain ⟨remainderDivisor, auxDivisor, hEField, hfE⟩ := (hPl.le f (functionDegree k f)).mp le_rfl
  have hFirstWeightNonneg := index_weight_nonneg2 divX hDivXProp
  have hSecondWeightNonneg := index_weight_nonneg2 divY hDivYProp
  have hThirdWeightNonneg := index_weight_nonneg2 remainderDivisor auxDivisor
  let E : Divisor2 k K := (D : ℤ) • divX + ((N : ℤ) - 1) • divY + remainderDivisor
  have hWeightEq : E.indexWeight = (D : ℤ) * divX.indexWeight + ((N : ℤ) - 1) * divY.indexWeight + remainderDivisor.indexWeight := by
    simp only [E]; rw [degree_add2, index_weight_add_smul]
  have hDivisorEq : ∀ P, E P = (D : ℤ) * divX P + ((N : ℤ) - 1) * divY P + remainderDivisor P := by
    intro P; simp [E]
  have a3 : ∀ P, 0 ≤ remainderDivisor P := fun P => by simpa using Finsupp.le_def.mp auxDivisor P
  have mono : ∀ (p : Fin (D + 1) × Fin N) (P : Place5 k K),
      P.OrderAtLeast3 (-((D : ℤ) * divX P + ((N : ℤ) - 1) * divY P)) (v p) := by
    intro p P
    have hx := (L.spaceMono k K divX x).mp hxE P
    have hy' := (L.spaceMono k K divY y).mp hyE P
    have h1 := bounded_mul67 L (upper_tail_pow L hx p.1) (upper_tail_pow L hy' p.2)
    apply upper_tail_of_le3 L h1
    have a1 : 0 ≤ divX P := by simpa using Finsupp.le_def.mp hDivXProp P
    have a2 : 0 ≤ divY P := by simpa using Finsupp.le_def.mp hDivYProp P
    have hpLeD : ((p.1 : ℕ) : ℤ) ≤ D := by have := p.1.2; omega
    have hSndLe : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    nlinarith
  let V := Submodule.span k (Set.range v)
  have hVLe : V ≤ riemannRochSpace2 k E := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, L.spaceMono k K]
    intro P
    exact upper_tail_of_le3 L (mono p P) (by rw [hDivisorEq]; linarith [a3 P])
  let W := V.map (LinearMap.mulLeft k f)
  have hWLe : W ≤ riemannRochSpace2 k E := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, L.spaceMono k K]
    intro P
    have := bounded_mul67 L ((L.spaceMono k K remainderDivisor f).mp hfE P) (mono p P)
    exact upper_tail_of_le3 L this (by rw [hDivisorEq]; linarith)
  haveI := L.finiteDim k K E
  have hli : LinearIndependent k v := (linearIndependent_monomial_basis L hxc htop).comp
    (fun p : Fin (D + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  have hV : Module.finrank k V = (D + 1) * N := by
    rw [finrank_span_eq_card hli]; simp
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le hVLe
  have hW : Module.finrank k W = (D + 1) * N := by
    rw [← hV]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (mul_right_injective₀ hf) V)).symm
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le hWLe
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank k ↥(V ⊔ W) ≤ Module.finrank k (riemannRochSpace2 k E) :=
    finrank_le_of_submodule_le (sup_le hVLe hWLe)
  have hWeightNonneg : 0 ≤ E.indexWeight := by
    rw [hWeightEq]
    have : (0 : ℤ) ≤ (N : ℤ) - 1 := by omega
    positivity
  have hdim := L.weightPos k K E hWeightNonneg
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    rw [hWeightEq] at hdim
    have c1 : divX.indexWeight ≤ N := by omega
    have c2 : divY.indexWeight ≤ n := by omega
    have hNLe : (N : ℤ) ≤ n := by exact_mod_cast hN
    have hWeightSqLe : remainderDivisor.indexWeight + ((n : ℤ) + 1) ^ 2 ≤ D := by
      have : (functionDegree k f : ℤ) + ((n : ℤ) + 1) ^ 2 ≤ D := by exact_mod_cast hD
      linarith
    have hFinrankGe : (((D + 1) * N : ℕ) : ℤ) + ((D + 1) * N : ℕ) ≤ Module.finrank k (riemannRochSpace2 k E) := by
      have := hsup; omega
    push_cast at hFinrankGe
    nlinarith
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hwV, hwMap⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, hu, hfu⟩ := Submodule.mem_map.mp hwMap
  rw [LinearMap.mulLeft_apply] at hfu
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hfu; exact hw0 hfu.symm
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hwV
  refine ⟨c, c', ?_, ?_⟩
  · show ∑ p, c' p • v p ≠ 0
    rw [hc']; exact hu0
  · show f = (∑ p, c p • v p) / ∑ p, c' p • v p
    rw [hc, hc', ← hfu, mul_div_cancel_right₀ f hu0]

end ArithmeticCore.Vojta.BoundedRationalRepresentation
