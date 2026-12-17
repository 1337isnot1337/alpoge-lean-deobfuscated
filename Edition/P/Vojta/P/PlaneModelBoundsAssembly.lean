/- Reading edition
Proves the plane model bounds statement from two coordinate generators of a function
field and one nonzero relation between them of bounded total degree. No monic or
homogeneous form of the relation is assumed.
-/

import P.Vojta.D.DivisorWeightAndGenusBound

namespace ArithmeticCore.Vojta
open ValuedFunctionFields IntermediateField DivisorWeightGenus

theorem plane_model_bounds_holds : PlaneModelBoundsStatement := by
  intro L hP k K _ _ _ _ z G n htop hG hGDeg h0
  have hPl := hP k K
  have hz : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
  have hr : Set.range z = {z 0, z 1} := by
    ext a; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  have hAdjTop : adjoin k ({z 0, z 1} : Set K) = ⊤ := hr ▸ htop
  have hAdjTopSwap : adjoin k ({z 1, z 0} : Set K) = ⊤ := by rw [Set.pair_comm]; exact hAdjTop
  have hGZero : MvPolynomial.aeval ![z 0, z 1] G = 0 := by rw [← hz]; exact h0
  let G' := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G
  have hGSwapZero : MvPolynomial.aeval ![z 1, z 0] G' = 0 := by
    rw [MvPolynomial.aeval_rename]
    have e : (![z 1, z 0] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = z := by
      funext i; fin_cases i <;> simp
    rw [e]; exact h0
  have hG' : G' ≠ 0 := fun h => hG (MvPolynomial.rename_injective _ (Equiv.injective _)
    (by rw [show MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G = G' from rfl, h, map_zero]))
  have hGSwapDeg : G'.totalDegree ≤ n := (MvPolynomial.totalDegree_rename_le _ _).trans hGDeg
  have pb : ∀ x y : K, adjoin k ({x, y} : Set K) = ⊤ → ∀ H : MvPolynomial (Fin 2) k, H ≠ 0 →
      H.totalDegree ≤ n → MvPolynomial.aeval ![x, y] H = 0 → functionDegree k x ≤ n := by
    intro x y hxy H hH hd h
    by_cases hc : ∀ c : k, x ≠ algebraMap k K c
    · rw [(hPl.rank x hc).1]; exact finrank_le_of_bivariate_relation L hc hxy H hH n hd h
    · push_neg at hc
      obtain ⟨c, rfl⟩ := hc
      rw [hPl.const]; exact Nat.zero_le _
  have hex : ∃ j, ∀ c : k, z j ≠ algebraMap k K c := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x0, hx0, _⟩ := (inferInstance : IsCurveFunctionField k K).exists_transcendental5
    have hle : adjoin k (Set.range z) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hcon j
      rw [hc]; exact IntermediateField.algebraMap_mem _ c
    rw [htop] at hle
    have : x0 ∈ (⊥ : IntermediateField k K) :=
      hle (show x0 ∈ (⊤ : IntermediateField k K) from IntermediateField.mem_top)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp this
    exact hx0 (hc ▸ isAlgebraic_algebraMap c)
  refine ⟨fun j => ?_, ?_, hex⟩
  · fin_cases j
    · exact pb _ _ hAdjTop G hG hGDeg hGZero
    · exact pb _ _ hAdjTopSwap G' hG' hGSwapDeg hGSwapZero
  · obtain ⟨j, hj⟩ := hex
    fin_cases j
    · exact genus_le_sq_of_plane_model L hP hj hAdjTop n (finrank_le_of_bivariate_relation L hj hAdjTop G hG n hGDeg hGZero)
        (pb _ _ hAdjTopSwap G' hG' hGSwapDeg hGSwapZero)
    · exact genus_le_sq_of_plane_model L hP hj hAdjTopSwap n (finrank_le_of_bivariate_relation L hj hAdjTopSwap G' hG' n hGSwapDeg hGSwapZero)
        (pb _ _ hAdjTop G hG hGDeg hGZero)

end ArithmeticCore.Vojta
