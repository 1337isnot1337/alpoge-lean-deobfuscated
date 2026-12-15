/- Reading edition
Combines independence, determinant and pair-gadget hypotheses to compare two pairs of
divisors attached to related subspaces.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem pair_gadget_comparison : ExchangeInvarianceReduction := by
  intro hO hIndependence hDet hPairGadget L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G A w w' M₁ M₂ N₁ N₂ h1 h2 h3 h4
  have := hx.closed
  obtain ⟨⟨o, hOrderEq⟩, ⟨o', hOrderBound⟩⟩ := hO 2
  obtain ⟨f1, hf1Ne, hf1Ker⟩ := Submodule.exists_le_ker_of_notMem h2.1
  obtain ⟨kerFunctional, hf0Ne, hALeKer⟩ := Submodule.exists_le_ker_of_notMem h1.1
  have hf1VanishA : ∀ a ∈ A, f1 a = 0 := fun a ha => hf1Ker (Submodule.mem_sup_left ha)
  have hf1W : f1 w = 0 := hf1Ker (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have hFunctionalVanish : ∀ a ∈ A, kerFunctional a = 0 := fun a ha => hALeKer ha
  let g1 : W →ₗ[K] K := (f1 w')⁻¹ • f1
  let correctedFunctional : W →ₗ[K] K := (kerFunctional w)⁻¹ • kerFunctional - ((kerFunctional w)⁻¹ * kerFunctional w') • g1
  have hg1 : ∀ v, g1 v = (f1 w')⁻¹ * f1 v := fun v => rfl
  have hg0 : ∀ v, correctedFunctional v = (kerFunctional w)⁻¹ * kerFunctional v - ((kerFunctional w)⁻¹ * kerFunctional w') * g1 v := fun v => rfl
  have hg1VanishA : ∀ a ∈ A, g1 a = 0 := fun a ha => by rw [hg1, hf1VanishA a ha, mul_zero]
  have hg0VanishA : ∀ a ∈ A, correctedFunctional a = 0 := fun a ha => by rw [hg0, hFunctionalVanish a ha, hg1VanishA a ha]; ring
  have hg1W : g1 w = 0 := by rw [hg1, hf1W, mul_zero]
  have hg1WPrime : g1 w' = 1 := by rw [hg1, inv_mul_cancel₀ hf1Ne]
  have hg0W : correctedFunctional w = 1 := by rw [hg0, hg1W, inv_mul_cancel₀ hf0Ne]; ring
  have hg0WPrime : correctedFunctional w' = 0 := by rw [hg0, hg1WPrime]; ring
  let π : W →ₗ[K] (Fin 2 → K) := LinearMap.pi ![correctedFunctional, g1]
  let e := Pi.basisFun K (Fin 2)
  have hProjVanish : ∀ a ∈ A, π a = 0 := fun a ha => by
    funext i; fin_cases i <;> simp [π, hg0VanishA a ha, hg1VanishA a ha]
  have hProjW : π w = e 0 := by funext i; fin_cases i <;> simp [π, e, hg0W, hg1W]
  have hPiWPrime : π w' = e 1 := by funext i; fin_cases i <;> simp [π, e, hg0WPrime, hg1WPrime]
  have hMapBot : A.map π = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨a, ha, h⟩ => h ▸ hProjVanish a ha
  have hMapSpanW2 : (A ⊔ K ∙ w).map π = K ∙ e 0 := by
    rw [Submodule.map_sup, hMapBot, bot_sup_eq, Submodule.map_span, Set.image_singleton, hProjW]
  have hMapSpanWPrime : (A ⊔ K ∙ w').map π = K ∙ e 1 := by
    rw [Submodule.map_sup, hMapBot, bot_sup_eq, Submodule.map_span, Set.image_singleton, hPiWPrime]
  set A' := A ⊔ K ∙ w ⊔ K ∙ w' with hA'
  have hASubset : A ≤ A' := le_sup_left.trans le_sup_left
  have hwMem7 : w ∈ A' := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have hwPrimeMem2 : w' ∈ A' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w')
  have hLeLeft : A ⊔ K ∙ w ≤ A' := le_sup_left
  have hLeRight : A ⊔ K ∙ w' ≤ A' := sup_le hASubset le_sup_right
  have hInfKerLe : A' ⊓ LinearMap.ker π ≤ A := by
    intro v hvMem
    have hProjZero := LinearMap.mem_ker.mp hvMem.2
    obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp hvMem.1
    obtain ⟨yComponent, hy0, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have e0 := congrFun hProjZero 0
    have e1 := congrFun hProjZero 1
    simp [π, hg0VanishA yComponent hy0, hg1VanishA yComponent hy0, hg0W, hg0WPrime, hg1W, hg1WPrime] at e0 e1
    subst e0 e1
    simpa using hy0
  have hk : ∀ A₁, A ≤ A₁ → A' ⊓ LinearMap.ker π ≤ A₁ := fun A₁ h => hInfKerLe.trans h
  obtain ⟨G', E, -, hIndepResult⟩ := hIndependence L Ω K t x ht hx W (Fin 2 → K) G A' π
  have s1 := (hIndepResult A w hwMem7 M₁ (hk A le_rfl) hASubset).mp h1
  have s2 := (hIndepResult _ w' hwPrimeMem2 M₂ (hk _ le_sup_left) hLeLeft).mp h2
  have hSplitOfH3 := (hIndepResult A w' hwPrimeMem2 N₁ (hk A le_rfl) hASubset).mp h3
  have hSplitOfH4 := (hIndepResult _ w hwMem7 N₂ (hk _ le_sup_left) hLeRight).mp h4
  rw [hMapBot, hProjW] at s1
  rw [hMapSpanW2, hPiWPrime] at s2
  rw [hMapBot, hPiWPrime] at hSplitOfH3
  rw [hMapSpanWPrime, hProjW] at hSplitOfH4
  have hPrecZeroEmpty : {j | varPrecedes o j (0 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [hOrderEq]
  have hPrecOneSingleton : {j | varPrecedes o j (1 : Fin 2)} = {0} := by ext j; fin_cases j <;> simp [hOrderEq]
  have hPrecOneEmpty : {j | varPrecedes o' j (1 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [hOrderBound]
  have hIndexSet2 : {j | varPrecedes o' j (0 : Fin 2)} = {1} := by ext j; fin_cases j <;> simp [hOrderBound]
  have hc : IsLeadingDivisorBasis L Ω o G' e ![M₁ + E, M₂ + E] := by
    intro i; fin_cases i
    · show IsLeadingDivisor L Ω G' (Submodule.span K (e '' {j | varPrecedes o j 0})) (e 0) (M₁ + E)
      rw [hPrecZeroEmpty, Set.image_empty, Submodule.span_empty]; exact s1
    · show IsLeadingDivisor L Ω G' (Submodule.span K (e '' {j | varPrecedes o j 1})) (e 1) (M₂ + E)
      rw [hPrecOneSingleton, Set.image_singleton]; exact s2
  have hc' : IsLeadingDivisorBasis L Ω o' G' e ![N₂ + E, N₁ + E] := by
    intro i; fin_cases i
    · show IsLeadingDivisor L Ω G' (Submodule.span K (e '' {j | varPrecedes o' j 0})) (e 0) (N₂ + E)
      rw [hIndexSet2, Set.image_singleton]; exact hSplitOfH4
    · show IsLeadingDivisor L Ω G' (Submodule.span K (e '' {j | varPrecedes o' j 1})) (e 1) (N₁ + E)
      rw [hPrecOneEmpty, Set.image_empty, Submodule.span_empty]; exact hSplitOfH3
  have hd := hDet L Ω K t x ht hx (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have hw1 := hPairGadget L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have hGadget := hPairGadget L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o' G' e _ hc' o _ hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd hw1 hGadget
  have hS : MutuallyComparable L Ω (M₁ + M₂) (N₁ + N₂) := fun V hV => by
    have h := hd V hV
    rw [show M₁ + E + (M₂ + E) = (M₁ + M₂) + (E + E) by abel,
      show N₂ + E + (N₁ + E) = (N₁ + N₂) + (E + E) by abel, divisorValue_add (M₁ + M₂), divisorValue_add (N₁ + N₂)] at h
    exact mul_right_cancel₀ (budget_ne_zero _ V) h
  refine ⟨hS, ?_⟩
  have hX : B (M₁ + M₂) E = B (N₁ + N₂) E := LinearlyEquivalent.both hB hS.toMvPolynomial3 LinearlyEquivalent.rfl
  simp only [map_add, LinearMap.add_apply] at hw1 hGadget hX
  rw [hB.symm E M₁, hB.symm E M₂, hB.symm E N₁, hB.symm E N₂] at hw1 hGadget
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
