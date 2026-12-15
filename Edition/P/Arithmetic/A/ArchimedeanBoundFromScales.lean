/- Reading edition
Proves the archimedean statement from scale estimates, using the rank bound dim W ≤ dim(W
∩ ker f) + dim T whenever f maps W into T, and deducing genus at least two.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

private theorem finrank_le_inf_ker_add_of_map_le {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (W : Submodule k M) [FiniteDimensional k W] (f : M →ₗ[k] N) (T : Submodule k N)
    [FiniteDimensional k T] (h : W.map f ≤ T) :
    finrank k W ≤ finrank k ↥(W ⊓ LinearMap.ker f) + finrank k T := by
  have h1 := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : finrank k ↥(W ⊓ LinearMap.ker f) = finrank k ↥((LinearMap.ker f).comap W.subtype) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  have h3 := Submodule.finrank_mono h
  omega

theorem exists_nonzero_jet_tensor_of_inputs : NonzeroJetTensorOfInputs := by
  intro cl hI hAux k F _ _ _ _ X j E hj hE
  have hg : 2 ≤ genus2 k F := by nlinarith [hj, Nat.zero_le (j ^ 2)]
  have hTwoLe : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
  have : FiniteDimensional k (riemannRochSpace2 k E) := cl.finiteDim k F E
  have hLE := cl.weightData k F E (by omega)
  obtain ⟨hBox, hBoxBound⟩ := (hI k F F (riemannRochSpace2 k E)).2 (riemannRochSpace2 k E)
  have : FiniteDimensional k (box (riemannRochSpace2 k E) (riemannRochSpace2 k E)) := hBoxBound inferInstance inferInstance
  have hT : ∀ m : ℕ, (finrank k (riemannRochSpace2 k (E + E + (m : ℤ) • X.K)) : ℤ) =
      7 * (genus2 k F : ℤ) - 7 + m * (2 * genus2 k F - 2) := by
    intro m
    have hd : (E + E + (m : ℤ) • X.K).indexWeight = 8 * (genus2 k F : ℤ) - 8 + m * (2 * genus2 k F - 2) := by
      rw [degree_add3, degree_add3, degree_zsmul2, cl.degreeAdd k F X, hE]
      ring
    rw [cl.weightData k F _ (by
      rw [hd]
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℤ) ≤ m) (by linarith : (0 : ℤ) ≤ 2 * genus2 k F - 2)]), hd]
    ring
  have key : ∀ m : ℕ, ((genus2 k F : ℤ) - 1) * (9 * genus2 k F - 9 - (m : ℤ) ^ 2 - 6 * m) ≤
      finrank k ↥(box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D m) := by
    intro m
    induction m with
    | zero =>
      rw [jet_filtration_zero, inf_top_eq, hBox]
      push_cast
      rw [hLE, hE]
      exact le_of_eq (by ring)
    | succ m ih =>
      have hsucc : box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D (m + 1) =
          (box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D m) ⊓ LinearMap.ker (jetMap X.D m) := by
        rw [vanishing_set_succ, inf_assoc]
      have hMapLe : (box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D m).map (jetMap X.D m) ≤ riemannRochSpace2 k (E + E + (m : ℤ) • X.K) := by
        rintro _ ⟨s, hs, rfl⟩
        exact (hAux k F X m s hs.2).2 E E hs.1
      have : FiniteDimensional k (riemannRochSpace2 k (E + E + (m : ℤ) • X.K)) := cl.finiteDim k F _
      have hst := finrank_le_inf_ker_add_of_map_le (box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D m) (jetMap X.D m) _ hMapLe
      rw [← hsucc] at hst
      have hst' : (finrank k ↥(box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D m) : ℤ) ≤
          finrank k ↥(box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D (m + 1)) + finrank k (riemannRochSpace2 k (E + E + (m : ℤ) • X.K)) := by
        exact_mod_cast hst
      have hTm := hT m
      have e : ((genus2 k F : ℤ) - 1) * (9 * genus2 k F - 9 - ((m : ℤ) + 1) ^ 2 - 6 * ((m : ℤ) + 1)) =
          ((genus2 k F : ℤ) - 1) * (9 * genus2 k F - 9 - (m : ℤ) ^ 2 - 6 * m) -
            (7 * (genus2 k F : ℤ) - 7 + m * (2 * genus2 k F - 2)) := by ring
      push_cast
      linarith
  have hpos := key j
  have hj' : (j : ℤ) ^ 2 + 6 * j + 9 < 9 * genus2 k F := by exact_mod_cast hj
  have h1 : (0 : ℤ) < ((genus2 k F : ℤ) - 1) * (9 * genus2 k F - 9 - (j : ℤ) ^ 2 - 6 * j) :=
    mul_pos (by linarith) (by linarith)
  have hlt : 0 < finrank k ↥(box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D j) := by exact_mod_cast h1.trans_le hpos
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := box (riemannRochSpace2 k E) (riemannRochSpace2 k E) ⊓ jetFiltration X.D j) (fun h => by
    rw [h, finrank_bot] at hlt
    exact lt_irrefl 0 hlt)
  exact ⟨s, hs, hs0⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
