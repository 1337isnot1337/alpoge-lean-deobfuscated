/- Reading edition
Rank formulas for linear maps restricted to subspaces, compatibility of projections with
products and powers of subspaces of F × F′, and finiteness and monotonicity of grid edge
subspaces.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

namespace ArithmeticCore.ValuedFunctionFields.Pair.PairSubspaces

open Module

section Rank
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem finrank_map_add_finrank_ker_inf (f : V →ₗ[k] V') (S : Submodule k V) [FiniteDimensional k S] :
    finrank k (S.map f) + finrank k (LinearMap.ker f ⊓ S : Submodule k V) = finrank k S := by
  have h1 := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h1
  have h2 : (LinearMap.ker (f.domRestrict S)).map S.subtype = LinearMap.ker f ⊓ S := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h1

theorem finrank_map_add_le (f : V →ₗ[k] V') {T W : Submodule k V} [FiniteDimensional k W]
    (h : T ≤ W) :
    finrank k (W.map f) + finrank k T ≤ finrank k W + finrank k (T.map f) := by
  have : FiniteDimensional k T := Submodule.finiteDimensional_of_le h
  have hW := finrank_map_add_finrank_ker_inf f W
  have hT := finrank_map_add_finrank_ker_inf f T
  have : FiniteDimensional k (LinearMap.ker f ⊓ W : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hm := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) h)
  omega

end Rank

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem map_fst_pow (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.fst k F F') = V.map (LinearMap.fst k F F') ^ n :=
  Submodule.map_pow V (AlgHom.fst k F F') n

theorem map_snd_pow (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.snd k F F') = V.map (LinearMap.snd k F F') ^ n :=
  Submodule.map_pow V (AlgHom.snd k F F') n

theorem map_fst_mul (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.fst k F F') =
      V.map (LinearMap.fst k F F') * W.map (LinearMap.fst k F F') :=
  Submodule.map_mul V W (AlgHom.fst k F F')

theorem map_snd_mul (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.snd k F F') =
      V.map (LinearMap.snd k F F') * W.map (LinearMap.snd k F F') :=
  Submodule.map_mul V W (AlgHom.snd k F F')

theorem gridEdge_mono {X : Frame k F} {X' : Frame k F'} {g : ℕ} {U V : Submodule k (F × F')}
    (hIndexJ : AdmissibleFramePair X X' g U) (h : V ≤ U) : AdmissibleFramePair X X' g V :=
  ⟨hIndexJ.genus2, hIndexJ.notIsomorphic, h.trans hIndexJ.le, fun u hu => hIndexJ.inj u (h hu)⟩

theorem finiteDimensional_of_gridEdge [IsCurveFunctionField k F] (hL : FunctionFieldInputs) {X : Frame k F} {X' : Frame k F'} {g : ℕ}
    {U : Submodule k (F × F')} (hIndexJ : AdmissibleFramePair X X' g U) : FiniteDimensional k U := by
  have : FiniteDimensional k (X.R 2 0) := hL.finiteDim k F _
  let f : U →ₗ[k] X.R 2 0 := ((LinearMap.fst k F F').domRestrict U).codRestrict (X.R 2 0)
    fun u => (hIndexJ.le u.2).1
  refine Module.Finite.of_injective f ?_
  intro u v huv
  have h1 : (u : F × F').1 = (v : F × F').1 := congrArg Subtype.val huv
  have h2 := hIndexJ.inj ((u : F × F') - v) (U.sub_mem u.2 v.2) (Or.inl (by simp [h1]))
  exact Subtype.ext (sub_eq_zero.mp h2)

theorem exists_reduction_to_twice_genus_add_one (hS : FirstDivisorDegreeReduction) [IsCurveFunctionField k F] [IsCurveFunctionField k F'] {X : Frame k F} {X' : Frame k F'} {g : ℕ} :
    ∀ (a : ℕ) (U : Submodule k (F × F')) (E : Divisor2 k F) (E' : Divisor2 k F'), AdmissibleFramePair X X' g U →
      finrank k U = 2 * g + 1 + a → U.map (LinearMap.fst k F F') ≤ riemannRochSpace2 k E →
      IsBasePointFree (U.map (LinearMap.snd k F F')) E' →
      ∃ V ≤ U, ∃ E₁ : Divisor2 k F, finrank k V = 2 * g + 1 ∧ E₁.indexWeight + a = E.indexWeight ∧
        V.map (LinearMap.fst k F F') ≤ riemannRochSpace2 k E₁ ∧ IsBasePointFree (V.map (LinearMap.snd k F F')) E' := by
  intro a
  induction a with
  | zero => exact fun U E E' _ hU hE hEE => ⟨U, le_rfl, E, by simpa using hU, by simp, hE, hEE⟩
  | succ a ih =>
    intro U E E' hIndexJ hU hE hEE
    obtain ⟨U₁, hU₁, E₁, hd, hE1, hE1Spec, hExtensionSpec9⟩ := hS k F F' X X' g U hIndexJ (by omega) E E' hE hEE
    obtain ⟨V, hV, E₂, h1, h2, h3, h4⟩ := ih U₁ E₁ E' (gridEdge_mono hIndexJ hU₁) (by omega) hE1Spec hExtensionSpec9
    exact ⟨V, hV.trans hU₁, E₂, h1, by push_cast; omega, h3, h4⟩

theorem section_space_mul_le_add [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (A B : Divisor2 k F) :
    riemannRochSpace2 k A * riemannRochSpace2 k B ≤ riemannRochSpace2 k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf h hh
  rw [hL.spaceMono k F] at hf hh ⊢
  intro P
  exact P.bounded_mono232 (by rw [Finsupp.add_apply]; omega) (P.bounded_mul67 hL.existence3 (hf P) (hh P))

theorem section_space_pow_le_zsmul [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (A : Divisor2 k F) (n : ℕ) :
    riemannRochSpace2 k A ^ n ≤ riemannRochSpace2 k ((n : ℤ) • A) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using const_mem_rrSpace_zero (F := F) hL.spaceMono hL.valZero (1 : k)
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((section_space_mul_le_add hL _ _).trans (le_of_eq ?_))
    congr 1
    push_cast
    rw [add_smul, one_smul]

theorem finrank_section_space_le_max_degree_add_one [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (D : Divisor2 k F) :
    (finrank k (riemannRochSpace2 k D) : ℤ) ≤ max (D.indexWeight + 1) 0 := by
  rcases lt_or_ge D.indexWeight 0 with h | h
  · rw [hL.weightGluing k F D h]
    simp
  · exact (hL.weightPos k F D h).trans (le_max_left _ _)

end ArithmeticCore.ValuedFunctionFields.Pair.PairSubspaces
