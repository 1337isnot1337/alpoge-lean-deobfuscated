/- Reading edition
Shows the range of an equivariant embedding is closed, cone-like and stable under the
action, and uses finitary GL transitivity to pull a target pair system back to a source
system.
-/

module

public import P.PrimeCoordinates.P.ProjectiveLineCompatibilityLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PairDescent
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair ProjectivePoints
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
  {b : GroupAction2 (finitaryGL p) N}
theorem exists_finitaryGL_map_coordForm {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) :
    ∃ g : finitaryGL p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ dualAction g (coordForm2 p 0) = φ := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization (n := 1) (fun _ => (φ d)⁻¹ • d) (fun _ => φ) (fun _ => hφ)
    fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ hd]
  exact ⟨g, hg 0⟩
theorem f_zero_and_h_zero_mem_of_cone (Y : EquivariantFiltrationPair a) {𝒦 : Set M.F} (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦) (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ)
    (h : ∀ l > n, ∀ s, a.toFiltration3 (swapCoords p 1 l) (Y.coordinateSetoid s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  obtain ⟨t₀, t₁⟩ := tendsto_swap_midpoint_averages Y n
  have m : ∀ s k, boxSum (fun l => a.toFiltration3 (swapCoords p 1 (l + n + 1)) (Y.coordinateSetoid s)) k ∈ 𝒦 := fun s k => by
    induction k with
    | zero => simpa [boxSum] using hs 0 _ (h (n + 1) (by omega) s)
    | succ k ih => exact hb _ ih _ (h _ (by omega) s)
  have hMemOfHalfSmulMem : ∀ y : M.F, (1 / 2 : ℝ≥0) • y ∈ 𝒦 → y ∈ 𝒦 := fun y hy => by
    simpa [_root_.smul_smul] using hs 2 _ hy
  refine ⟨hMemOfHalfSmulMem _ (hc.mem_of_tendsto t₀ ?_), hMemOfHalfSmulMem _ (hc.mem_of_tendsto t₁ ?_)⟩ <;>
    exact .of_forall fun k => by rw [inductiveMean_eq_inv_smul_sum]; exact hs _ _ (m _ _)
theorem nonneg_gram_smul_mem (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ pairing2 z u}, c • z ∈ {z | 0 ≤ pairing2 z u} :=
  fun z hz => by rw [Set.mem_setOf_eq, inner_smul_left2]; exact mul_nonneg c.coe_nonneg hz
theorem nonneg_gram_box_mem (u : M.F) :
    ∀ z ∈ {z | 0 ≤ pairing2 z u}, ∀ w ∈ {z | 0 ≤ pairing2 z u}, z ⊞₂ w ∈ {z | 0 ≤ pairing2 z u} :=
  fun z hz w hw => (add_nonneg hz hw).trans (by simpa only [inner_comm u] using inner_box_left_of_compatible u z w)
theorem gram_coordinate_eq_zero (X : EquivariantFiltrationPair a) (g : finitaryGL p) {u : M.F}
    (h : ∀ s t, s ≠ t → pairing2 u (X.F (g.1 (projectiveVector s))) + pairing2 u (X.H (dualAction g (projectiveForm2 t))) = 0) (s) :
    pairing2 u (a.toFiltration3 g (X.coordinateSetoid s)) = 0 := by
  have pair : ∀ s t, s ≠ t → pairing2 u (a.toFiltration3 g (X.coordinateSetoid s)) + pairing2 u (a.toFiltration3 g (X.coordinateSetoid t)) = 0 :=
    fun s t hst => by
    refine le_antisymm (inner_add_nonpos_of_box_eq_zero (by rw [← transfer_add_of_inner_eq, X.opposite_projective_midpoints hst]; exact isoTransfer_zero _ _) u) ?_
    rw [action_coordinate_formula, action_coordinate_formula, inner_smul_right2, inner_smul_right2]
    push_cast
    linarith [h s t hst, h t s hst.symm, inner_box_left_of_compatible u (X.F (g.1 (projectiveVector s))) (X.H (dualAction g (projectiveForm2 s))),
      inner_box_left_of_compatible u (X.F (g.1 (projectiveVector t))) (X.H (dualAction g (projectiveForm2 t)))]
  obtain ⟨t, w, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  linarith [pair s t h₁, pair s w h₂, pair t w h₃]
theorem exists_doubling_element (g : finitaryGL p) {n : ℕ} (hn : ∀ i < n, dualAction g (coordForm2 p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, dualAction (g * swapCoords p 1 l) (projectiveForm2 s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((finitaryGL.eventually_fix_coordForm g).and (eventually_gt_atTop n))
  refine ⟨N, fun l hl s i hi => ?_⟩
  obtain ⟨hg, hln⟩ := hN l hl.le
  have c₀ : dualAction g (dualAction (swapCoords p 1 l) (coordForm2 p 0)) (e p i) = 0 := by
    rw [swapCoords, dualAction_ofFinitaryPerm_coordForm, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega)]
    exact hn i hi
  have c₁ : dualAction g (dualAction (swapCoords p 1 l) (coordForm2 p 1)) (e p i) = 0 := by
    rw [swapCoords, dualAction_ofFinitaryPerm_coordForm, Equiv.swap_apply_left, hg, coordForm_e]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  change dualAction g (dualAction (swapCoords p 1 l) (projectiveForm2 s)) (e p i) = 0
  induction s using OnePoint.rec with
  | infty => exact c₀
  | coe c =>
    simp only [projectiveForm2, dualAction, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply] at c₀ c₁ ⊢
    rw [c₀, c₁, _root_.smul_zero, sub_zero]
section Descent
variable (i : EquivariantEmbedding a b)
theorem toFiltration_injective : Function.Injective i.toFiltration3 := (isometry_mapFiltration _ _).injective
theorem action_mem_range_toFiltration {z : N.F} (h : z ∈ Set.range i.toFiltration3) (g : finitaryGL p) :
    b.toFiltration3 g z ∈ Set.range i.toFiltration3 := by
  obtain ⟨x, rfl⟩ := h; exact ⟨a.toFiltration3 g x, i.toFiltration_equivariant g x⟩
theorem isClosed_range_toFiltration : IsClosed (Set.range i.toFiltration3) :=
  (isometry_mapFiltration _ _).isClosedEmbedding.isClosed_range
theorem smul_mem_range_toFiltration (c : ℝ≥0) : ∀ z ∈ Set.range i.toFiltration3, c • z ∈ Set.range i.toFiltration3 := by
  rintro _ ⟨x, rfl⟩; exact ⟨c • x, isoTransfer_smul _ _ c x⟩
theorem box_mem_range_toFiltration : ∀ z ∈ Set.range i.toFiltration3, ∀ w ∈ Set.range i.toFiltration3, z ⊞₂ w ∈ Set.range i.toFiltration3 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊞₂ y, isoTransfer_add _ _ x y⟩
variable {Y : EquivariantFiltrationPair b} (hf : Y.f 0 ∈ Set.range i.toFiltration3) (hh : Y.h 0 ∈ Set.range i.toFiltration3)
include hf in
theorem F_mem_range_toFiltration {v : CoordSpace p} (hWitness : v ≠ 0) : Y.F v ∈ Set.range i.toFiltration3 := by
  obtain ⟨j, hj : coordForm2 p j v ≠ 0⟩ := Finsupp.ne_iff.1 hWitness
  obtain ⟨g, hg, -⟩ := exists_finitaryGL_map_coordForm (admissible_coordForm j) hj
  have := action_mem_range_toFiltration i hf g
  rwa [Y.F_equivariant2 g _ (e_ne_zero2 0), hg, Y.F_smul_weight _ _ (inv_ne_zero hj)] at this
include hh in
theorem H_mem_range_toFiltration {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) : Y.H φ ∈ Set.range i.toFiltration3 := by
  obtain ⟨v, hWitness⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := exists_finitaryGL_map_coordForm hφ (d := v) hWitness
  have := action_mem_range_toFiltration i hh g
  rw [Y.H_equivariant g _ (admissible_coordForm 0)] at this
  exact hg ▸ this
include hf hh in
theorem filtrationPairAxioms_invFun :
    FiltrationPairAxioms a (fun v => Function.invFun i.toFiltration3 (Y.F v)) fun φ => Function.invFun i.toFiltration3 (Y.H φ) := by
  have F' : ∀ {v}, v ≠ 0 → i.toFiltration3 (Function.invFun i.toFiltration3 (Y.F v)) = Y.F v :=
    fun hWitness => Function.invFun_eq (F_mem_range_toFiltration i hf hWitness)
  have H' : ∀ {φ}, IsAdmissibleForm p φ → i.toFiltration3 (Function.invFun i.toFiltration3 (Y.H φ)) = Y.H φ :=
    fun hφ => Function.invFun_eq (H_mem_range_toFiltration i hh hφ)
  have hGramPreserved : ∀ x y, pairing2 (i.toFiltration3 x) (i.toFiltration3 y) = pairing2 x y := gram_mapFiltration _ _
  have hMapAdd : ∀ x y, i.toFiltration3 (x ⊞₂ y) = i.toFiltration3 x ⊞₂ i.toFiltration3 y := isoTransfer_add _ _
  have mean' : ∀ x, (i.toFiltration3 x).mean2 = x.mean2 := firstMoment_mapFiltration _ _
  have hOppositeOfToFiltration : ∀ {x y}, Filtration2.IsOpposite (i.toFiltration3 x) (i.toFiltration3 y) → Filtration2.IsOpposite x y := (isoTransfer_equiv _ _).1
  have e₂ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordForm2 p 0) h
  have s₂ : IsAdmissibleForm p (coordForm2 p 0 + coordForm2 p 1) := by
    rw [← vectorToForm_e, ← vectorToForm_e, ← vectorToForm_add]; exact admissible_vectorToForm e₂
  refine
    { F_equivariant2 := fun g v hWitness => toFiltration_injective i (by
        rw [i.toFiltration_equivariant, F' hWitness, F' (g.1.map_ne_zero_iff.2 hWitness), Y.F_equivariant2 g v hWitness])
      H_equivariant := fun g φ hφ => toFiltration_injective i (by rw [i.toFiltration_equivariant, H' hφ, H' (hφ.dualAction g), Y.H_equivariant g φ hφ])
      F_smul_weight := fun c v hc => by simp only [Y.F_smul_weight c v hc]
      H_smul_weight := fun c φ hc => by simp only [Y.H_smul_weight c φ hc]
      mean := (mean' _).symm.trans ?_
      of_equiv2 := hOppositeOfToFiltration ?_
      gram_F_F_eq_zero := (hGramPreserved _ _).symm.trans ?_
      gram_F_H_eq_zero := (hGramPreserved _ _).symm.trans ?_
      gram_H_H_eq_zero := (hGramPreserved _ _).symm.trans ?_
      F_add_box_eq := toFiltration_injective i ?_
      H_add_box_eq := toFiltration_injective i ?_ }
  all_goals simp only [hMapAdd, F' (e_ne_zero2 0), F' (e_ne_zero2 1), F' e₂, H' (admissible_coordForm 0),
    H' (admissible_coordForm 1), H' s₂, Y.mean, Y.of_equiv2, Y.gram_F_F_eq_zero, Y.gram_F_H_eq_zero, Y.gram_H_H_eq_zero, Y.F_add_box_eq, Y.H_add_box_eq]
end Descent
theorem exists_pullback_of_range_mem (i : EquivariantEmbedding a b) {Y : EquivariantFiltrationPair b} (h : ∀ s, Y.coordinateSetoid s ∈ Set.range i.toFiltration3) :
    ∃ Z : EquivariantFiltrationPair a, (Z.transfer3 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := f_zero_and_h_zero_mem_of_cone Y (isClosed_range_toFiltration i) (smul_mem_range_toFiltration i) (box_mem_range_toFiltration i) 0
    fun _ _ s => action_mem_range_toFiltration i (h s) _
  exact ⟨(filtrationPairAxioms_invFun i hf hh).final_consequence, ⟨Function.invFun_eq hf, Function.invFun_eq hh⟩⟩
end AuxiliaryTheory.PrimeCoordinates.PairDescent
