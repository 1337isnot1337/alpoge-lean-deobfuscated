/- Reading edition
Proves permutation invariance and splitting of box sums in flat subcones, identifies
equivalent coordinate projections, and establishes monotonicity of valuation domination.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.CoordinateSplitDomination
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

section Flat

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {K : Set X}

theorem foldr_box_mem2 (hK : FlatSubcone K) {l : List X} (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons a l ih =>
    exact hK.box _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem foldr_box_eq_of_perm2 (hK : FlatSubcone K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    simp only [List.foldr_cons]
    have hf : l.foldr (· ⊞₂ ·) 0 ∈ K := foldr_box_mem2 hK fun x hx => hl x (by simp [hx])
    rw [← hK.box_assoc2 (hl b (by simp)) (hl a (by simp)) hf, ← hK.box_assoc2 (hl a (by simp)) (hl b (by simp)) hf,
      box_comm a b]
  | trans e₁ _ ih₁ ih₂ =>
    exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

theorem foldr_box_append (hK : FlatSubcone K) {l l' : List X} (hl : ∀ x ∈ l, x ∈ K)
    (hl' : ∀ x ∈ l', x ∈ K) :
    (l ++ l').foldr (· ⊞₂ ·) 0 = l.foldr (· ⊞₂ ·) 0 ⊞₂ l'.foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx]), hK.box_assoc2 (hl a (by simp))
      (foldr_box_mem2 hK fun x hx => hl x (by simp [hx])) (foldr_box_mem2 hK hl')]

theorem box_sum_split_of_flat_subcone {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] (hK : FlatSubcone K)
    (d : σ' ⊕ σ'' ≃ σ) {u : σ → X} (hu : ∀ α, u α ∈ K) :
    coneSum Finset.univ u =
      coneSum Finset.univ (fun a => u (d (Sum.inl a))) ⊞₂ coneSum Finset.univ (fun b => u (d (Sum.inr b))) := by
  unfold coneSum
  have e₁ : (Finset.univ : Finset σ').toList.map (fun a => u (d (Sum.inl a))) =
      ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).map u := by
    simp [List.map_map, Function.comp_def]
  have e₂ : (Finset.univ : Finset σ'').toList.map (fun b => u (d (Sum.inr b))) =
      ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).map u := by
    simp [List.map_map, Function.comp_def]
  rw [e₁, e₂, ← foldr_box_append hK (by simp [hu]) (by simp [hu]), ← List.map_append]
  refine foldr_box_eq_of_perm2 hK (List.Perm.map u ?_) (by simp [hu])
  have hn₁ : ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inl_injective)
  have hn₂ : ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inr_injective)
  have hn : (((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))) ++
      (Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup := by
    refine List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    simp
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn]
  intro α
  simp only [Finset.mem_toList, Finset.mem_univ, true_iff, List.mem_append, List.mem_map]
  rcases hα : d.symm α with a | b
  · exact Or.inl ⟨a, by simp, by rw [← hα]; simp⟩
  · exact Or.inr ⟨b, by simp, by rw [← hα]; simp⟩

end Flat

variable {w : ZeroEstimates.Setup2}

theorem stabilizer_proj_eq_of_fixed3 {Γ : Type} {Z : SampleDomain → Γ} {u : w.A.M.F} (hu : PrimeCoordinates.Invariant2 Z u) : stabilizerProj Z u = u := by
  unfold stabilizerProj
  exact CompleteCATZeroSpace.proj_eq_self (IsBoxCone.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2) hu

section Drop

variable {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ'']
  [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem merge_boxes_inl (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (a : σ') : mergeSplitBox d V (d (Sum.inl a)) = V.1 a := by
  simp [mergeSplitBox]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem merge_boxes_inr (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (b : σ'') : mergeSplitBox d V (d (Sum.inr b)) = V.2 b := by
  simp [mergeSplitBox]

theorem restrict_stack_y_eq_stack_restrict (F : ∀ α, StructuralData w (ZMod (q α))) (X : SampleDomain → Box fun a : σ' => q (d (Sum.inl a)))
    (hX : Uniform2 X) : (projectLeftFamily d (StructuralData.stack F)).Y X = (StructuralData.stack fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU, hUX⟩ := exists_nondegenerate_indep (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  have hPairXUNondeg : Uniform2 (pair2 X U) := nondegenerate_pair_iff.2 ⟨hX, hU, hUX.symm⟩
  have hV : Uniform2 fun o => mergeSplitBox d (pair2 X U o) := nondegenerate_comp_balanced (merge_split_box_balanced d) _ hPairXUNondeg
  have hVComponents := nondegenerate_family_iff (E := fun α o => mergeSplitBox d (pair2 X U o) α) |>.1 hV
  have hPolarComponents : ∀ α, InFixedPolar ((F α).Y fun o => mergeSplitBox d (pair2 X U o) α) ∧
      PrimeCoordinates.Invariant2 (fun o => mergeSplitBox d (pair2 X U o) α) ((F α).Y fun o => mergeSplitBox d (pair2 X U o) α) :=
    fun α => ⟨polar_of_firstMoment_eq_zero ((F α).mean _ (hVComponents.1 α)), (F α).fix _ (hVComponents.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := exists_flatSubcone_of_indep hVComponents.2 hPolarComponents
  have hInlFamilyEq : (fun a => (F (d (Sum.inl a))).Y fun o => mergeSplitBox d (pair2 X U o) (d (Sum.inl a))) =
      fun a => (F (d (Sum.inl a))).Y fun o => X o a := by
    funext a
    congr 1
    funext o
    exact merge_boxes_inl d _ a
  have hInrFamilyEq : (fun b => (F (d (Sum.inr b))).Y fun o => mergeSplitBox d (pair2 X U o) (d (Sum.inr b))) =
      fun b => (F (d (Sum.inr b))).Y fun o => U o b := by
    funext b
    congr 1
    funext o
    exact merge_boxes_inr d _ b
  have hfix : PrimeCoordinates.Invariant2 X ((StructuralData.stack fun a => F (d (Sum.inl a))).Y X) :=
    (StructuralData.stack fun a => F (d (Sum.inl a))).fix X hX
  have hStackUProperty : PrimeCoordinates.Invariant2 U ((StructuralData.stack fun b => F (d (Sum.inr b))).Y U) :=
    (StructuralData.stack fun b => F (d (Sum.inr b))).fix U hU
  have hStackUInFixedPolar : InFixedPolar ((StructuralData.stack fun b => F (d (Sum.inr b))).Y U) :=
    polar_of_firstMoment_eq_zero ((StructuralData.stack fun b => F (d (Sum.inr b))).mean U hU)
  rw [projectLeftFamily, push_apply_of_nondegenerate_pair _ X U hPairXUNondeg]
  change stabilizerProj X (coneSum Finset.univ fun α => (F α).Y fun o => mergeSplitBox d (pair2 X U o) α) = _
  rw [box_sum_split_of_flat_subcone hK d hxK, hInlFamilyEq, hInrFamilyEq, box_comm]
  change stabilizerProj X ((StructuralData.stack fun b => F (d (Sum.inr b))).Y U ⊞₂ (StructuralData.stack fun a => F (d (Sum.inl a))).Y X) = _
  rw [proj_box_eq_of_indep hUX (fun _ _ e => e) hStackUInFixedPolar hStackUProperty hfix, stabilizer_proj_eq_of_fixed3 hfix]

theorem comap_congr {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f g : Γ' → Γ} (hfg : f = g)
    (hf : PrimeCoordinates.isBalancedMap f) (hg : PrimeCoordinates.isBalancedMap g) (y : StructuralData w Γ) : comap2 f hf y = comap2 g hg y := by
  subst hfg
  rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem merge_boxes_eq_inverse_split : (mergeSplitBox d (q := q)) = fun V => (PrimePowerApproximation.splitResidueEquiv d.symm q).symm V := by
  funext V α
  obtain ⟨s, rfl⟩ := d.surjective α
  rcases s with a | b
  · rw [merge_boxes_inl]
    show V.1 a = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inl a))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  · rw [merge_boxes_inr]
    show V.2 b = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inr b))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl

theorem left_projection_eq_reindexed_push (y : StructuralData w (Box q)) : projectLeftFamily d y = PrimePowerApproximation.pushLeft d.symm y := by
  unfold projectLeftFamily PrimePowerApproximation.pushLeft
  congr 1
  exact comap_congr (merge_boxes_eq_inverse_split d) _ _ _

end Drop

theorem dominates_valuation_mono {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {y : StructuralData w (∀ α, ZMod (q α))} {lo U U' δ δ' : ℝ} (hy : PrimePowerApproximation.UniformStackApproximation sc p y lo U δ)
    (hU : U' ≤ U) (hδ : δ ≤ δ') : PrimePowerApproximation.UniformStackApproximation sc p y lo U' δ' := by
  intro Q _ hQ hQl J
  obtain ⟨hb, hd⟩ := hy Q hQ (fun α => ⟨(hQl α).1, (hQl α).2.trans hU⟩) J
  exact ⟨hb, fun A X hAX => (hd A X hAX).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))⟩

theorem exists_modulus_in_log_window {q : ℕ} (hq : 1 ≤ q) {T lo U : ℝ} (hT : 100 ≤ T)
    (hLogQLe16 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hOneLeTPowTen : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hOneLeT
  have ha : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set M := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have hM1 : 1 ≤ M := ha.trans (le_max_left _ _)
  have hMLeCeil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hCeilLeTwiceM : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    linarith
  have hCeilPos : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast hCeilPos, (le_max_left _ _).trans hMLeCeil, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos lo) ((le_max_right _ _).trans hMLeCeil)
  · have hLogTwoLeLogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg hOneLeT
    have hLogMLeMax : Real.log M ≤ max (Real.log q + 10 * Real.log T) lo := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp lo) with hle | hle
      · rw [hM, max_eq_right hle, Real.log_exp]
        exact le_max_right _ _
      · rw [hM, max_eq_left hle, Real.log_mul (by linarith : (0 : ℝ) < q).ne'
          (pow_pos (by linarith : (0 : ℝ) < T) 10).ne', Real.log_pow]
        push_cast
        exact le_max_left _ _
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log hCeilPos hCeilLeTwiceM
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ U := by
        rcases le_total (Real.log q + 10 * Real.log T) lo with hle | hle
        · rw [max_eq_right hle] at hLogMLeMax
          linarith
        · rw [max_eq_left hle] at hLogMLeMax
          linarith

end ZetaTheory.WeightedStepFiberCompatibility
