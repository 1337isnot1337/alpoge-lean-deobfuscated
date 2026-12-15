/- Reading edition
Defines projection of mixed positions to primary ones and contraction over auxiliary
coordinates, showing reachable flat tensors factor through such contractions and that flat
valuations split over products.
-/

module

public import P.Auxiliary.G.GradedValuationStepTensorLemmas

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def to_combined_input (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem primary_of_inl (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) :
    to_combined_input p₀ y v = p := by
  simp [to_combined_input, h]

open Classical in
theorem contractFibers_eq_kernel_apply (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    contractFibers y φ S =
      applyKernel (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  simp only [contractFibers, applyKernel, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  refine sum_congr rfl fun x' _ => ?_
  split_ifs <;> simp

theorem contractFibers_restricts (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : DependsOnFibers y φ)
    (S : (∀ v, X v) → ℚ) :
    LocallyRestricts (StructuralData.trivialGrading B (contractFibers y φ S)) (Sum.inl ∘ to_combined_input p₀ y) (StructuralData.trivialGrading B S) y := by
  classical
  rw [contractFibers_eq_kernel_apply]
  refine LocallyRestricts.of_local_kernel (T := StructuralData.trivialGrading B S) (Loc.mul (Loc.abelianProd univ fun v _ =>
    DependsOnlyOnLabel.compare_of_coordinate_dependence (p := y v) fun a a' b b' ha hb => ?_) (Loc.abelianProd univ fun j _ =>
    DependsOnlyOnLabel.compare_of_coordinate_dependence (p := .inr j) fun _ _ b b' _ => hφ j b b'))
  rcases hWitness : y v with p | j
  · simp [hWitness, ha v (by simp [to_combined_input, hWitness]), hb v rfl]
  · simp [hWitness]

theorem local_kernel_factors_contractFibers (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', DependsOnFibers y φ ∧ Loc y' (to_combined_input p₀ y) K' ∧ ∀ S, applyKernel K S = applyKernel K' (contractFibers y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK'⟩ := hK.exists_extended_factorization (univ.image Sum.inr)
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    if ∀ v, (y v).isRight → b v = x₀ v then 1 else 0, fun j b b' => hk _ a₀ a₀ b b' fun _ _ => rfl,
    Loc.mul (Loc.abelianProd _ fun p _ => DependsOnlyOnLabel.compare_of_coordinate_dependence (p := p) fun a a' b b' ha hb =>
      hk _ a a' b b' (fun u hu => ha u (Sum.inl_injective hu)) fun v hWitness => hb v (primary_of_inl p₀ hWitness))
    (DependsOnlyOnLabel.compare_of_coordinate_dependence (p := p₀) fun a a' b b' _ hb => if_congr (forall_congr' fun v =>
      imp_congr_right fun hWitness => by
        obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hWitness; rw [hb v (by simp [to_combined_input, hj])]) rfl rfl),
    fun S => funext fun a => ?_⟩
  simp only [applyKernel, contractFibers, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ∀ v, X v, ∀ v, b₀ v = if (y v).isLeft then x' v else x₀ v :=
    ⟨_, fun _ => rfl⟩
  rw [Fintype.sum_eq_single b₀ fun b hb => ?_]
  · have hc : ∀ v, (y v).isLeft → x' v = b₀ v := fun v hWitness => by simp [hb₀, hWitness]
    have hx : ∀ v, (y v).isRight → b₀ v = x₀ v := fun v hWitness => by
      simp [hb₀, Sum.not_isLeft.2 hWitness]
    rw [if_pos hc, if_pos hx, hK' s subset_rfl, prod_sum_eq_prod_toLeft_mul_prod_toRight,
      eq_univ_of_forall fun j => mem_toRight.2 (hs (by simp))]
    simp only [fun p => hk (.inl p) a a b₀ x' (fun _ _ => rfl) fun v hWitness => by simp [hb₀, hWitness],
      fun j => hk (.inr j) a₀ a x' x' (fun u hu => by simp at hu) fun _ _ => rfl]
    ring
  beta_reduce
  split_ifs with h₁ h₂ <;> try simp only [mul_zero, zero_mul]
  refine absurd (funext fun v => ?_) hb
  rw [hb₀]; split_ifs with hl
  exacts [(h₂ v hl).symm, h₁ v (by simpa using hl)]

theorem exists_contraction_val_ge (F : TensorValuation P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : StructuralData B Z W V X}
    {y : V → P₀ ⊕ J} (h : LocallyRestricts (StructuralData.trivialGrading B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, DependsOnFibers y φ ∧ contractFibers y φ (T.weightedContraction u θ) ≠ 0 ∧
      F.val (mkLabeled R y') ≤ F.val (mkLabeled (contractFibers y φ (T.weightedContraction u θ)) (to_combined_input p₀ y)) := by
  obtain ⟨f, κ, c, K, hK, hR⟩ := h.resolve_left (trivialGrading_ne_zero_iff.2 h0)
  have hR' := congrFun (congrFun hR 1) 1
  simp only [StructuralData.trivialGrading, applyGradedKernel, weightedGradeMap_unit] at hR'
  subst hR'
  obtain ⟨a₀, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨x₀, -⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨φ, K', hφ, hK', hSpec⟩ := local_kernel_factors_contractFibers p₀ hK a₀ x₀
  rw [hSpec] at h0 ⊢
  exact ⟨_, _, φ, hφ, fun h => h0 (by rw [h, applyKernel_zero]), val_applyKernel_le F hK' _⟩

theorem contractFibers_vectorTimesRow {yPrime3 : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, sumFamily X' X p) → ℚ}
    (hφ : DependsOnFibers (Sum.elim (Sum.inl ∘ yPrime3) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ)
    (S : (∀ v, X v) → ℚ) : contractFibers (Sum.elim (Sum.inl ∘ yPrime3) y) φ (tensorProduct U S) =
      tensorProduct U (contractFibers y (fun j x => φ j (exists_pow_eval_lower_bound a₀ x)) S) := by
  funext x
  simp only [contractFibers, tensorProduct]
  rw [sum_appendCoordinates, Fintype.sum_eq_single (fun v => x (.inl v)) fun a ha => ?_, mul_sum]
  · refine sum_congr rfl fun b _ => ?_
    have hφ' : ∀ j, φ j (exists_pow_eval_lower_bound (fun v => x (.inl v)) b) = φ j (exists_pow_eval_lower_bound a₀ b) := fun j =>
      hφ j _ _ fun | .inl _, hp => by simp at hp | .inr _, _ => rfl
    split_ifs with h₁ h₂ h₂
    · simp only [appendCoordinates_inl, appendCoordinates_inr, hφ']; ring
    · exact (h₂ fun v => h₁ (.inr v)).elim
    · exact (h₁ fun | .inl _, _ => rfl | .inr v, hp => h₂ v hp).elim
    · simp
  · exact sum_eq_zero fun b _ => if_neg fun h => ha (funext fun v => h (.inl v) rfl)

theorem val_vectorTimesRow (F : TensorValuation P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) :
    F.val (mkLabeled (tensorProduct S T) (Sum.elim y y')) = F.val (mkLabeled S y) + F.val (mkLabeled T y') := by
  exact F.val_disjoint_prod_eq_add (W := sumFamily X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem exists_restriction_val_le_add (F : TensorValuation P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {yPrime3 : V' → P₀}
    {T : StructuralData B Z W V X} {y : V → P₀ ⊕ J}
    (h : LocallyRestricts (StructuralData.trivialGrading B R) (Sum.inl ∘ yR) (gradedOuterProduct (StructuralData.trivialGrading B U) T) (Sum.elim (Sum.inl ∘ yPrime3) y))
    (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ LocallyRestricts (StructuralData.trivialGrading B R') (Sum.inl ∘ to_combined_input p₀ y) T y ∧
      F.val (mkLabeled R yR) ≤ F.val (mkLabeled U yPrime3) + F.val (mkLabeled R' (to_combined_input p₀ y)) := by
  have h1 := h.trans (LocallyRestricts.reindex_pullback (T := fun z w => tensorProduct U (T z w)) (Equiv.punitProd Z) Prod.snd
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
  obtain ⟨z, w, x, hx⟩ := graded_ne_zero_iff.1 (h1.ne_zero_of_ne_zero (trivialGrading_ne_zero_iff.2 h0))
  have hU : U ≠ 0 := fun hU => hx (by simp [tensorProduct, hU])
  obtain ⟨u, θ, φ, hφ, hE, hle⟩ := exists_contraction_val_ge F p₀ h1 h0
  have hc : StructuralData.weightedContraction (fun z w => tensorProduct U (T z w)) u θ = tensorProduct U (T.weightedContraction u θ) := by
    funext x; simp only [StructuralData.weightedContraction, tensorProduct, mul_sum, mul_left_comm]
  rw [hc, contractFibers_vectorTimesRow hφ (fun v => x (.inl v))] at hE hle
  have hR : contractFibers y (fun j x' => φ j (exists_pow_eval_lower_bound (fun v => x (.inl v)) x')) (T.weightedContraction u θ) ≠ 0 :=
    fun h => hE (by rw [h]; funext; simp [tensorProduct])
  refine ⟨_, hR, (contractFibers_restricts p₀ (fun j a b hab => hφ j _ _ fun
    | .inl _, _ => rfl | .inr v, hp => hab v hp) _).trans (LocallyRestricts.weightedContraction u θ), ?_⟩
  rw [← val_vectorTimesRow F hU hR]
  convert hle using 3
  ext (_ | _) <;> rfl

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
