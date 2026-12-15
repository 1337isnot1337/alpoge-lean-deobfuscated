/- Reading edition
Proves that stacking submodules preserves lattice and matrix operations, then uses an
ultrafilter construction to obtain a global rank realization from finite restrictions.
-/

module

public import P.Auxiliary.M.MatrixSubmoduleFunctoriality

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.OrderedRankRealization
open SubmoduleModel SubmoduleModel.Sub

section prod
variable {I : Type} {M : I → SubmoduleModel.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def stackSubmodules (S : ∀ i, (M i).Sub ι) : (SubmoduleModel.stack M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem mem_stack_submodules (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (stackSubmodules S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem matrix_action_apply_component (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => act2 (∀ i, (M i).W) t x k i) = act2 (M i).W t fun k => x k i := by
  funext k
  simp [arithmeticAction_apply]

theorem stack_submodules_bot : stackSubmodules (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_bot2.2 (funext₂ fun k i => congrFun (mem_bot2.1 ((mem_stack_submodules _ x).1 hx i)) k)

theorem stack_submodules_top : stackSubmodules (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (mem_stack_submodules _ x).2 fun _ => mem_top2 _

theorem stack_submodules_inf (S T : ∀ i, (M i).Sub ι) : stackSubmodules (fun i => S i ⊓ T i) = stackSubmodules S ⊓ stackSubmodules T :=
  ext2 fun x => (mem_stack_submodules _ x).trans <|
    forall_and.trans (and_congr (mem_stack_submodules S x).symm (mem_stack_submodules T x).symm)

theorem stack_submodules_sup (S T : ∀ i, (M i).Sub ι) : stackSubmodules (fun i => S i ⊔ T i) = stackSubmodules S ⊔ stackSubmodules T := by
  refine ext2 fun x => (mem_stack_submodules _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ mem_sup2.symm)
  · choose y hy z hz e using fun i => mem_sup2.1 (h i)
    exact ⟨fun k i => y i k, (mem_stack_submodules _ _).2 hy, fun k i => z i k, (mem_stack_submodules _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact mem_sup2.2 ⟨_, (mem_stack_submodules _ _).1 hy i, _, (mem_stack_submodules _ _).1 hz i, rfl⟩

theorem stack_submodules_map (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    stackSubmodules (fun i => (S i).map t) = (stackSubmodules S).map t := by
  refine ext2 fun x => (mem_stack_submodules _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => mem_map2.1 (h i)
    exact ⟨fun k i => y i k, (mem_stack_submodules _ _).2 hy,
      funext₂ fun k i => congrFun ((matrix_action_apply_component t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (mem_stack_submodules _ _).1 hy i, (matrix_action_apply_component t y i).symm⟩

theorem stack_submodules_comap (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    stackSubmodules (fun i => (S i).comap2 t) = (stackSubmodules S).comap2 t :=
  ext2 fun x => (mem_stack_submodules _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [matrix_action_apply_component t x i]; exact mem_comap2) (mem_stack_submodules S (act2 _ t x)).symm

theorem stack_column_image (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    stackSubmodules (fun i => sigmaMatrices q fun j => U j i) = sigmaMatrices q fun j => stackSubmodules (U j) := by
  classical
  unfold sigmaMatrices
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact stack_submodules_bot
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [stack_submodules_sup, ih]
    exact congrArg (· ⊔ _) (stack_submodules_map _ _)

theorem stack_row_preimage (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    stackSubmodules (fun i => importedIteratedJumpAckermannBound p fun j => K j i) = importedIteratedJumpAckermannBound p fun j => stackSubmodules (K j) := by
  classical
  unfold importedIteratedJumpAckermannBound
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact stack_submodules_top
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [stack_submodules_inf, ih]
    exact congrArg (· ⊓ _) (stack_submodules_comap _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R)

theorem realization_of_eventual_relations {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → MeasuredSystem.{0} ℚ) (U : C → ∀ i, (M i).toSubmoduleModel.Sub Unit) (K : R → ∀ i, (M i).toSubmoduleModel.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (sigmaMatrices q fun j => U (a j) i) (importedIteratedJumpAckermannBound p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (RankRealization r) := by
  obtain ⟨N, φ, -, hφ⟩ := FiniteRankModel.exists_strict_limit_rel_of_mem_iff 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (stackSubmodules S)) (φ.app ι (stackSubmodules T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (mem_stack_submodules S) (mem_stack_submodules T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (stackSubmodules (U a)), fun b => φ.app Unit (stackSubmodules (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).rel_eq_zero_of_le)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).rel_eq_zero_of_le)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [stack_column_image, stack_row_preimage, hom_column_image, app_replicate] at this

def genericFiberProjection (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem realization_of_finite_restrictions (h : ∀ (s : Finset C) (t : Finset R), Nonempty (RankRealization (r.pull (genericFiberProjection s) (genericFiberProjection t)))) :
    Nonempty (RankRealization r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, RankRealization (r.pull (genericFiberProjection i.1) (genericFiberProjection i.2.1)) := fun i => (h i.1 i.2.1).some
  refine realization_of_eventual_relations r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.toMeasuredSystem)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monoLeft e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monoRight e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end AuxiliaryTheory.PlanarValuation.OrderedRankRealization
