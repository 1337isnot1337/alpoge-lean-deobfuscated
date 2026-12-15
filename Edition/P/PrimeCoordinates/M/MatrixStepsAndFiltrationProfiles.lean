/- Reading edition
Defines matrix step submodules and dimension invariance under relabelings, builds induced
endomorphisms, introduces vector-or-form tags with finitary moves, and packages profile
axioms that yield a full pair system.
-/

module

public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import P.Auxiliary.D.DimensionPreservingHomTransfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.InvariantAction
open MetricCone CompleteCATZeroSpace FiniteRankModel

section GroupAction2
variable {K : Type} [Field K] {N : FiniteRankModel.{0} K} {Γ T : Type}

def matrixSteps {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    N.Sub κ :=
  ⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) ((x i).step (α i))

theorem dim_matrixSteps_of_hom {N' : FiniteRankModel.{0} K} (φ : N.toSubmoduleModel.Hom N'.toSubmoduleModel)
    (h : ∀ A : N.Sub Unit, size2 (M := N') (φ.app Unit A) = size2 A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (matrixSteps t x α) = matrixSteps t (fun i => mapFiltration φ h (x i)) α := by
  simp only [matrixSteps, FiniteRankModel.app_iSup_finite, SubmoduleModel.Hom.app_vectorImage, FiniteRankModel.isoTransfer_step]
def MatrixDimInvariant (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    size2 (matrixSteps t (fun i => x (σ g (a i))) α) = size2 (matrixSteps t (fun i => x (a i)) α)

private theorem option_elim_step {x : T → N.F} {o : T} (ho : x o = 0) (c : Option (T × ℝ)) :
    c.elim ⊤ (fun q => (x q.1).step q.2) = (x (c.elim o Prod.fst)).step (c.elim 0 Prod.snd) := by
  cases c with
  | none => simp [ho, Filtration2.zero_step]
  | some q => rfl

theorem exists_hom_of_matrixDimInvariant {x : T → N.F} {σ : Γ → T → T} (inv : MatrixDimInvariant x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι],
      N.approxClosure (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toSubmoduleModel.Hom N.toSubmoduleModel, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), size2 (M := N) (ψ.app ι A) = size2 A := by
  refine (FiniteRankModel.exists_hom_preservesDim N N (fun c => c.elim ⊤ fun q => (x q.1).step q.2)
    (fun c => c.elim ⊤ fun q => (x (σ g q.1)).step q.2) rfl rfl
    (fun ι _ => Set.eq_univ_of_univ_subset ((gen ι).ge.trans (FiniteRankModel.approxClosure.mono
      (Set.range_subset_iff.2 fun q => FiniteRankModel.generated_mem_approxClosure (.gen ⟨some q, rfl⟩)))))
    fun a t => ?_).imp fun ψ h => ⟨fun τ α => h.1 (some (τ, α)), h.2⟩
  simp only [option_elim_step ho, option_elim_step (x := fun τ => x (σ g τ)) (hσ g)]
  exact (inv g t _ _).symm
theorem exists_action_of_matrixDimInvariant [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : MatrixDimInvariant x σ) {o : T}
    (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : FiniteRankModel.{0} K) (φ : M₀.toSubmoduleModel.Hom N.toSubmoduleModel)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), size2 (M := N) (φ.app ι S) = size2 S)
      (a : GroupAction2 Γ M₀) (x₀ : T → M₀.F),
      M₀.mass2 = N.mass2 ∧ (∀ τ, mapFiltration φ (hφ Unit) (x₀ τ) = x τ) ∧
        ∀ g τ, a.toFiltration3 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hx : ∀ τ, x τ ∈ Set.range (mapFiltration (N.closureInclusion 𝒰) (closureInclusion_preserves Unit)) := fun τ => by
    rw [FiniteRankModel.range_filtrationMap_eq]
    exact fun α => FiniteRankModel.generated_mem_approxClosure (.gen ⟨(τ, α), rfl⟩)
  choose x₀ hx₀ using hx
  have inv₀ : MatrixDimInvariant x₀ σ := by
    intro g ι κ _ _ t b α
    rw [← closureInclusion_preserves κ, ← closureInclusion_preserves κ,
      dim_matrixSteps_of_hom _ (closureInclusion_preserves Unit), dim_matrixSteps_of_hom _ (closureInclusion_preserves Unit)]
    simpa only [hx₀] using inv g t b α
  have hClosureUniv : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).approxClosure (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ =>
    FiniteRankModel.approxClosure_eq_univ_of_lifts (Set.forall_mem_range.2 fun q =>
      ⟨_, ⟨q, rfl⟩, congrArg (Filtration2.step · q.2) (hx₀ q.1)⟩)
  have hOrbitZero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (FiniteRankModel.isometry_isoTransfer _ _).injective (by rw [hx₀, ho, FiniteRankModel.isoTransfer_zero])
  have hBasepointZero : x₀ o = 0 := by simpa only [one] using hOrbitZero 1
  choose ψ hψ eval_pairing_cancels using fun g => exists_hom_of_matrixDimInvariant inv₀ hBasepointZero hOrbitZero hClosureUniv g
  have hPsiOneEqId : ψ 1 = SubmoduleModel.Hom.id2 _ := FiniteRankModel.hom_ext_of_generates hClosureUniv (eval_pairing_cancels 1) (FiniteRankModel.PreservesDim.id2 _)
    (Set.forall_mem_range.2 fun q => by simp only [hψ, one, SubmoduleModel.Hom.id_app2])
  have hmul : ∀ g h, ψ (g * h) = (ψ g).comp (ψ h) := fun g h =>
    FiniteRankModel.hom_ext_of_generates hClosureUniv (eval_pairing_cancels _) (FiniteRankModel.PreservesDim.comp (eval_pairing_cancels h) (eval_pairing_cancels g))
      (Set.forall_mem_range.2 fun q => by simp only [SubmoduleModel.Hom.comp_app2, hψ, mul])
  exact ⟨N.gen 𝒰, N.closureInclusion 𝒰, closureInclusion_preserves,
    ⟨⟨ψ, fun _ _ _ => by rw [hPsiOneEqId, SubmoduleModel.Hom.id_app2], fun _ _ _ _ _ => by rw [hmul, SubmoduleModel.Hom.comp_app2]⟩,
      eval_pairing_cancels⟩, x₀, closureInclusion_preserves.mass2.symm, hx₀,
    fun g τ => Filtration2.ext (funext fun α => hψ g τ α)⟩
end GroupAction2

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := CoordSpace p ⊕ {φ : CoordDual p // IsAdmissibleForm p φ}

theorem admissible_comp_finitary_inv (g : finitaryGL p) {φ : CoordDual p} (h : IsAdmissibleForm p φ) :
    IsAdmissibleForm p (φ ∘ₗ g.1.symm.toLinearMap) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · simpa using LinearMap.congr_fun h0 (g.1 v)
  · filter_upwards [h.2, hg] with n hn hn'
    simp [g.1.symm_apply_eq.2 hn'.symm, hn]
theorem admissible_smul_iff {c : ZMod p} (hc : c ≠ 0) {φ : CoordDual p} :
    IsAdmissibleForm p (c • φ) ↔ IsAdmissibleForm p φ := by
  simp [IsAdmissibleForm, hc]
theorem admissible_coordForm (i : ℕ) : IsAdmissibleForm p (coordForm2 p i) := by
  refine ⟨fun h => by simpa [coordForm2, e] using LinearMap.congr_fun h (e p i),
    eventually_atTop.2 ⟨i + 1, fun n hn => by
      simp [coordForm2, e, Finsupp.single_apply, show n ≠ i by omega]⟩⟩
theorem admissible_coordForm_zero_add_one : IsAdmissibleForm p (coordForm2 p 0 + coordForm2 p 1) := by
  refine ⟨fun h => by simpa [coordForm2, e, Finsupp.single_apply] using LinearMap.congr_fun h (e p 0),
    eventually_atTop.2 ⟨2, fun n hn => by
      simp [coordForm2, e, Finsupp.single_apply, show n ≠ 0 by omega, show n ≠ 1 by omega]⟩⟩
def Tag.move (g : finitaryGL p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, admissible_comp_finitary_inv g φ.2⟩

private theorem move_one (τ : Tag p) : Tag.move 1 τ = τ := by
  cases τ <;> rfl

private theorem move_mul (g h : finitaryGL p) (τ : Tag p) :
    Tag.move (g * h) τ = Tag.move g (Tag.move h τ) := by
  cases τ <;> rfl

structure FiltrationProfile {N : FiniteRankModel.{0} (PrimeFieldClosure p)} (F : CoordSpace p → N.F) (H : CoordDual p → N.F) : Prop where
  embed_base_eq_zero : F 0 = 0
  inv : MatrixDimInvariant (Sum.elim F fun φ => H φ.1) Tag.move
  F_smul_weight : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul_weight : ∀ (c : ZMod p) φ, c ≠ 0 → IsAdmissibleForm p φ → H (c • φ) = H φ
  mean : (F (e p 0)).mean2 = 0
  of_equiv2 : Filtration2.IsOpposite (F (e p 0)) (H (coordForm2 p 0))
  gram_F_F_eq_zero : pairing2 (F (e p 0)) (F (e p 1)) = 0
  gram_F_H_eq_zero : pairing2 (F (e p 0)) (H (coordForm2 p 1)) = 0
  gram_H_H_eq_zero : pairing2 (H (coordForm2 p 0)) (H (coordForm2 p 1)) = 0
  F_add_box_eq : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  H_add_box_eq : H (coordForm2 p 0 + coordForm2 p 1) ⊞₂ H (coordForm2 p 1) = H (coordForm2 p 0) ⊞₂ H (coordForm2 p 1)

open Classical in
theorem FiltrationProfile.exists_realization3 {N : FiniteRankModel.{0} (PrimeFieldClosure p)} (hN : N.mass2 = 1) {F : CoordSpace p → N.F}
    {H : CoordDual p → N.F} (h : FiltrationProfile F H) :
    ∃ Z : TransportedFamily p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, IsAdmissibleForm p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, j, hj, a, x₀, hm, hx, ha⟩ :=
    @exists_action_of_matrixDimInvariant (PrimeFieldClosure p) _ N (finitaryGL p) (Tag p) _ (Sum.elim F fun φ => H φ.1) Tag.move
      move_one move_mul       h.inv (.inl 0) fun g => by simp [Tag.move, h.embed_base_eq_zero]
  have inj := (FiniteRankModel.isometry_isoTransfer j (hj Unit)).injective
  have I : ∀ τ τ', pairing2 (x₀ τ) (x₀ τ') =
      pairing2 (Sum.elim F (fun φ => H φ.1) τ) (Sum.elim F (fun φ => H φ.1) τ') :=
    fun τ τ' => by rw [← FiniteRankModel.gram_mapFiltration j (hj Unit), hx, hx]
  let X : EquivariantFiltrationPair a :=
    { F := fun d => x₀ (.inl d)
      H := fun ψ => if hψ : IsAdmissibleForm p ψ then x₀ (.inr ⟨ψ, hψ⟩) else 0
      F_equivariant2 := fun g d _ => ha g (.inl d)
      H_equivariant := fun g ψ hψ => by simp only [dif_pos hψ, dif_pos (admissible_comp_finitary_inv g hψ)]; exact ha g _
      F_smul_weight := fun c d hc => inj (by rw [hx, hx]; exact h.F_smul_weight c d hc)
      H_smul_weight := fun c ψ hc => by
        by_cases hψ : IsAdmissibleForm p ψ
        · simp only [dif_pos hψ, dif_pos ((admissible_smul_iff hc).2 hψ)]
          exact inj (by rw [hx, hx]; exact h.H_smul_weight c ψ hc hψ)
        · simp only [dif_neg hψ, dif_neg (mt (admissible_smul_iff hc).1 hψ)]
      mean := by rw [← FiniteRankModel.firstMoment_mapFiltration j (hj Unit), hx]; exact h.mean
      of_equiv2 := by
        simp only [dif_pos (admissible_coordForm 0)]
        rw [← FiniteRankModel.isOpposite_mapFiltration_iff j (hj Unit), hx, hx]; exact h.of_equiv2
      gram_F_F_eq_zero := (I _ _).trans h.gram_F_F_eq_zero
      gram_F_H_eq_zero := by simp only [dif_pos (admissible_coordForm 1)]; exact (I _ _).trans h.gram_F_H_eq_zero
      gram_H_H_eq_zero := by
        simp only [dif_pos (admissible_coordForm 0), dif_pos (admissible_coordForm 1)]
        exact (I _ _).trans h.gram_H_H_eq_zero
      F_add_box_eq := inj (by simp only [FiniteRankModel.isoTransfer_add, hx]; exact h.F_add_box_eq)
      H_add_box_eq := by
        simp only [dif_pos admissible_coordForm_zero_add_one, dif_pos (admissible_coordForm 0), dif_pos (admissible_coordForm 1)]
        exact inj (by simp only [FiniteRankModel.isoTransfer_add, hx]; exact h.H_add_box_eq) }
  have hm₀ : M₀.mass2 = 1 := hm.trans hN
  obtain ⟨B⟩ := PrimeCoordinates.exists_realization3 hm₀ X
  exact ⟨⟨M₀, hm₀, a, X, B, j, hj⟩, fun d hd => (TransportedFamily.F_one_of_ne_zero _ hd).trans (hx (.inl d)),
    fun ψ hψ => (TransportedFamily.H_one_eq _ hψ).trans ((congrArg _ (dif_pos hψ)).trans (hx _))⟩
end AuxiliaryTheory.PrimeCoordinates.InvariantAction
