/- Reading edition
Constructs an additive map modulo q from integer basis images, proves surjectivity under
right invertibility, and establishes centered norm invariance under actions and reduction.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2
import P.Arithmetic.N.NearFixednessUnderLabelSymmetry
import P.Arithmetic.R.RenamingConjugationAndScalingLaws
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

private theorem norm_from_zero_centered_action {K : Type} [Field K] (W : EquivariantModel K) (g : finiteRenamingGroup) (z : W.M.F) :
    norm2 (W.actOn g z).centerByFirstMoment = norm2 z.centerByFirstMoment := by
  have e : (W.actOn g z).centerByFirstMoment = W.actOn g z.centerByFirstMoment := by rw [Filtration2.centerByFirstMoment, W.firstMoment_actOn]; rfl
  rw [e, MetricCone.norm2, MetricCone.norm2, ← (W.isometry_actOn g).dist_eq z.centerByFirstMoment 0, W.actOn_zero]

private theorem dist_modularAction_le {K : Type} [Field K] (W : EquivariantModel K) (g : finiteRenamingGroup) (z : W.M.F) :
    dist z (W.actOn g z) ≤ 2 * norm2 z.centerByFirstMoment := by
  have e : dist z (W.actOn g z) = dist z.centerByFirstMoment (W.actOn g z.centerByFirstMoment) := by
    rw [← Filtration2.dist_translate_translate z (W.actOn g z) (-z.firstMoment)]
    rfl
  have e0 : dist 0 (W.actOn g z.centerByFirstMoment) = norm2 z.centerByFirstMoment := by
    rw [← W.actOn_zero g, (W.isometry_actOn g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.centerByFirstMoment (W.actOn g z.centerByFirstMoment) ≤ dist z.centerByFirstMoment 0 + dist 0 (W.actOn g z.centerByFirstMoment) := dist_triangle _ _ _
    _ = 2 * norm2 z.centerByFirstMoment := by rw [e0, two_mul]; rfl

private theorem reduce_centered_norm {A : LocalExpansionData} (P : A.pairConsistencyIndicator) (y : A.M.F) :
    norm2 (A.reduceFiltration P y).centerByFirstMoment = norm2 y.centerByFirstMoment := by
  change norm2 ((A.reduceFiltration P y).translate2 (-(A.reduceFiltration P y).firstMoment)) = norm2 (y.translate2 (-y.firstMoment))
  rw [LocalExpansionData.degree_reduce, ← LocalExpansionData.reduce_translate, LocalExpansionData.norm_reduce]

private def modularAddHom {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem modularAddHom_intCast {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    modularAddHom q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have hWitness : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [hWitness]
  simp [modularAddHom, Finset.sum_apply]

private theorem modularAddHom_surjective {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : IsRightInvertible ψ) : Function.Surjective (modularAddHom q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, hWitness⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [modularAddHom_intCast q hψ.1, hWitness]
  exact funext hk

theorem modular_input_estimates : ModularInputReduction := by
  intro hM hT hInput A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, scaleBound, hComponent, hComponentAux, -⟩ :=
    ArithmeticCore.E.witt_coordinate_laws
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP hWP E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP hWP
    exact ⟨S.point2 w a P E, fun g hg => (hInput S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · change (A.upper_companion P).actOn g (u ⊞₂ u') = u ⊞₂ u'
      rw [EquivariantModel.actOn_add]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have hModAux := MetricCone.dist_box_le_add_dist (A.reduceFiltration P y) (A.reduceFiltration P y') u u'
      have hDistTriangle := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨Filtration2.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := ArithmeticCore.E.HasBoundedFibers.isWindowWeight.HasLabelSymmetry.filtration_map_comp
        (⟨((A.upper_companion P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.upper_companion P).M.Sub Unit →o (A.upper_companion P).M.Sub Unit) ((A.upper_companion P).hActDim g Unit)
        (((A.upper_companion P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (Filtration2.comp φ hφ) (hu g hg))
    · have e1 : A.reduceFiltration P (Filtration2.comp φ hφ y) = Filtration2.comp φ hφ (A.reduceFiltration P y) :=
        ArithmeticCore.E.HasBoundedFibers.isWindowWeight.HasLabelSymmetry.filtration_map_comp (A.reduce2 P) (A.dim_red P) (A.reduction_top P) hφ
          hL.continuous y
      rw [e1]
      refine ((Filtration2.lipschitz_comp hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have hScaleApplied := scaleBound _ (renameFamily2 g F) (map_mem2 φ F) _ p p' (hComponent _ F E p hE hloc g) hoff
    have hComponentApplied := hComponentAux _ (map_mem2 φ F) (fun α => rename2 g (E α)) (p + p') F (modularAddHom _ ψ) hScaleApplied
      (modularAddHom_surjective _ hψ) fun ω => by
        rw [modularAddHom_intCast _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => map_mem2 φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ hComponentApplied
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change modularAddHom _ ψ (fun α => rename2 g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          modularAddHom _ ψ (fun α => rename2 g (E α) ω) β
        refine congrArg (fun v => modularAddHom _ ψ v β) (funext fun α => ?_)
        exact congrFun ((ArithmeticCore.E.InfiniteDepthScaling.rename_conjugate_rename g h (E α)).trans (congrArg (rename2 g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.reduceFiltration P (g⁻¹ • y) = g⁻¹ • A.reduceFiltration P y from LocalExpansionData.reduce_action P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y := LocalExpansionData.reduce_action P g y
    have hd' : dist (g • A.reduceFiltration P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => rename2 g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, rename2 (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [rename2] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := dist_modularAction_le (A.upper_companion P) g' (g • A.reduceFiltration P y)
      rw [show (A.upper_companion P).actOn g' (g • A.reduceFiltration P y) = g' • g • A.reduceFiltration P y from rfl] at hz
      have hc : norm2 (g • A.reduceFiltration P y).centerByFirstMoment = norm2 y.centerByFirstMoment :=
        (norm_from_zero_centered_action (A.upper_companion P) g (A.reduceFiltration P y)).trans (reduce_centered_norm P y)
      have h1 := dist_triangle4 (g • u) (g • A.reduceFiltration P y) (g' • g • A.reduceFiltration P y) (g' • g • u)
      have h2 : dist (g' • g • A.reduceFiltration P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end ArithmeticCore.NumberFields.SlopeEstimates
