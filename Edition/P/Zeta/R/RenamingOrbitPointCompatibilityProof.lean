/- Reading edition
Shows renamings preserve controlled approximations and fix certain lifted coordinates,
then proves renamed swapped orbit points match those for the lifted generator action.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.Zeta.O.OrbitPointsFromWordEstimates
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations
public import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions

@[expose] public section

open Filter
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace OrbitPointRenamingOfApproximation

open OrbitPointsOfWordEstimates

theorem controlled_smul {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} (h : finiteRenamingGroup) {x y : W.M.F} {c : ℝ}
    (hn : ControlledApprox x y c) : ControlledApprox (h • x) (h • y) c :=
  (approx_mapFilt_iff (W.hActDim h)).2 hn


theorem pow_smul_basis_renaming_of_mem_support {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : finiteRenamingGroup} {g : LinearGroup p m} {i k c : ℕ} {w : WittCoordinateVector p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : modularAction g (hyp 1 0) = hyp 1 0) (hgi : g.1 (basisVector k) i = 0)
    (hRenameEq3 : rename2 h (coordForm ι (basisVector k : LevelVector p m)) = coordForm ι (g.1 (basisVector k))) :
    let a : LevelVector p m := (p : ZMod (p ^ (m + 1))) ^ c • basisVector k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ rename2 h (coordForm ι a) = coordForm ι (g.1 a) := by
  intro a
  have hKNeZero : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm hKNeZero), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact generator_apply_zero_of_mem_hyperplane hH (off 0 (Ne.symm hKNeZero))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, coordForm, PrimeCoordinates.linear_form_smul]
    funext ω
    have e := congrFun hRenameEq3 ω
    simp only [rename2, Function.comp_apply, coordForm] at e ⊢
    rw [e]

end OrbitPointRenamingOfApproximation

open OrbitPointRenamingOfApproximation OrbitPointsOfWordEstimates in
theorem orbit_point_renaming_of_approximation : OrbitPointRenamingOfApproximation := by
  intro lim cmFieldProof hLimAux hz hzAux p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs hiBound hw0 hwi hg0 hH
    hFiberEstimate4 hMap hfix
  obtain ⟨u, hu, huw⟩ := cmFieldProof p m w
  have hUProps : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      rename2 h (coordForm ι l.1) = coordForm ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact pow_smul_basis_renaming_of_mem_support hw0 hwi hk hH (hFiberEstimate4 k hk).1 (hFiberEstimate4 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have hUZero : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (hUProps y hy).2.2.1
  have hc' : (wordSum u').CompatibleOrder (m + 1) (liftedGeneratorAction g w) :=
    compatible_order_trans2 (compatible_order_symm (lifted_action_word_sum_congr g u)) (lifted_generator_action_congr g huw)
  have step : ∀ E, h • mapFilt hφ (X.a s • X.scale2 E (inverseFrobeniusWord E u)) = mapFilt hφ (X.a s • X.scale2 E (inverseFrobeniusWord E u')) :=
    fun E => by
      have e := hLimAux hz hzAux p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E (inverseFrobeniusWord E u) hs hiBound
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact hUProps y hy) hMap hfix
      rw [e]
      simp [u', inverseFrobeniusWord, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (hUProps l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (liftedGeneratorAction g w) hUZero hc'
  have t₁ : IsControlledLimit p (fun E => mapFilt hφ (X.a s • X.scale2 E (inverseFrobeniusWord E u'))) (h • mapFilt hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact controlled_smul h ((approx_mapFilt_iff hφ).2 (hE.smul _))⟩
  have t₂ : IsControlledLimit p (fun E => mapFilt hφ (X.a s • X.scale2 E (inverseFrobeniusWord E u')))
      (mapFilt hφ (X.a s • O.pt (liftedGeneratorAction g w))) :=
    ⟨c₂, h₂.mono fun E hE => (approx_mapFilt_iff hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
