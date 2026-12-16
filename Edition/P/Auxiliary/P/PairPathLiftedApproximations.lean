/- Reading edition
Studies lifted pair values of paths on disjoint index sets, proving shift monotonicity and
limit bounds, then builds approximating filtrations whose integrated values converge to a
target functional.
-/

module
public import P.Auxiliary.I.IndependentFiltrationTransferPart2
public import P.Auxiliary.L.LimitConstructionInterfacePart2
import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone FiniteRankModel

theorem PartitionPath.AdaptedTo.eq_topPath_of_disjoint {x : PartitionPath CoordSlot} {I I' : Finset CoordSlot} (h : x.AdaptedTo I) (h' : x.AdaptedTo I')
    (hd : Disjoint I I') : x = .zeroPath := by
  funext t
  rw [PartitionPathRenaming.top_path_apply]
  split_ifs with ht
  ·
    refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
    by_cases hn : n ∈ I
    · exact PartitionPathRenaming.agree_off_iff.1 (((h'.neg t ht).le.trans inf_le_right) e) n
        (Finset.disjoint_left.1 hd hn)
    · exact PartitionPathRenaming.agree_off_iff.1 (((h.neg t ht).le.trans inf_le_right) e) n hn
  ·
    refine top_unique fun ω ω' _ => ?_
    let mixedSequence : Config CoordSlot := fun n => if n ∈ I then ω n else ω' n
    have e₁ : agreeOn I ω mixedSequence := PartitionPathRenaming.agree_on_iff.2 fun n hn => by simp [mixedSequence, hn]
    have e₂ : agreeOn I' mixedSequence ω' := PartitionPathRenaming.agree_on_iff.2 fun n hn => by
      simp [mixedSequence, Finset.disjoint_right.1 hd hn]
    exact (x t).iseqv.trans (h.pos t (not_le.1 ht) e₁) (h'.pos t (not_le.1 ht) e₂)

theorem PartitionPath.agreeOn_path_ne_topPath {I : Finset CoordSlot} (hI : I.Nonempty) : PartitionPath.F (agreeOn I) ≠ .zeroPath := by
  intro h
  have e := congrFun h 1
  norm_num [PartitionPath.zeroPath, PartitionPath.F] at e
  obtain ⟨n, hn⟩ := hI
  have two := SizedIndex.two_le n
  let ω : Config CoordSlot := fun k => ⟨0, by have := SizedIndex.two_le k; omega⟩
  let ω' : Config CoordSlot := Function.update ω n ⟨1, by omega⟩
  have : agreeOn I ω ω' := e.ge (by trivial)
  have := congrArg Fin.val (PartitionPathRenaming.agree_on_iff.1 this n hn)
  simp [ω', ω] at this
  omega

namespace PointModel
variable (m : PointModel CoordSlot)

abbrev cmFieldPropertiesProof (I : Finset CoordSlot) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | SubmoduleModel.Generated (supportedSteps PartitionPath.IsPosAdapted m.F I) ι S}
abbrev top (I : Finset CoordSlot) : m.M.F := m.F (.F (agreeOn I))

variable {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot}
theorem steps_generated_of_adapted (hx : x.IsPosAdapted) (h : x.AdaptedTo I) : StepsIn (m.cmFieldPropertiesProof I) (m.F x) :=
  fun a => SubmoduleModel.Generated.gen ⟨x, a, hx, h, rfl⟩
theorem top_steps_generated (I : Finset CoordSlot) : StepsIn (m.cmFieldPropertiesProof I) (m.top I) :=
  m.steps_generated_of_adapted (PartitionPath.admissible_F le_rfl) (PartitionPath.supported_F le_rfl)
theorem degree_top_eq_zero (I : Finset CoordSlot) : (m.top I).mean2 = 0 :=
  ((GaussianStepIntersections.normalized_model_identities m.mass chainClosure_importedChain m.normal).2.1 _ (PartitionPath.admissible_F le_rfl)).1
theorem top_singleton_mass_eq_zero (hI : I.Nonempty) (a : ℝ) : (m.top I).extendedGroupLaw {a} = 0 :=
  m.rep.law_singleton_zero chainClosure_importedChain m.transform_limit_bound (PartitionPath.admissible_F le_rfl) (PartitionPath.agreeOn_path_ne_topPath hI) a
theorem map_lift_topPath (I : Finset CoordSlot) (ϱ : ℝ≥0) : m.F (PartitionPath.zeroPath.lift ϱ I) = ϱ • m.top I := by
  rw [m.map_lift_eq_box chainClosure_importedChain.zero PartitionPath.topPath_adapted ϱ,
    (GaussianStepIntersections.normalized_model_identities m.mass chainClosure_importedChain m.normal).1, MetricCone.box_zero]
theorem smul_top_box_lift (h : x.AdaptedTo I) {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) (hc : (x.lift ϱ I).IsPosAdapted) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_lift ϱ τ]
  exact (m.map_lift_eq_box hc (h.lift hGammaLe10) τ).symm

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → PartitionPath CoordSlot) (β : κ → ℝ)

def liftedPairValue (I I' : Finset CoordSlot) (ϱ secondWeight : ℝ) : ℝ :=
  integratedStepDimension v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift secondWeight I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem liftedPairValue_comm (ϱ secondWeight : ℝ) : m.liftedPairValue v y y' β I I' ϱ secondWeight = m.liftedPairValue v y' y β I' I secondWeight ϱ :=
  congrArg (fun z => integratedStepDimension v z β) (funext fun _ => MetricCone.box_comm _ _)

variable {v y y'} (hWitness : HasStandardBasisColumns v) (hd : Disjoint I I') (hy : ∀ i, (y i).AdaptedTo I) (hy' : ∀ i, (y' i).AdaptedTo I')
  {threshold12 : ℝ} (h₀ : 0 ≤ threshold12) (ch : ∀ ϱ ≥ threshold12, ∀ i, ((y i).lift ϱ I).IsPosAdapted) (ch' : ∀ ϱ ≥ threshold12, ∀ i, ((y' i).lift ϱ I').IsPosAdapted)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem liftedPairValue_diag_eq_scheme {ϱ : ℝ} (hGammaLe10 : threshold12 ≤ ϱ) : m.liftedPairValue v y y' β I I' ϱ ϱ =
    integratedColumnDimension m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : PathScheme CoordSlot ρ κ).mapPaths (PartitionPath.lift ϱ (I ∪ I'))) := by
  have hRhoNonneg := h₀.trans hGammaLe10
  rw [liftedPairValue, integrated_column_dimension_eq_integral]
  refine congrArg (fun z => integratedStepDimension v z β) (funext fun i => ?_)
  show _ = m.F (((y i).add (y' i)).lift ϱ (I ∪ I'))
  rw [PartitionPath.lift_add_of_disjoint (hy i) (hy' i) hd hRhoNonneg,
    m.add I I' _ _ (ch ϱ hGammaLe10 i) (ch' ϱ hGammaLe10 i) ((hy i).lift hRhoNonneg) ((hy' i).lift hRhoNonneg) hd]

omit [DecidableEq ρ] [Fintype κ] in
private theorem liftedPairValue_add_eq_box_top {ϱ secondWeight : ℝ} (hGammaLe10 : threshold12 ≤ ϱ) (hRhoLe9 : threshold12 ≤ secondWeight) (τ : ℝ≥0) :
    m.liftedPairValue v y y' β I I' (ϱ + τ) secondWeight =
      integratedStepDimension v (fun i => τ • m.top I ⊞₂ (m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift secondWeight I'))) β := by
  have hRhoNonneg := h₀.trans hGammaLe10
  rw [liftedPairValue]
  refine congrArg (fun z => integratedStepDimension v z β) (funext fun i => ?_)
  rw [← m.smul_top_box_lift (hy i) hRhoNonneg (ch ϱ hGammaLe10 i) τ]
  exact FiniteRankModel.Indep.box_add_assoc (fun S hS T hT => m.prod I I' hd S T hS hT)
    (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _)
    ((m.top_steps_generated I).smul (SubmoduleModel.closed_generated _) τ)
    (m.steps_generated_of_adapted (ch ϱ hGammaLe10 i) ((hy i).lift hRhoNonneg))
    (m.steps_generated_of_adapted (ch' secondWeight hRhoLe9 i) ((hy' i).lift (h₀.trans hRhoLe9)))

include hWitness
theorem liftedPairValue_antitone_left {ϱ σ secondWeight : ℝ} (hGammaLe10 : threshold12 ≤ ϱ) (hσ : ϱ ≤ σ) (hRhoLe9 : threshold12 ≤ secondWeight) :
    m.liftedPairValue v y y' β I I' σ secondWeight ≤ m.liftedPairValue v y y' β I I' ϱ secondWeight := by
  obtain ⟨τ, rfl⟩ : ∃ τ : ℝ≥0, σ = ϱ + τ := ⟨(σ - ϱ).toNNReal, by rw [Real.coe_toNNReal _ (sub_nonneg.2 hσ), add_sub_cancel]⟩
  have add := liftedPairValue_add_eq_box_top m (v := v) β hd hy hy' h₀ ch ch' hGammaLe10 hRhoLe9
  have addition_formula_levelTheta := add 0
  rw [NNReal.coe_zero, add_zero] at addition_formula_levelTheta
  rw [add, addition_formula_levelTheta]
  exact antitone_profileIntegral_scaled_add m.mass hWitness (m.degree_top_eq_zero I) _ β (zero_le : 0 ≤ τ)

theorem diag_limit_le_liftedPairValue {L : ℝ} (lim : Tendsto (fun ϱ => m.liftedPairValue v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ secondWeight : ℝ}
    (hGammaLe10 : threshold12 ≤ ϱ) (hRhoLe9 : threshold12 ≤ secondWeight) : L ≤ m.liftedPairValue v y y' β I I' ϱ secondWeight := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop secondWeight] with s h₁ h₂
  calc _ ≤ m.liftedPairValue v y y' β I I' ϱ s :=
        liftedPairValue_antitone_left m β hWitness hd hy hy' h₀ ch ch' hGammaLe10 h₁ (hRhoLe9.trans h₂)
    _ ≤ _ := by
        simpa only [liftedPairValue_comm m v y'] using liftedPairValue_antitone_left m β hWitness hd.symm hy' hy h₀ ch' ch hRhoLe9 h₂ hGammaLe10

theorem approx_pair_value_mem_Icc {L : ℝ} (lim : Tendsto (fun ϱ => m.liftedPairValue v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (hGammaLe10 : threshold12 ≤ ϱ) {η : ℝ} (B : IndependentTransfer (m.cmFieldPropertiesProof I) (m.cmFieldPropertiesProof I') (m.top I) (m.top I') ϱ η) :
    integratedStepDimension v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.liftedPairValue v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have hLiftedChoice := fun i => m.steps_generated_of_adapted (ch ϱ hGammaLe10 i) ((hy i).lift ϱ.2)
  have hLiftedAltChoice := fun i => m.steps_generated_of_adapted (ch' ϱ hGammaLe10 i) ((hy' i).lift ϱ.2)
  have up : ∀ τ : ℝ≥0, threshold12 ≤ ϱ + τ := fun τ => le_add_of_le_of_nonneg hGammaLe10 τ.2
  refine ⟨B.lower hWitness _ _ β hLiftedChoice hLiftedAltChoice (fun σ i => ?_) L (fun τ σ => ?_), B.upper hWitness _ _ β hLiftedChoice hLiftedAltChoice⟩
  · convert m.steps_generated_of_adapted (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ))) using 1
    exact m.smul_top_box_lift (hy' i) ϱ.2 (ch' ϱ hGammaLe10 i) σ
  · convert diag_limit_le_liftedPairValue m β hWitness hd hy hy' h₀ ch ch' lim (up τ) (up σ) using 1
    exact congrArg (fun z => integratedStepDimension v z β) (funext fun i => congrArg₂ MetricCone.box
      (m.smul_top_box_lift (hy i) ϱ.2 (ch ϱ hGammaLe10 i) τ) (m.smul_top_box_lift (hy' i) ϱ.2 (ch' ϱ hGammaLe10 i) σ))
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : IndependentTransfer (m.cmFieldPropertiesProof I) (m.cmFieldPropertiesProof I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : PartitionPath CoordSlot) : B.N.F :=
  if x = .zeroPath then 0 else if x.AdaptedTo I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem zero_approximation : approx B .zeroPath = 0 := by
  simp [approx]

theorem approx_steps_left (h : x.AdaptedTo I) (hc : (x.lift ϱ I).IsPosAdapted) : StepsIn B.𝒱 (approx B x) := by
  unfold approx
  split_ifs
  · exact StepsIn.topPath B.closed
  · exact B.steps _ (m.steps_generated_of_adapted hc (h.lift ϱ.2))

theorem approx_steps_right (hd : Disjoint I I') (h : x.AdaptedTo I') (hc : (x.lift ϱ I').IsPosAdapted) :
    StepsIn B.targetSteps2 (approx B x) := by
  unfold approx
  split_ifs with h0 h1
  · exact StepsIn.topPath B.closed'
  · exact absurd (h1.eq_topPath_of_disjoint h hd) h0
  · exact B.steps' _ (m.steps_generated_of_adapted hc (h.lift ϱ.2))

open Classical in
theorem dist_approx_pair_le (x : PartitionPath CoordSlot) :
    dist (approx B x) (B.G (m.F ((if x.AdaptedTo I then x else .zeroPath).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.AdaptedTo I then .zeroPath else x).lift ϱ I'))) ≤ 2 * η := by
  have hEtaNonneg : 0 ≤ η := (dist_nonneg).trans B.small
  unfold approx
  by_cases h0 : x = .zeroPath
  ·
    subst h0
    simp only [ite_self, m.map_lift_topPath]
    have := MetricCone.dist_box_eq_of_compatible (0 : B.N.F) 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [MetricCone.box_zero, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    exact this.trans ((add_le_add B.small B.target_small).trans_eq (two_mul η).symm)
  · by_cases h : x.AdaptedTo I
    · simp only [h0, h, ite_false, ite_true, m.map_lift_topPath, MetricCone.dist_self_box]
      linarith [B.target_small]
    · simp only [h0, h, ite_false, m.map_lift_topPath, MetricCone.box_comm (B.G _), MetricCone.dist_self_box]
      linarith [B.small]

theorem tendstoFunctional.tendsto_approx_scheme_value {J : Functional CoordSlot} (hIndexJ : m.tendstoFunctional J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, IndependentTransfer (m.cmFieldPropertiesProof I) (m.cmFieldPropertiesProof I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme CoordSlot ρ κ)
    (hs : s.IsStandard fun x => x.AdaptedTo I ∨ x.AdaptedTo I') :
    Tendsto (fun n => integratedColumnDimension (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨hx, hWitness⟩ := hs
  let y : κ → PartitionPath CoordSlot := fun i => if (s.x i).AdaptedTo I then s.x i else .zeroPath
  let y' : κ → PartitionPath CoordSlot := fun i => if (s.x i).AdaptedTo I then .zeroPath else s.x i
  have hy : ∀ i, (y i).AdaptedTo I := fun i => by
    by_cases h : (s.x i).AdaptedTo I <;> simp [y, h, PartitionPath.topPath_adapted]
  have hy' : ∀ i, (y' i).AdaptedTo I' := fun i => by
    by_cases h : (s.x i).AdaptedTo I <;> simp [y', h, PartitionPath.topPath_adapted, (hx i).resolve_left]
  have hsum : ∀ i, (y i).add (y' i) = s.x i := fun i => by
    by_cases h : (s.x i).AdaptedTo I <;> simp [y, y', h, PartitionPath.add_zero2, PartitionPath.add_comm' PartitionPath.zeroPath]
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_all.2 fun i => (hy i).eventually_admissible_lift).and
    ((eventually_all.2 fun i => (hy' i).eventually_admissible_lift).and (eventually_ge_atTop 0)))
  have h₀ := (ha a le_rfl).2.2
  have ch := fun ϱ h => (ha ϱ h).1
  have ch' := fun ϱ h => (ha ϱ h).2.1
  have lim : Tendsto (fun ϱ => m.liftedPairValue s.v y y' s.β I I' ϱ ϱ) atTop (𝓝 (J s)) := by
    refine (hIndexJ s (I ∪ I') ⟨fun i => (hx i).elim (⟨I, ·⟩) (⟨I', ·⟩), hWitness⟩ fun i => (hx i).elim
      (·.mono2 Finset.subset_union_left) (·.mono2 Finset.subset_union_right)).congr' ?_
    filter_upwards [eventually_ge_atTop a] with ϱ hGammaLe10
    rw [liftedPairValue_diag_eq_scheme m s.β hd hy hy' h₀ ch ch' hGammaLe10]
    simp only [hsum]
  have err (n : ℕ) : |integratedColumnDimension (approx (B n)) s - integratedStepDimension s.v (fun i =>
      (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂ (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) s.β|
      ≤ Fintype.card κ * (2 * (1 / ((n : ℝ) + 1))) := by
    rw [integrated_column_dimension_eq_integral]
    refine (abs_column_integral_sub_le_sum_dist (B n).mass hWitness _ _ s.β).trans
      ((Finset.sum_le_sum fun i _ => dist_approx_pair_le (B n) (s.x i)).trans ?_)
    simp
  have e : Tendsto (fun n : ℕ => (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * Fintype.card ρ + 2 * Fintype.card κ : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => J s - (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (h := fun n : ℕ => m.liftedPairValue s.v y y' s.β I I' ((n : ℝ≥0) : ℝ) ((n : ℝ≥0) : ℝ) +
      (2 * Fintype.card ρ + 2 * Fintype.card κ) * (1 / ((n : ℝ) + 1)))
    (by simpa using tendsto_const_nhds.sub e)
    (by simpa [Function.comp_def] using (lim.comp tendsto_natCast_atTop_atTop).add e) ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    have b := approx_pair_value_mem_Icc m s.β hWitness hd hy hy' h₀ ch ch' lim (by simpa using Nat.ceil_le.1 hn) (B n)
    have c := abs_le.1 (err n)
    linarith [b.1, b.2, c.1, c.2]

end PointModel
end AuxiliaryTheory
