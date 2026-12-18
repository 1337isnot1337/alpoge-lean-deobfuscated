/- Reading edition
Under m.tendstoFunctional J and IndependentTransfer, antitone liftedPairValue gives
approx values → J s for standard schemes with paths adapted to disjoint I or I'.
-/

module

public import P.Auxiliary.I.IndependentFiltrationTransfer
public import P.Auxiliary.L.LimitConstructionInterface
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone FiniteRankModel

theorem PartitionPath.AdaptedTo.eq_zeroPath_of_disjoint {x : PartitionPath CoordSlot} {I I' : Finset CoordSlot} (h : x.AdaptedTo I) (h' : x.AdaptedTo I')
    (hd : Disjoint I I') : x = .zeroPath := by
  have h₀ := h.inter2 h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [PartitionPathRenaming.zero_path_apply]
  split_ifs with ht
  · rw [h₀.neg t ht, PartitionPathRenaming.agree_off_empty, inf_bot_eq]
  · exact top_unique (PartitionPathRenaming.agree_on_empty.ge.trans (h₀.pos t (not_le.1 ht)))

theorem PartitionPath.agreeOn_path_ne_zeroPath {I : Finset CoordSlot} (hI : I.Nonempty) : PartitionPath.F (agreeOn I) ≠ .zeroPath := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : agreeOn I = ⊤ := by simpa [PartitionPath.F, PartitionPath.zeroPath, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : agreeOn I (fun _ => 0) fun k => ⟨1, SizedIndex.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using PartitionPathRenaming.agree_on_iff.1 h₂ n hn

namespace PointModel
variable (m : PointModel CoordSlot)

abbrev generatedSupportedSubobjects (I : Finset CoordSlot) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | SubmoduleModel.Generated (supportedSteps PartitionPath.IsPosAdapted m.F I) ι S}
abbrev top (I : Finset CoordSlot) : m.M.F := m.F (.F (agreeOn I))

variable {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot}
theorem steps_generated_of_adapted (hx : x.IsPosAdapted) (h : x.AdaptedTo I) : StepsIn (m.generatedSupportedSubobjects I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem top_steps_generated (I : Finset CoordSlot) : StepsIn (m.generatedSupportedSubobjects I) (m.top I) :=
  m.steps_generated_of_adapted (PartitionPath.admissible_F le_rfl) (PartitionPath.supported_F le_rfl)
theorem firstMoment_top_eq_zero (I : Finset CoordSlot) : (m.top I).firstMoment = 0 :=
  (m.rep.firstMoment_eq_zero_and_norm_eq admissible_chain_closure m.isModel (PartitionPath.admissible_F le_rfl)).1
theorem top_singleton_mass_eq_zero (hI : I.Nonempty) (a : ℝ) : (m.top I).marginalMeasure {a} = 0 :=
  m.rep.law_singleton_zero admissible_chain_closure m.isModel (PartitionPath.admissible_F le_rfl) (PartitionPath.agreeOn_path_ne_zeroPath hI) a
theorem map_lift_zeroPath (I : Finset CoordSlot) (ϱ : ℝ≥0) : m.F (PartitionPath.zeroPath.lift ϱ I) = ϱ • m.top I := by
  rw [m.map_lift_eq_box admissible_chain_closure.zero PartitionPath.supported_zero, m.rep.zero, box_zero]
theorem smul_top_box_lift (h : x.AdaptedTo I) {ϱ : ℝ} (hRhoNonneg : 0 ≤ ϱ) (hc : (x.lift ϱ I).IsPosAdapted) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_lift, m.map_lift_eq_box hc (h.lift hRhoNonneg)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → PartitionPath CoordSlot) (β : κ → ℝ)

def liftedPairValue (I I' : Finset CoordSlot) (ϱ secondWeight : ℝ) : ℝ :=
  integratedStepDimension v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift secondWeight I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem liftedPairValue_comm (ϱ secondWeight : ℝ) : m.liftedPairValue v y y' β I I' ϱ secondWeight = m.liftedPairValue v y' y β I' I secondWeight ϱ := by
  simp only [liftedPairValue, box_comm (m.F ((y _).lift ϱ I))]

variable {v y y'} (hWitness : HasStandardBasisColumns v) (hd : Disjoint I I') (hy : ∀ i, (y i).AdaptedTo I) (hy' : ∀ i, (y' i).AdaptedTo I')
  {rhoMin : ℝ} (h₀ : 0 ≤ rhoMin) (ch : ∀ ϱ ≥ rhoMin, ∀ i, ((y i).lift ϱ I).IsPosAdapted) (ch' : ∀ ϱ ≥ rhoMin, ∀ i, ((y' i).lift ϱ I').IsPosAdapted)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem liftedPairValue_diag_eq_scheme {ϱ : ℝ} (hRhoMinLeRho : rhoMin ≤ ϱ) : m.liftedPairValue v y y' β I I' ϱ ϱ =
    integratedColumnDimension m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : PathScheme CoordSlot ρ κ).mapPaths (PartitionPath.lift ϱ (I ∪ I'))) := by
  rw [integrated_column_dimension_eq_integral, liftedPairValue]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ hRhoMinLeRho i) (ch' ϱ hRhoMinLeRho i) ((hy i).lift (h₀.trans hRhoMinLeRho)) ((hy' i).lift (h₀.trans hRhoMinLeRho)) hd,
    ← PartitionPath.lift_add_of_disjoint (hy i) (hy' i) hd (h₀.trans hRhoMinLeRho)]
  rfl

include hWitness
theorem liftedPairValue_antitone_left {ϱ σ secondWeight : ℝ} (hRhoMinLeRho : rhoMin ≤ ϱ) (hσ : ϱ ≤ σ) (hSecondGeMin : rhoMin ≤ secondWeight) :
    m.liftedPairValue v y y' β I I' σ secondWeight ≤ m.liftedPairValue v y y' β I I' ϱ secondWeight := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := profileIntegral_add_left_le m.mass hWitness (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift secondWeight I')) β
  rw [Filtration2.firstMoment_smul, firstMoment_top_eq_zero, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [liftedPairValue]
  congr 1
  funext i
  rw [← m.smul_top_box_lift (hy i) (h₀.trans hRhoMinLeRho) (ch ϱ hRhoMinLeRho i)]
  exact Indep.box_assoc_of_compatible (m.prod.indep_of_disjoint hd) (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _)
    ((m.top_steps_generated I).smul (SubmoduleModel.closed_generated _) τ) (m.steps_generated_of_adapted (ch ϱ hRhoMinLeRho i) ((hy i).lift (h₀.trans hRhoMinLeRho)))
    (m.steps_generated_of_adapted (ch' secondWeight hSecondGeMin i) ((hy' i).lift (h₀.trans hSecondGeMin)))

theorem diag_limit_le_liftedPairValue {L : ℝ} (lim : Tendsto (fun ϱ => m.liftedPairValue v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ secondWeight : ℝ}
    (hRhoMinLeRho : rhoMin ≤ ϱ) (hSecondGeMin : rhoMin ≤ secondWeight) : L ≤ m.liftedPairValue v y y' β I I' ϱ secondWeight := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop secondWeight] with σ h h'
  refine (m.liftedPairValue_antitone_left β hWitness hd hy hy' h₀ ch ch' hRhoMinLeRho h (hSecondGeMin.trans h')).trans ?_
  rw [liftedPairValue_comm, m.liftedPairValue_comm v y]
  exact m.liftedPairValue_antitone_left β hWitness hd.symm hy' hy h₀ ch' ch hSecondGeMin h' hRhoMinLeRho

theorem approx_pair_value_mem_Icc {L : ℝ} (lim : Tendsto (fun ϱ => m.liftedPairValue v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (hRhoMinLeRho : rhoMin ≤ ϱ) {η : ℝ} (B : IndependentTransfer (m.generatedSupportedSubobjects I) (m.generatedSupportedSubobjects I') (m.top I) (m.top I') ϱ η) :
    integratedStepDimension v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.liftedPairValue v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.steps_generated_of_adapted (ch ϱ hRhoMinLeRho i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.steps_generated_of_adapted (ch' ϱ hRhoMinLeRho i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, rhoMin ≤ ϱ + σ := fun σ => hRhoMinLeRho.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower hWitness _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper hWitness _ _ β s s'⟩
  · rw [m.smul_top_box_lift (hy' i) ϱ.coe_nonneg (ch' ϱ hRhoMinLeRho i)]
    exact m.steps_generated_of_adapted (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.smul_top_box_lift (hy i) ϱ.coe_nonneg (ch ϱ hRhoMinLeRho i),
      fun i => m.smul_top_box_lift (hy' i) ϱ.coe_nonneg (ch' ϱ hRhoMinLeRho i)]
    exact m.diag_limit_le_liftedPairValue β hWitness hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : IndependentTransfer (m.generatedSupportedSubobjects I) (m.generatedSupportedSubobjects I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : PartitionPath CoordSlot) : B.N.F :=
  if x = .zeroPath then 0 else if x.AdaptedTo I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem approx_zeroPath : approx B .zeroPath = 0 := ite_eq_left rfl

theorem approx_steps_left (h : x.AdaptedTo I) (hc : (x.lift ϱ I).IsPosAdapted) : StepsIn B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.zero_filtration B.closed, B.steps _ (m.steps_generated_of_adapted hc (h.lift ϱ.coe_nonneg))]

theorem approx_steps_right (hd : Disjoint I I') (h : x.AdaptedTo I') (hc : (x.lift ϱ I').IsPosAdapted) :
    StepsIn B.secondFamily (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.zero_filtration B.closed', absurd (h₁.eq_zeroPath_of_disjoint h hd) h₀,
    B.steps' _ (m.steps_generated_of_adapted hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem dist_approx_pair_le (x : PartitionPath CoordSlot) :
    dist (approx B x) (B.G (m.F ((if x.AdaptedTo I then x else .zeroPath).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.AdaptedTo I then .zeroPath else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.smallPrime
  have h₃ := (normOf_nonneg _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := dist_box_le_add_dist 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [box_zero, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [map_lift_zeroPath, map_lift_zeroPath]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ PartitionPath.supported_zero) h
  · rw [map_lift_zeroPath, dist_self_box]; linarith
  · rw [map_lift_zeroPath, box_comm, dist_self_box]; linarith

theorem tendstoFunctional.tendsto_approx_scheme_value {J : Functional CoordSlot} (hTendstoJ : m.tendstoFunctional J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, IndependentTransfer (m.generatedSupportedSubobjects I) (m.generatedSupportedSubobjects I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme CoordSlot ρ κ)
    (hs : s.IsStandard fun x => x.AdaptedTo I ∨ x.AdaptedTo I') :
    Tendsto (fun n => integratedColumnDimension (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have hWitness : HasStandardBasisColumns v := hs.2
  set y : κ → PartitionPath CoordSlot := fun i => if (x i).AdaptedTo I then x i else .zeroPath with hy₀
  set y' : κ → PartitionPath CoordSlot := fun i => if (x i).AdaptedTo I then .zeroPath else x i with hy2Def
  have hy : ∀ i, (y i).AdaptedTo I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, PartitionPath.supported_zero]
  have hy' : ∀ i, (y' i).AdaptedTo I' := fun i => by
    simp only [hy2Def]; split_ifs with h
    exacts [PartitionPath.supported_zero, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, hy2Def]; split_ifs
    exacts [PartitionPath.add_zero2 _, (PartitionPath.add_comm' _ _).trans (PartitionPath.add_zero2 _)]
  have on : PathScheme.AllPathsAdaptedTo ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨rhoMin, hRho2⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).eventually_admissible_lift).and
      (eventually_all.2 fun i => (hy' i).eventually_admissible_lift)))
  have h₀ := (hRho2 rhoMin le_rfl).1
  have ch := fun ϱ h => (hRho2 ϱ h).2.1
  have ch' := fun ϱ h => (hRho2 ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.liftedPairValue v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (hTendstoJ ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, hWitness⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop rhoMin] with ϱ hRhoMinLeRho
    rw [m.liftedPairValue_diag_eq_scheme β hd hy hy' h₀ ch ch' hRhoMinLeRho, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have hApproxError : ∀ n : ℕ, |integratedColumnDimension (approx (B n)) ⟨v, x, β⟩ - integratedStepDimension v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [integrated_column_dimension_eq_integral]
    refine (abs_column_integral_sub_le_sum_dist (B n).mass hWitness _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => dist_approx_pair_le (B n) (x i)
  have hEventuallyGeRho : ∀ᶠ n : ℕ in atTop, rhoMin ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop rhoMin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [hEventuallyGeRho] with n hn
    have h₁ := (m.approx_pair_value_mem_Icc β hWitness hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (hApproxError n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [hEventuallyGeRho] with n hn
    have h₁ := (m.approx_pair_value_mem_Icc β hWitness hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (hApproxError n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end PointModel
end AuxiliaryTheory
