/- Reading edition
Shows a finite measure on [1,p) with total mass log p invariant under the √2 rescaling
equals the logarithmic density measure, using a dense irrational rotation on the log
circle.
-/

module

public import P.AuxiliaryBounds.W.WeightedSupportSystemLinearity

public import P.PrimeCoordinates.N.NormalizedScalingIntoPrimeInterval

import P.PrimeCoordinates.L.LogCircleMeasureUniqueness

import P.AuxiliaryBounds.T.TransportedFamilyCompatibility

import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
export _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily (gram_F_F_indep)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.LogCircle
export _root_.AuxiliaryTheory.PrimeCoordinates.LogCircle (log_measure_compl_Ico_eq_zero map_filtration_box_sum expCircleRep logCircle)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.LogCircle
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (pairConsistencyIndicator eq_zero_of_zsmul_eq_zero)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

open Set in
private theorem normalized_scaling_measurable {p : ℕ} (c : ℝ) : Measurable (liftArgumentPerm p c) := by
  unfold liftArgumentPerm
  have h : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp h)

open Set in
private theorem zpow_floor_logb_bounds {p : ℕ} [Fact p.Prime] {x : ℝ} (hx : 0 < x) :
    (p : ℝ) ^ ⌊Real.logb p x⌋ ≤ x ∧ x < (p : ℝ) ^ ⌊Real.logb p x⌋ * p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp hx]
    exact Int.floor_le _
  · rw [← Real.rpow_intCast, ← Real.rpow_add_one (by positivity), ← Real.logb_lt_iff_lt_rpow hp hx]
    exact Int.lt_floor_add_one _

open Set in
private theorem normalized_scaling_mem_ico {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) : liftArgumentPerm p c μ ∈ Ico 1 (p : ℝ) := by
  obtain ⟨h1, h2⟩ := zpow_floor_logb_bounds (p := p) h
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  unfold liftArgumentPerm
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_lt_iff₀ hpos, mul_comm (p : ℝ)]
    exact h2

open Set in
private theorem normalized_scaling_mem_ico_of_mem {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : μ ∈ Ico 1 (p : ℝ)) :
    liftArgumentPerm p c μ ∈ Ico 1 (p : ℝ) :=
  normalized_scaling_mem_ico (mul_pos hc (lt_of_lt_of_le one_pos hμ.1))

open Set in
private theorem admissible_weight_comp_normalized_scaling {p : ℕ} [Fact p.Prime] {γ : ℝ → NNReal} (hγ : isAdmissibleWeight p γ) {c : ℝ}
    (hc : 0 < c) : isAdmissibleWeight p (γ ∘ liftArgumentPerm p c) := by
  refine ⟨hγ.1.comp (normalized_scaling_measurable c), ?_⟩
  obtain ⟨b, hb⟩ := hγ.2
  refine ⟨b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hb ⟨_, normalized_scaling_mem_ico_of_mem hc hμ, rfl⟩



private theorem gram_finset_box_sums_of_flat {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ τ : Type}
    {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} {K : Set X} (hK : FlatSubcone K)
    (hu : ∀ i ∈ s, u i ∈ K) (hWitness : ∀ j ∈ t, v j ∈ K) :
    pairing2 (coneSum s u) (coneSum t v) = ∑ i ∈ s, ∑ j ∈ t, pairing2 (u i) (v j) := by
  rw [hK.sum_inner_le_inner_finset_box_sum (hK.finsetBoxSum_mem hu) hWitness, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_comm, hK.sum_inner_le_inner_finset_box_sum (hWitness j hj) hu]
  exact Finset.sum_congr rfl fun i _ => inner_comm _ _


open Set in
private theorem exists_cast_fiber_eq_singleton {p N : ℕ} [NeZero p] (hN : N = p) (c : ZMod p) :
    ∃ j : Fin N, {i : Fin N | ((i : ℕ) : ZMod p) = c} = {j} := by
  subst hN
  refine ⟨⟨c.val, c.val_lt⟩, Set.ext fun i => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2])
  · rintro rfl
    exact ZMod.natCast_zmod_val c

open Set in
private theorem nondegenerate_coords_of_injective {p : ℕ} [hp : Fact p.Prime] (hnm : Function.Injective (digitIndex p)) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) : Uniform2 fun ω α => coord2 p (n α) ω := by
  classical
  have two : 2 ≤ p := hp.out.two_le
  refine ⟨⟨Finset.univ.image fun α => digitIndex p (n α), fun ω ω' h => funext fun α => ?_⟩, fun c => ?_⟩
  · simp only [coord2]
    rw [h _ (by simp)]
  set S := Finset.univ.image fun α => digitIndex p (n α)
  set T : (m : CoordSlot) → Set (Fin (SizedIndex.size m)) :=
    fun m => {i | ∀ α, digitIndex p (n α) = m → ((i : ℕ) : ZMod p) = c α}
  have hPreimageEqPi : {ω : SampleDomain | (fun α => coord2 p (n α) ω) = c} = (S : Set CoordSlot).pi T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, funext_iff, coord2, T]
    constructor
    · rintro h m ⟨α, rfl⟩ β hβ
      rw [← hn (hnm hβ)]
      exact h β
    · exact fun h α => h _ ⟨α, rfl⟩ α rfl
  have factor : ∀ α, (PMF.uniformOfFintype (Fin (SizedIndex.size (digitIndex p (n α))))).toMeasure
      (T (digitIndex p (n α))) = (p : ENNReal)⁻¹ := by
    intro α
    have hT : T (digitIndex p (n α)) = {i : Fin (SizedIndex.size (digitIndex p (n α))) | ((i : ℕ) : ZMod p) = c α} := by
      ext i
      simp only [T, Set.mem_ofPred_eq]
      exact ⟨fun h => h α rfl, fun h β hβ => hn (hnm hβ) ▸ h⟩
    have hsize : SizedIndex.size (digitIndex p (n α)) = p := by
      change p - 2 + 2 = p
      omega
    obtain ⟨j, hj⟩ := exists_cast_fiber_eq_singleton hsize (c α)
    rw [hT, hj, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_fin, hsize]
  have hinj : Set.InjOn (fun α => digitIndex p (n α)) (Finset.univ : Finset σ) := fun a _ b _ h => hn (hnm h)
  rw [prob, hPreimageEqPi, Measure.real, pairConsistencyIndicator, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image hinj]
  simp only [factor, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div, inv_pow]

open Set in
private theorem triple_form_single_eq_coord {p : ℕ} (k : ℕ) :
    tripleForm p (Function.Embedding.refl ℕ) (Finsupp.single k 1) = coord2 p k := by
  funext ω
  simp [tripleForm]

open Set in
private theorem nondegenerate_coord4 {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Uniform2 (coord2 p k) := by
  rw [← triple_form_single_eq_coord]
  exact LogCircle.nondegenerate_tripleForm2 _ (by simp)

open Set in
private theorem related_of_nondegenerate {Γ : Type} [Fintype Γ] {Z Z' : SampleDomain → Γ} (h : Uniform2 Z) (h' : Uniform2 Z') :
    ApproxEqualJointLaws Z Z' :=
  fun c => (h.2 c).trans (h'.2 c).symm

open Set in
private theorem log_normalized_scaling2 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) :
    Real.log (liftArgumentPerm p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold liftArgumentPerm
  rw [Real.log_div h.ne' (by positivity), Real.log_zpow]

open Set in
private theorem ae_mem_Ico_of_compl_null2 {p : ℕ} {m : Measure ℝ} (hm : m (Ico 1 (p : ℝ))ᶜ = 0) :
    ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ) := by
  rw [ae_iff]; exact hm

open Set in
open scoped BoundedContinuousFunction in
private theorem is_closed_translation_stabilizer {L : ℝ} [Fact (0 < L)] (ν : Measure (AddCircle L))
    [IsFiniteMeasure ν] : IsClosed {g : AddCircle L | ν.map (g + ·) = ν} := by
  have key : {g : AddCircle L | ν.map (g + ·) = ν} =
      ⋂ f : AddCircle L →ᵇ ℝ, {g | ∫ x, f (g + x) ∂ν = ∫ x, f x ∂ν} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h f
      conv_rhs => rw [← h]
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    · intro h
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
      exact h f
  rw [key]
  refine isClosed_iInter fun f => isClosed_eq ?_ continuous_const
  have hc := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun g x => f (g + x)) (by fun_prop) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

open Set in
private def translationStabilizer {L : ℝ} (ν : Measure (AddCircle L)) : AddSubgroup (AddCircle L) where
  carrier := {g | ν.map (g + ·) = ν}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at *
    have : (fun x => a + b + x) = (a + ·) ∘ (b + ·) := by ext x; simp [add_assoc]
    rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_add b), hb, ha]
  neg_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add a)]
    have : ((-a + ·) ∘ (a + ·)) = id := by ext x; simp
    rw [this, Measure.map_id]

open Set in
private theorem eq_volume_of_dense_translation_invariant {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ => n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (hν : ν.map (θ + ·) = ν) (hLogSum5 : ν univ = ENNReal.ofReal L) : ν = volume := by
  have hNuAddInvariant : ∀ g : AddCircle L, ν.map (g + ·) = ν := by
    have hsub : range (fun n : ℤ => n • θ) ⊆ {g | ν.map (g + ·) = ν} := by
      rintro _ ⟨n, rfl⟩
      exact (translationStabilizer ν).zsmul_mem (show θ ∈ translationStabilizer ν from hν) n
    intro g
    have := (is_closed_translation_stabilizer ν).closure_subset_iff.mpr hsub
    rw [hθ.closure_range] at this
    exact this (mem_univ g)
  have : ν.IsAddLeftInvariant := ⟨hNuAddInvariant⟩
  have hs := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hc : ν.addHaarScalarFactor volume = 1 := by
    have h := congrArg (fun μ : Measure (AddCircle L) => μ univ) hs
    simp only [Measure.smul_apply, AddCircle.measure_univ, hLogSum5] at h
    have hL : ENNReal.ofReal L ≠ 0 := by simpa using (Fact.out : 0 < L)
    have h' : (1 : ENNReal) * ENNReal.ofReal L = (ν.addHaarScalarFactor volume : ENNReal) *
        ENNReal.ofReal L := by rw [one_mul]; exact h
    have := (ENNReal.mul_left_inj hL ENNReal.ofReal_ne_top).mp h'
    exact_mod_cast this.symm
  rw [hs, hc, one_smul]

open Set in
private theorem measurable_log_circle {p : ℕ} : Measurable (LogCircle.logCircle p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

open Set in
private theorem measurable_exp_circle_rep {p : ℕ} [Fact p.Prime] : Measurable (LogCircle.expCircleRep p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable)

open Set in
private theorem log_mem_ico_of_mem_ico {p : ℕ} {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    Real.log μ ∈ Ico 0 (0 + Real.log p) :=
  ⟨Real.log_nonneg hμ.1, by rw [zero_add]; exact Real.log_lt_log (by linarith [hμ.1]) hμ.2⟩

open Set in
private theorem exp_circle_rep_log_circle {p : ℕ} [Fact p.Prime] {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    LogCircle.expCircleRep p (LogCircle.logCircle p μ) = μ := by
  show Real.exp ((AddCircle.equivIco (Real.log p) 0 (Real.log μ : AddCircle (Real.log p))) : ℝ) = μ
  rw [AddCircle.equivIco_coe_of_mem (log_mem_ico_of_mem_ico hμ), Real.exp_log (by linarith [hμ.1])]

open Set in
private theorem map_log_circle_map_exp_circle_rep {p : ℕ} [Fact p.Prime] {m : Measure ℝ}
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : (m.map (LogCircle.logCircle p)).map (LogCircle.expCircleRep p) = m := by
  rw [Measure.map_map measurable_exp_circle_rep measurable_log_circle]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr ((ae_mem_Ico_of_compl_null2 hm).mono fun μ hμ => exp_circle_rep_log_circle hμ)

open Set in
private theorem log_circle_normalized_scaling {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    LogCircle.logCircle p (liftArgumentPerm p c μ) = LogCircle.logCircle p c + LogCircle.logCircle p μ := by
  show ((Real.log (liftArgumentPerm p c μ) : ℝ) : AddCircle (Real.log p)) = (Real.log c : AddCircle _) + (Real.log μ : AddCircle _)
  rw [log_normalized_scaling2 (mul_pos hc hμ), Real.log_mul hc.ne' hμ.ne', ← zsmul_eq_mul, AddCircle.coe_sub,
    AddCircle.coe_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]

open Set in
private theorem map_log_measure_log {p : ℕ} [Fact p.Prime] :
    (logMeasure p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply hs]
  unfold logMeasure
  rw [withDensity_apply _ (Real.measurable_log hs), Measure.restrict_restrict (Real.measurable_log hs)]
  have himage : Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨Real.log x, ⟨hx, log_mem_ico_of_mem_ico hxI⟩, Real.exp_log (by linarith [hxI.1])⟩
    · rintro ⟨y, ⟨hy, hy0, hyp⟩, rfl⟩
      rw [zero_add] at hyp
      refine ⟨by simpa using hy, Real.one_le_exp hy0, ?_⟩
      calc Real.exp y < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hyp
        _ = p := Real.exp_log hp
  rw [himage, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [← setLIntegral_one]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ico) fun x _ => ?_
  rw [abs_of_pos (Real.exp_pos x), ← ENNReal.ofReal_mul (Real.exp_pos x).le,
    mul_inv_cancel₀ (Real.exp_pos x).ne', ENNReal.ofReal_one]

open Set in
private theorem map_log_circle_log_measure {p : ℕ} [Fact p.Prime] : (logMeasure p).map (LogCircle.logCircle p) = volume := by
  have h : LogCircle.logCircle p = ((↑) : ℝ → AddCircle (Real.log p)) ∘ Real.log := rfl
  rw [h, ← Measure.map_map AddCircle.measurable_mk' Real.measurable_log, map_log_measure_log,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq

open Set in
private theorem dense_range_zsmul_log_circle_sqrt_two {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    DenseRange fun n : ℤ => n • LogCircle.logCircle p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  change n • ((Real.log √2 : ℝ) : AddCircle (Real.log p)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, nsmul_eq_mul, Real.log_sqrt (by norm_num)] at hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hLogPPos : 0 < Real.log p := Real.log_pos hp1
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkPos : 0 < k := by
    by_contra hkPos
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hkPos
    have h1 := mul_nonpos_of_nonpos_of_nonneg hk' hLogPPos.le
    have h2 : 0 < (n : ℝ) * (Real.log 2 / 2) := by positivity
    linarith
  lift k to ℕ using hkPos.le
  push_cast at hk
  have heq : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    refine Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) ?_
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hdvd : p ∣ 2 ^ n := by
    rw [← Nat.cast_inj.mp heq]
    exact dvd_pow_self p (by omega)
  have := Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)
  omega

open Set in
private theorem integral_sq_eq_normalized_scaling_sqrt_two {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportData W)
    {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) :
    ∫ μ, (γ μ : ℝ) * γ μ ∂D.m = ∫ μ, ((γ ∘ liftArgumentPerm p √2) μ : ℝ) * (γ ∘ liftArgumentPerm p √2) μ ∂D.m := by
  set t : (Σ _ : Unit, Fin 2) → ℕ ↪ ℕ :=
    fun a => ⟨fun k => 2 * k + a.2, fun k k' h => by simp only at h; omega⟩
  have hs : LogCircle.IsSeparatedSupport fun _ : Unit => Function.Embedding.refl ℕ :=
    fun a b hab => (hab (Subsingleton.elim a b)).elim
  have ht : LogCircle.IsSeparatedSupport t := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    change 2 * k' + (j : ℕ) = 2 * k + i at hk
    exact hij (by congr 1; exact Fin.ext (by omega))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ :=
    LogCircle.exists_model_of_weightedSupport (q := fun _ : Unit => 2) (fun _ => two_pos) hs ht D
  obtain ⟨h1, h2⟩ := hx () ⟨γ, hγ⟩
  have hγ' : isAdmissibleWeight p (γ ∘ liftArgumentPerm p √2) := admissible_weight_comp_normalized_scaling hγ (by positivity)
  have hSingleEvalEq : ∀ l : ℕ, (D.B (Function.Embedding.refl ℕ)).F (γ ∘ liftArgumentPerm p √2) (Finsupp.single l 1) =
      D.digitCone (γ ∘ liftArgumentPerm p √2) (coord2 p l) := fun l => by
    rw [D.link _ _ _ hγ' (by simp), triple_form_single_eq_coord]
  have hind : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : CoordSpace p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun a b h =>
      ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  have hIndepEval := TransportedFamily.gram_F_F_indep (D.B (Function.Embedding.refl ℕ)) hγ' hγ' hind
  simp only [hSingleEvalEq] at hIndepEval
  obtain ⟨K, hK, hmem, -⟩ := WeightedSupportData.flat D (E := fun l : Fin 2 => coord2 p l)
    (nondegenerate_coords_of_injective LogCircle.digitIndex_injective Fin.val_injective)
  have hsum : MetricCone.pairing2 (coneSum Finset.univ fun l : Fin 2 => D.digitCone (γ ∘ liftArgumentPerm p √2) (coord2 p l))
      (coneSum Finset.univ fun l : Fin 2 => D.digitCone (γ ∘ liftArgumentPerm p √2) (coord2 p l)) =
      2 * ∫ μ, ((γ ∘ liftArgumentPerm p √2) μ : ℝ) * (γ ∘ liftArgumentPerm p √2) μ ∂D.m := by
    rw [gram_finset_box_sums_of_flat hK (fun i _ => hmem _ i hγ') (fun i _ => hmem _ i hγ')]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hIndepEval, MetricCone.inner_comm _ (D.digitCone _ (coord2 p 0)),
      WeightedSupportData.inner_eq_integral_mul D hγ' hγ' (nondegenerate_coord4 _)]
    ring
  have e := (FiniteRankModel.inner_isoTransfer φ hφ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).trans
    (FiniteRankModel.inner_isoTransfer ψ hψ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).symm
  rw [h1, h2, MetricCone.inner_smul_smul, WeightedSupportData.inner_eq_integral_mul D hγ hγ (nondegenerate_coord4 _)] at e
  have htZeroEq : ∀ l : Fin 2, t ⟨(), l⟩ 0 = l := fun l => by
    change 2 * 0 + (l : ℕ) = l
    omega
  simp only [htZeroEq, Nat.cast_ofNat] at e
  have hSqrtTwoMulSelf : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * NNReal.sqrt 2 = 2 := by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
    norm_num
  rw [e, hsum, NNReal.coe_inv, ← mul_inv, hSqrtTwoMulSelf]
  ring

set_option linter.unusedSectionVars false in
theorem WeightedSupportData.power2 (D : WeightedSupportData W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → SampleDomain → ZMod p} {E' : (Σ α, Fin (q α)) → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω)
    (hRenamed : Uniform2 fun ω a => E' a ω) : ∃ (M₀ : FiniteRankModel.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleModel.Hom W.M.toSubmoduleModel)
      (hφ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (φ.app Unit S) = FiniteRankModel.size2 S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (ψ.app Unit S) = FiniteRankModel.size2 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // isAdmissibleWeight p γ} → M₀.F), Filtration2.CompatibleOppositePairs x x' ∧ ∀ α γ,
        FiniteRankModel.mapFiltration φ hφ (x (α, γ)) = D.digitCone γ.1 (E α) ∧ FiniteRankModel.mapFiltration ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun l => D.digitCone (γ.1 ∘ liftArgumentPerm p √(q α)) (E' ⟨α, l⟩) := by
  have hnm := LogCircle.digitIndex_injective (p := p)
  obtain ⟨s, hs⟩ := LogCircle.exists_disjointSupport σ
  obtain ⟨t, ht⟩ := LogCircle.exists_disjointSupport ((α : σ) × Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := LogCircle.exists_model_of_weightedSupport hq hs ht D
  obtain ⟨g, hg⟩ := conj' (nondegenerate_coords_of_injective hnm (LogCircle.IsSeparatedSupport.injective_apply_zero hs)).1 hE.1
    (related_of_nondegenerate (nondegenerate_coords_of_injective hnm (LogCircle.IsSeparatedSupport.injective_apply_zero hs)) hE)
  obtain ⟨g', hg'⟩ := conj' (nondegenerate_coords_of_injective hnm (LogCircle.IsSeparatedSupport.injective_apply_zero ht)).1 hRenamed.1
    (related_of_nondegenerate (nondegenerate_coords_of_injective hnm (LogCircle.IsSeparatedSupport.injective_apply_zero ht)) hRenamed)
  have hEEqRenameCoord : ∀ α, E α = rename2 g (coord2 p (s α 0)) := fun α => funext fun ω => (congrFun (congrFun hg ω) α).symm
  have hEPrimeEqRenameCoord : ∀ a, E' a = rename2 g' (coord2 p (t a 0)) :=
    fun a => funext fun ω => (congrFun (congrFun hg' ω) a).symm
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.hActDim g Unit _).trans (hφ S),
    fun S => (W.hActDim g' Unit _).trans (hψ S), x, x', hc, fun α γ => ⟨?_, ?_⟩⟩
  · change g • FiniteRankModel.mapFiltration φ hφ (x (α, γ)) = _
    rw [(hx α γ).1, D.eqv γ γ.2 g _ (nondegenerate_coord4 _), hEEqRenameCoord]
  · change g' • FiniteRankModel.mapFiltration ψ hψ (x (α, γ)) = _
    rw [(hx α γ).2, EquivariantModel.smul_eq_actOn, W.actOn_smul]
    congr 1
    refine (LogCircle.map_filtration_box_sum _ _ _ _).trans (congrArg _ (funext fun l => ?_))
    rw [hEPrimeEqRenameCoord]
    exact D.eqv _ (admissible_weight_comp_normalized_scaling γ.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))) g' _ (nondegenerate_coord4 _)

open Set in
theorem eq_log_measure_of_sqrt_two_invariant (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (liftArgumentPerm p √2) = m) : m = logMeasure p := by
  have hinv : (m.map (LogCircle.logCircle p)).map (LogCircle.logCircle p √2 + ·) =
      m.map (LogCircle.logCircle p) := by
    rw [Measure.map_map (measurable_const_add _) measurable_log_circle]
    conv_rhs => rw [← h]
    rw [Measure.map_map measurable_log_circle (normalized_scaling_measurable _)]
    refine Measure.map_congr ((ae_mem_Ico_of_compl_null2 h0).mono fun μ hμ => ?_)
    exact (log_circle_normalized_scaling (Real.sqrt_pos.mpr two_pos) (by linarith [hμ.1])).symm
  have hMapUnivEq : m.map (LogCircle.logCircle p) univ = ENNReal.ofReal (Real.log p) := by
    rw [Measure.map_apply measurable_log_circle MeasurableSet.univ, preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol := eq_volume_of_dense_translation_invariant (dense_range_zsmul_log_circle_sqrt_two hp) _ hinv hMapUnivEq
  calc m = (m.map (LogCircle.logCircle p)).map (LogCircle.expCircleRep p) := (map_log_circle_map_exp_circle_rep h0).symm
    _ = ((logMeasure p).map (LogCircle.logCircle p)).map (LogCircle.expCircleRep p) := by
      rw [hvol, map_log_circle_log_measure]
    _ = logMeasure p := map_log_circle_map_exp_circle_rep LogCircle.log_measure_compl_Ico_eq_zero

open Set in
theorem WeightedSupportData.measure_eq_log_measure (D : WeightedSupportData W) (hp : 3 ≤ p) : D.m = logMeasure p := by
  obtain ⟨hfin, hsupp, hLogSum5⟩ := WeightedSupportData.measure_finite_support_and_mass D
  refine eq_log_measure_of_sqrt_two_invariant hp D.m hsupp hLogSum5 ?_
  have hSqrtTwoProp := normalized_scaling_measurable (p := p) √2
  ext A hA
  have hγ : isAdmissibleWeight p (A.indicator 1) :=
    ⟨measurable_one.indicator hA, ⟨1, by rintro _ ⟨μ, -, rfl⟩; by_cases h : μ ∈ A <;> simp [h]⟩⟩
  have key := integral_sq_eq_normalized_scaling_sqrt_two D hγ
  have hcomp : A.indicator (1 : ℝ → ℝ≥0) ∘ liftArgumentPerm p √2 = (liftArgumentPerm p √2 ⁻¹' A).indicator 1 := by
    funext μ
    by_cases h : liftArgumentPerm p √2 μ ∈ A <;> simp [h]
  have hsq : ∀ (B : Set ℝ) (μ : ℝ), ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) * ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
      B.indicator (1 : ℝ → ℝ) μ := by
    intro B μ
    by_cases h : μ ∈ B <;> simp [h]
  simp only [hcomp, hsq, integral_indicator_one hA, integral_indicator_one (hSqrtTwoProp hA)] at key
  rw [Measure.map_apply hSqrtTwoProp hA]
  rw [measureReal_def, measureReal_def] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
