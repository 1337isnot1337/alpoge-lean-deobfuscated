/- Reading edition
Studies weighted box sums of independent row variables over cone input, proving zero first
moment, fixed-point and orthogonal decomposition properties, a norm bound, adapted
realizability, and domination by a scaled single element.
-/

module

public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.C.ConeAdaptedImageIsometry
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.AuxiliaryBounds.I.IndependentCenteredBoxSums
public import P.AuxiliaryBounds.N.NondegenerateReductionAndConeDistance
public import P.AuxiliaryBounds.D.DecreasingProfileListSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem boxSum_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (s : Finset ι) :
    coneSum s (fun _ : ι => (0 : X)) = 0 := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem mutuallyIndep_of_nondegenerate2 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : ∀ α, SampleDomain → ZMod (q α)}
    (hU : Uniform2 fun ω α => X α ω) : mutuallyIndep X := by
  refine ⟨fun α => (nondegenerate_component3 hU α).1, fun c => ?_⟩
  have h1 : prob (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, prob (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(nondegenerate_component3 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

private theorem zeroMoment_tangent (A : ArithmeticModel) : IsBoxCone {x : A.M.F | x.mean2 = 0} where
  zero := Filtration2.first_moment_eq_zero2
  smul c x hx := by
    show (c • x).mean2 = 0
    rw [Filtration2.degree_smul, show x.mean2 = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).mean2 = 0
    rw [Filtration2.degree_box, show x.mean2 = 0 from hx, show y.mean2 = 0 from hy, add_zero]

omit [DecidableEq σ] in
private theorem mixRows_firstMoment_zero (A : ArithmeticModel) {Γ : σ → Type} (Z : ∀ α, SampleDomain → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : (mixRows A.toEquivariantModel Z t).mean2 = 0 :=
  (zeroMoment_tangent A).coneSum fun j _ => (zeroMoment_tangent A).smul _ _ (A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hL j))).1

omit [Fintype σ] [DecidableEq σ] in
private theorem loc_apply {Γ : σ → Type} {E : SampleDomain → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem splitPowerCoordinates {A : ArithmeticModel} {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (hDataZ : mutuallyIndep Z) {x y : σ → A.M.F}
    (hx : ∀ α, (x α).mean2 = 0 ∧ Invariant2 (Z α) (x α)) (hy : ∀ α, (y α).mean2 = 0 ∧ Invariant2 (Z α) (y α)) :
    coneSum Finset.univ x ⊞₂ coneSum Finset.univ y = coneSum Finset.univ (fun α => x α ⊞₂ y α) ∧
      norm2 (coneSum Finset.univ x) ^ 2 = ∑ α, norm2 (x α) ^ 2 ∧
      pairing2 (coneSum Finset.univ x) (coneSum Finset.univ y) = ∑ α, pairing2 (x α) (y α) := by
  have hx' : ∀ α, Invariant2 (Z α) (x α) ∧ (x α).mean2 = 0 := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, Invariant2 (Z α) (y α) ∧ (y α).mean2 = 0 := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, Invariant2 (Z α) ((fun _ => (0 : A.M.F)) α) ∧ ((fun _ => (0 : A.M.F)) α).mean2 = 0 :=
    fun α => ⟨(stabilizer_fixed_closed_subcone (Z α)).1.zero, Filtration2.first_moment_eq_zero2⟩
  obtain ⟨-, hip, hXYAux⟩ := independent_boxSum_identities A hDataZ hx' hy'
  obtain ⟨hd, -, -⟩ := independent_boxSum_identities A hDataZ hx' h0
  refine ⟨hXYAux, ?_, hip⟩
  rw [boxSum_zero] at hd
  simpa [norm2] using hd

theorem nondegenerate_of_determined {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {A : ∀ α, SampleDomain → Γ α}
    {B : ∀ α, SampleDomain → Δ α} (hA : Uniform2 fun ω α => A α ω) (hB : ∀ α, determinedBy (B α) (A α)) (hBNondeg4 : ∀ α, Uniform2 (B α)) :
    Uniform2 fun ω α => B α ω := by
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := mutuallyIndep.exists_injective_variable_code (nondegenerate_family_iff.mp hA).2
  have hDependsOnI : ∀ α, DependsOn (rename2 g (B α)) (I α : Set CoordSlot) := fun α =>
    Locality.dependsOn_of_determined (hCoordinateDependence α) fun ω ω' h => hB α _ _ h
  have hI : mutuallyIndep fun α => rename2 g (B α) := Locality.joint_indep_of_disjoint_supports hDependsOnI hd
  have hU : Uniform2 fun ω α => rename2 g (B α) ω := nondegenerate_family_iff.mpr ⟨fun α => (hBNondeg4 α).rename2 g, hI⟩
  have hU' := hU.rename2 g⁻¹
  convert hU' using 1
  funext ω α
  simp [rename2, Equiv.Perm.inv_def]

variable (w : Setup2) {sc : InfiniteDepthScaling} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def Setup2.weightedVanishingSum (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, SampleDomain → ZMod (q α)) : w.A.M.F :=
  coneSum Finset.univ fun α => s α • (J α).Y (X α)

theorem Setup2.weightedVanishingSum_eqv (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : SampleDomain → (∀ α, ZMod (q α)) => w.weightedVanishingSum J s fun α ω => E ω α) := by
  intro g E hE
  unfold Setup2.weightedVanishingSum
  rw [smul_finset_box_sum]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (nondegenerate_component3 (X := fun α ω => E ω α) hE α)]
  rfl

theorem Setup2.weightedVanishingSum_moment_zero (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, SampleDomain → ZMod (q α)}
    (hU : Uniform2 fun ω α => X α ω) : (w.weightedVanishingSum J s X).mean2 = 0 := by
  exact w.firstMoment_finsetBoxSum Finset.univ s (fun α => (J α).Y (X α)) fun α _ => (J α).mean (X α) (nondegenerate_component3 hU α)

theorem Setup2.weightedVanishingSum_fixed (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, SampleDomain → ZMod (q α)}
    (hU : Uniform2 fun ω α => X α ω) : Invariant2 (fun ω α => X α ω) (w.weightedVanishingSum J s X) := by
  exact (stabilizer_fixed_closed_subcone _).1.coneSum fun α _ => (stabilizer_fixed_closed_subcone _).1.smul _ _
    (((J α).fix (X α) (nondegenerate_component3 hU α)).mono fun ω ω' h => congrFun h α)

theorem Setup2.norm_weightedVanishingSum_sq_le (J : ∀ α, w.VanishingWeights sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, SampleDomain → ZMod (q α)} (hU : Uniform2 fun ω α => X α ω) :
    norm2 (w.weightedVanishingSum J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (crossEnergy sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : mutuallyIndep X := mutuallyIndep_of_nondegenerate2 hU
  have hc : ∀ α, (s α • (J α).Y (X α)).mean2 = 0 ∧ Invariant2 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨by rw [Filtration2.degree_smul, (J α).mean (X α) (nondegenerate_component3 hU α), mul_zero],
      (stabilizer_fixed_closed_subcone _).1.smul _ _ ((J α).fix (X α) (nondegenerate_component3 hU α))⟩
  obtain ⟨-, hn, -⟩ := splitPowerCoordinates hI hc hc
  unfold Setup2.weightedVanishingSum
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w (J α) (nondegenerate_component3 hU α))
  have hs' : (s α : ℝ) ≤ s₀ := by exact_mod_cast hs α
  have hs0 : (0 : ℝ) ≤ s α := (s α).2
  have hNormSqNonneg : 0 ≤ norm2 ((J α).Y (X α)) ^ 2 := sq_nonneg _
  rw [normOf_smul, mul_pow]
  have hsq : (s α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  have hle : norm2 ((J α).Y (X α)) ^ 2 ≤ crossEnergy sc.n (a α) (a α) + 100 * sc.e * sc.T := by linarith [hb.2]
  calc (s α : ℝ) ^ 2 * norm2 ((J α).Y (X α)) ^ 2 ≤ (s₀ : ℝ) ^ 2 * norm2 ((J α).Y (X α)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq hNormSqNonneg
    _ ≤ (s₀ : ℝ) ^ 2 * (crossEnergy sc.n (a α) (a α) + 100 * sc.e * sc.T) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)

theorem equivariant_polar_family_of_weights {A : ArithmeticModel} (s : σ → ℝ≥0) :
    EquivariantPolarFamily (fun E : SampleDomain → (∀ α, ZMod (q α)) => mixRows A.toEquivariantModel (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_partitionElement g (loc_apply hE.1 α)]
    rfl
  · exact polar_of_mean_zero_of_dimensionProduct A.prod (mixRows_firstMoment_zero A _ (fun α => loc_apply hE.1 α) s)

private theorem exists_adapted_foldr {A : ArithmeticModel} {ι : Type} [DecidableEq ι] (I : ι → Finset CoordSlot)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → PartitionPath CoordSlot)
    (hy : ∀ a, (y a).Adapted2 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : PartitionPath CoordSlot, x.Adapted2 (l.toFinset.biUnion I) ∧
      A.F x = (l.map fun a => s a • A.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨PartitionPath.topPath, PartitionPath.topPath_adapted, A.toEquivariantModel.embed_base_eq_zero⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : PartitionPath CoordSlot, xa.Adapted2 (I a) ∧ A.F xa = s a • A.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨PartitionPath.topPath, PartitionPath.topPath_adapted, by rw [h0, MetricCone.zero_smul2]; exact A.toEquivariantModel.embed_base_eq_zero⟩
      · exact ⟨(y a).scale_transfer_props (s a), (hy a).scale_transfer_props (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          A.toEquivariantModel.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [A.toEquivariantModel.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem mixRows_adaptedImage {A : ArithmeticModel} (s : σ → ℝ≥0) {E : SampleDomain → (∀ α, ZMod (q α))} (hE : Uniform2 E) :
    InAdaptedPathRange A (mixRows A.toEquivariantModel (fun α ω => E ω α) s) := by
  classical
  have hI : mutuallyIndep fun α ω => E ω α := mutuallyIndep_of_nondegenerate2 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := mutuallyIndep.exists_injective_variable_code hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => loc_apply hE.1 α
  have hy : ∀ α, (PartitionPath.F (Setoid.ker (rename2 g fun ω => E ω α))).Adapted2 (I α) :=
    fun α => PartitionPath.supported_F (dependsOn_iff_kerOn.mp (hCoordinateDependence α))
  obtain ⟨x, hx, hF⟩ := exists_adapted_foldr (A := A) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • mixRows A.toEquivariantModel (fun α ω => E ω α) s =
      coneSum Finset.univ fun α => s α • A.F (PartitionPath.F (Setoid.ker (rename2 g fun ω => E ω α))) := by
    unfold mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_partitionElement g (hL α)]
    rfl
  have hP : x.IsAdapted2 := ⟨_, hx⟩
  have hx' : A.F x = g • mixRows A.toEquivariantModel (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : IsLocalRenaming (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← A.toEquivariantModel.actOn_embed (g⁻¹) hP, ← A.toEquivariantModel.smul_eq_actOn, hx', inv_smul_smul]

private theorem indep_shift_weights {A : ArithmeticModel} {Γ Δ : Type} {X : SampleDomain → Γ} {Y : SampleDomain → Δ} (h : Indep X Y)
    (t r : ℝ≥0) :
    t • partitionValue A.toEquivariantModel X ⊞₂ (t + r) • partitionValue A.toEquivariantModel Y =
      t • partitionValue A.toEquivariantModel (pair2 X Y) ⊞₂ r • partitionValue A.toEquivariantModel Y := by
  have hX : Loc X := h.1
  have hY : Loc Y := h.2.1
  have hN : InFixedPolar (t • partitionValue A.toEquivariantModel X) :=
    polar_of_mean_zero_of_dimensionProduct A.prod ((zeroMoment_tangent A).smul _ _ (A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hX)).1)
  rw [← smul_box_smul_same, (dist_box_and_assoc_of_indep h hN ((stabilizer_fixed_closed_subcone X).1.smul _ _ (partitionElement_fixedByStabilizer hX))
    ((stabilizer_fixed_closed_subcone Y).1.smul _ _ (partitionElement_fixedByStabilizer hY)) ((stabilizer_fixed_closed_subcone Y).1.smul _ _ (partitionElement_fixedByStabilizer hY))).2, ← smul_box,
    ← (partitionElement_pair_of_indep h).1]

private theorem mixRows_add_split {A : ArithmeticModel} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : SampleDomain → (∀ α, ZMod (q α))} (hV : Uniform2 (pair2 V E')) :
    mixRows A.toEquivariantModel (fun α ω => V ω α) s ⊞₂ s₀ • partitionValue A.toEquivariantModel E' =
      coneSum Finset.univ fun α => s α • partitionValue A.toEquivariantModel (pair2 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • partitionValue A.toEquivariantModel (fun ω => E' ω α) := by
  have hEPrimeNondeg : Uniform2 E' := Uniform2.snd hV
  have hEPrimeLoc : ∀ α, Loc fun ω => E' ω α := fun α => loc_apply hEPrimeNondeg.1 α
  have hVLoc : ∀ α, Loc fun ω => V ω α := fun α => loc_apply (Uniform2.of_pair_left hV).1 α
  have hEPrimeFamily : mutuallyIndep fun α ω => E' ω α := ((nondegenerate_family_iff (E := fun α ω => E' ω α)).mp hEPrimeNondeg).2
  have h1 : mixRows A.toEquivariantModel (fun α ω => E' ω α) 1 = partitionValue A.toEquivariantModel E' := mix_rows_one_eq_partition_element A.toEquivariantModel hEPrimeFamily hEPrimeLoc
  have hF : s₀ • partitionValue A.toEquivariantModel E' =
      coneSum Finset.univ fun α => s₀ • partitionValue A.toEquivariantModel (fun ω => E' ω α) := by
    rw [← h1]
    unfold mixRows
    rw [smul_box_sum]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, ZMod (q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (q α) × ZMod (q α) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : Uniform2 fun ω α => (V ω α, E' ω α) := Locality.nondegenerate_comp_equiv hV e
  have hIP : mutuallyIndep fun α ω => (V ω α, E' ω α) :=
    ((nondegenerate_family_iff (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, Invariant2 (fun ω => (V ω α, E' ω α)) (s α • partitionValue A.toEquivariantModel (fun ω => V ω α)) ∧
      (s α • partitionValue A.toEquivariantModel (fun ω => V ω α)).mean2 = 0 := fun α =>
    ⟨(stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer (hVLoc α)).mono fun ω ω' h => congrArg Prod.fst h),
      (zeroMoment_tangent A).smul _ _ (A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hVLoc α))).1⟩
  have hx' : ∀ α, Invariant2 (fun ω => (V ω α, E' ω α)) (s₀ • partitionValue A.toEquivariantModel (fun ω => E' ω α)) ∧
      (s₀ • partitionValue A.toEquivariantModel (fun ω => E' ω α)).mean2 = 0 := fun α =>
    ⟨(stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer (hEPrimeLoc α)).mono fun ω ω' h => congrArg Prod.snd h),
      (zeroMoment_tangent A).smul _ _ (A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hEPrimeLoc α))).1⟩
  obtain ⟨-, -, hb⟩ := independent_boxSum_identities A hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (coneSum Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (Uniform2.linear_independent_of_cover hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := indep_shift_weights (A := A) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem interp_le_partition {A : ArithmeticModel} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : SampleDomain → (∀ α, ZMod (q α)) => mixRows A.toEquivariantModel (fun α ω => E ω α) s)
      (fun E => s₀ • partitionValue A.toEquivariantModel E) := by
  intro E E' h
  have hD : Uniform2 (pair2 (fun ω => E ω + E' ω) E') := Uniform2.pair_add_comp_left h id
  refine (mixRows_add_split hs hD).trans (Eq.trans ?_ (mixRows_add_split hs h).symm)
  refine congrArg (coneSum Finset.univ) (funext fun α => ?_)
  have f1 : determinedBy (pair2 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) (pair2 (fun ω => E ω α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    exact ⟨by rw [h'.1, h'.2], h'.2⟩
  have f2 : determinedBy (pair2 (fun ω => E ω α) fun ω => E' ω α) (pair2 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    refine ⟨?_, h'.2⟩
    have h3 := h'.1
    rw [h'.2] at h3
    exact add_right_cancel h3
  rw [partitionElement_eq_of_refines f1 f2]

end ZeroEstimates
