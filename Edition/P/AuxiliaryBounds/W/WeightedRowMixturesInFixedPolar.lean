/- Reading edition
Transfers the weighted row mixture results to local expansion data, showing mixtures lie
in the fixed polar cone and satisfy orthogonal decomposition, norm, adaptedness and
domination properties.
-/

module
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.AuxiliaryBounds.I.IndependentFixedPolarBoxSums
public import P.AuxiliaryBounds.G.GaloisReductionAndConeDistances
public import P.AuxiliaryBounds.W.WeightedRowMixturesOfConeInput

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem finset_box_sum_zero2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (s : Finset ι) :
    coneSum s (fun _ : ι => (0 : X)) = 0 := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem mutually_indep_of_nondegenerate4 {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, SampleDomain → Γ α}
    (hU : Uniform2 fun ω α => X α ω) : mutuallyIndep X :=
  ((nondegenerate_family_iff (E := X)).mp hU).2

private theorem nondegenerate_apply {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, SampleDomain → Γ α}
    (hX : Uniform2 fun o α => X α o) (α : σ) : Uniform2 (X α) := by
  exact (nondegenerate_family_iff.mp hX).1 α

private theorem zero_in_fixed_polar (h : LocalExpansionData L) : InFixedPolar (0 : h.W.M.F) := by
  have h0 : InFixedPolar (partitionValue h.W (fun _ : SampleDomain => ())) := polar_partitionElement ⟨∅, fun _ _ _ => rfl⟩
  have := (h.toExt.polar_weighted_box).2.2 0 _ h0
  rwa [MetricCone.zero_smul2] at this

private theorem fixed_polar_tangent_realization (h : LocalExpansionData L) : IsBoxCone {x : h.W.M.F | InFixedPolar x} where
  zero := zero_in_fixed_polar h
  smul c x hx := (h.toExt.polar_weighted_box).2.2 c x hx
  box x hx y hy := (h.toExt.polar_weighted_box).2.1 x y hx hy

omit [DecidableEq σ] in
private theorem mixRows_inFixedPolar (h : LocalExpansionData L) {Γ : σ → Type} (Z : ∀ α, SampleDomain → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : InFixedPolar (mixRows h.W Z t) :=
  (fixed_polar_tangent_realization h).coneSum fun j _ => (fixed_polar_tangent_realization h).smul _ _ (polar_partitionElement (hL j))

omit [Fintype σ] [DecidableEq σ] in
private theorem loc_apply2 {Γ : σ → Type} {E : SampleDomain → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem splitPowerCoordinates {h : LocalExpansionData L} {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (hDataZ : mutuallyIndep Z) {x y : σ → h.W.M.F}
    (hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (Z α) (x α)) (hy : ∀ α, InFixedPolar (y α) ∧ Invariant2 (Z α) (y α)) :
    coneSum Finset.univ x ⊞₂ coneSum Finset.univ y = coneSum Finset.univ (fun α => x α ⊞₂ y α) ∧
      norm2 (coneSum Finset.univ x) ^ 2 = ∑ α, norm2 (x α) ^ 2 ∧
      pairing2 (coneSum Finset.univ x) (coneSum Finset.univ y) = ∑ α, pairing2 (x α) (y α) := by
  have hx' : ∀ α, Invariant2 (Z α) (x α) ∧ InFixedPolar (x α) := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, Invariant2 (Z α) (y α) ∧ InFixedPolar (y α) := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, Invariant2 (Z α) ((fun _ => (0 : h.W.M.F)) α) ∧ InFixedPolar ((fun _ => (0 : h.W.M.F)) α) :=
    fun α => ⟨(stabilizer_fixed_closed_subcone (Z α)).1.zero, zero_in_fixed_polar h⟩
  obtain ⟨-, hip, hInterpAux⟩ := independent_boxSum_identities h hDataZ hx' hy'
  obtain ⟨hd, -, -⟩ := independent_boxSum_identities h hDataZ hx' h0
  refine ⟨hInterpAux, ?_, hip⟩
  rw [finset_box_sum_zero2] at hd
  simpa [norm2] using hd

variable (w : Setup2 L) {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def Setup2.weightedVanishingSum (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) : w.W.M.F :=
  coneSum Finset.univ fun α => s α • (J α).Y (X α)

theorem Setup2.weightedVanishingSum_eqv (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : SampleDomain → (∀ α, ResidueVector w.D (q α)) => w.weightedVanishingSum J s fun α ω => E ω α) := by
  intro g E hE
  unfold Setup2.weightedVanishingSum
  rw [smul_finset_box_sum]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (nondegenerate_apply (X := fun α ω => E ω α) hE α)]
  rfl

theorem Setup2.weightedVanishingSum_moment_zero (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, SampleDomain → ResidueVector w.D (q α)}
    (hU : Uniform2 fun ω α => X α ω) : InFixedPolar (w.weightedVanishingSum J s X) :=
  (fixed_polar_tangent_realization w.toLocalExpansionData).coneSum fun α _ => (fixed_polar_tangent_realization w.toLocalExpansionData).smul _ _
    ((J α).outputNode (X α) (nondegenerate_apply hU α))

theorem Setup2.weightedVanishingSum_fixed (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, SampleDomain → ResidueVector w.D (q α)}
    (hU : Uniform2 fun ω α => X α ω) : Invariant2 (fun ω α => X α ω) (w.weightedVanishingSum J s X) := by
  exact (stabilizer_fixed_closed_subcone _).1.coneSum fun α _ => (stabilizer_fixed_closed_subcone _).1.smul _ _
    (((J α).fix (X α) (nondegenerate_apply hU α)).mono fun ω ω' h => congrFun h α)

theorem Setup2.norm_weightedVanishingSum_sq_le (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, SampleDomain → ResidueVector w.D (q α)} (hU : Uniform2 fun ω α => X α ω) :
    norm2 (w.weightedVanishingSum J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (crossEnergy sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : mutuallyIndep X := mutually_indep_of_nondegenerate4 hU
  have hc : ∀ α, InFixedPolar (s α • (J α).Y (X α)) ∧ Invariant2 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨(fixed_polar_tangent_realization w.toLocalExpansionData).smul _ _ ((J α).outputNode (X α) (nondegenerate_apply hU α)),
      (stabilizer_fixed_closed_subcone _).1.smul _ _ ((J α).fix (X α) (nondegenerate_apply hU α))⟩
  obtain ⟨-, hn, -⟩ := splitPowerCoordinates (h := w.toLocalExpansionData) hI hc hc
  unfold Setup2.weightedVanishingSum
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w (J α) (nondegenerate_apply hU α))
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

variable {G : σ → Type} [∀ α, AddCommGroup (G α)] [∀ α, Fintype (G α)]

theorem equivariant_polar_family_of_weights {h : LocalExpansionData L} (s : σ → ℝ≥0) :
    EquivariantPolarFamily (fun E : SampleDomain → (∀ α, G α) => mixRows h.W (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_partitionElement g (loc_apply2 hE.1 α)]
    rfl
  · exact mixRows_inFixedPolar h _ (fun α => loc_apply2 hE.1 α) s

private theorem exists_adapted_path_foldr_box {h : LocalExpansionData L} {ι : Type} [DecidableEq ι] (I : ι → Finset CoordSlot)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → PartitionPath CoordSlot)
    (hy : ∀ a, (y a).Adapted2 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : PartitionPath CoordSlot, x.Adapted2 (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => s a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨PartitionPath.topPath, PartitionPath.topPath_adapted, h.W.embed_base_eq_zero⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : PartitionPath CoordSlot, xa.Adapted2 (I a) ∧ h.W.F xa = s a • h.W.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨PartitionPath.topPath, PartitionPath.topPath_adapted, by rw [h0, MetricCone.zero_smul2]; exact h.W.embed_base_eq_zero⟩
      · exact ⟨(y a).scale_transfer_props (s a), (hy a).scale_transfer_props (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem mixRows_adaptedImage {h : LocalExpansionData L} (s : σ → ℝ≥0) {E : SampleDomain → (∀ α, G α)} (hE : Uniform2 E) :
    InAdaptedPathRange h (mixRows h.W (fun α ω => E ω α) s) := by
  classical
  have hI : mutuallyIndep fun α ω => E ω α := mutually_indep_of_nondegenerate4 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, hGSpec⟩ := mutuallyIndep.exists_injective_variable_code hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => loc_apply2 hE.1 α
  have hy : ∀ α, (PartitionPath.F (Setoid.ker (rename2 g fun ω => E ω α))).Adapted2 (I α) :=
    fun α => PartitionPath.supported_F (dependsOn_iff_kerOn.mp (hGSpec α))
  obtain ⟨x, hx, hF⟩ := exists_adapted_path_foldr_box (h := h) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • mixRows h.W (fun α ω => E ω α) s =
      coneSum Finset.univ fun α => s α • h.W.F (PartitionPath.F (Setoid.ker (rename2 g fun ω => E ω α))) := by
    unfold mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_partitionElement g (hL α)]
    rfl
  have hP : x.IsAdapted2 := ⟨_, hx⟩
  have hx' : h.W.F x = g • mixRows h.W (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : IsLocalRenaming (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.actOn_embed (g⁻¹) hP, ← h.W.smul_eq_actOn, hx', inv_smul_smul]

private theorem smul_box_add_smul_of_indep {h : LocalExpansionData L} {Γ Δ : Type} {X : SampleDomain → Γ} {Y : SampleDomain → Δ} (hi : Indep X Y)
    (t r : ℝ≥0) :
    t • partitionValue h.W X ⊞₂ (t + r) • partitionValue h.W Y = t • partitionValue h.W (pair2 X Y) ⊞₂ r • partitionValue h.W Y := by
  haveI : h.W.IsDense := h.toExt.isDense
  have hX : Loc X := hi.1
  have hY : Loc Y := hi.2.1
  have hN : InFixedPolar (t • partitionValue h.W X) := (fixed_polar_tangent_realization h).smul _ _ (polar_partitionElement hX)
  rw [← smul_box_smul_same, (dist_box_and_assoc_of_indep hi hN ((stabilizer_fixed_closed_subcone X).1.smul _ _ (partitionElement_fixedByStabilizer hX))
    ((stabilizer_fixed_closed_subcone Y).1.smul _ _ (partitionElement_fixedByStabilizer hY)) ((stabilizer_fixed_closed_subcone Y).1.smul _ _ (partitionElement_fixedByStabilizer hY))).2, ← smul_box,
    ← (partitionElement_pair_of_indep hi).1]

private theorem mix_rows_box_smul_eq_finset_box_sum {h : LocalExpansionData L} {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : SampleDomain → (∀ α, G α)} (hV : Uniform2 (pair2 V E')) :
    mixRows h.W (fun α ω => V ω α) s ⊞₂ s₀ • partitionValue h.W E' =
      coneSum Finset.univ fun α => s α • partitionValue h.W (pair2 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • partitionValue h.W (fun ω => E' ω α) := by
  haveI : h.W.IsDense := h.toExt.isDense
  have hEPrimeNondeg : Uniform2 E' := Uniform2.snd hV
  have hEPrimeLoc : ∀ α, Loc fun ω => E' ω α := fun α => loc_apply2 hEPrimeNondeg.1 α
  have hVLoc : ∀ α, Loc fun ω => V ω α := fun α => loc_apply2 (Uniform2.of_pair_left hV).1 α
  have hEPrimeFamily : mutuallyIndep fun α ω => E' ω α := ((nondegenerate_family_iff (E := fun α ω => E' ω α)).mp hEPrimeNondeg).2
  have h1 : mixRows h.W (fun α ω => E' ω α) 1 = partitionValue h.W E' := mix_rows_one_eq_partition_element h.W hEPrimeFamily hEPrimeLoc
  have hF : s₀ • partitionValue h.W E' = coneSum Finset.univ fun α => s₀ • partitionValue h.W (fun ω => E' ω α) := by
    rw [← h1]
    unfold mixRows
    rw [smul_box_sum]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, G α) × (∀ α, G α) ≃ ∀ α, G α × G α :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : Uniform2 fun ω α => (V ω α, E' ω α) := Locality.nondegenerate_comp_equiv hV e
  have hIP : mutuallyIndep fun α ω => (V ω α, E' ω α) :=
    ((nondegenerate_family_iff (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, Invariant2 (fun ω => (V ω α, E' ω α)) (s α • partitionValue h.W (fun ω => V ω α)) ∧
      InFixedPolar (s α • partitionValue h.W (fun ω => V ω α)) := fun α =>
    ⟨(stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer (hVLoc α)).mono fun ω ω' h => congrArg Prod.fst h),
      (fixed_polar_tangent_realization h).smul _ _ (polar_partitionElement (hVLoc α))⟩
  have hx' : ∀ α, Invariant2 (fun ω => (V ω α, E' ω α)) (s₀ • partitionValue h.W (fun ω => E' ω α)) ∧
      InFixedPolar (s₀ • partitionValue h.W (fun ω => E' ω α)) := fun α =>
    ⟨(stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer (hEPrimeLoc α)).mono fun ω ω' h => congrArg Prod.snd h),
      (fixed_polar_tangent_realization h).smul _ _ (polar_partitionElement (hEPrimeLoc α))⟩
  obtain ⟨-, -, hb⟩ := independent_boxSum_identities h hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (coneSum Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (Uniform2.linear_independent_of_cover hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := smul_box_add_smul_of_indep (h := h) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem interp_le_partition {h : LocalExpansionData L} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : SampleDomain → (∀ α, G α) => mixRows h.W (fun α ω => E ω α) s) (fun E => s₀ • partitionValue h.W E) := by
  intro E E' hE
  have hD : Uniform2 (pair2 (fun ω => E ω + E' ω) E') := Uniform2.pair_add_comp_left hE id
  refine (mix_rows_box_smul_eq_finset_box_sum hs hD).trans (Eq.trans ?_ (mix_rows_box_smul_eq_finset_box_sum hs hE).symm)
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

end ZeroEstimates.Field.Quantitative2
