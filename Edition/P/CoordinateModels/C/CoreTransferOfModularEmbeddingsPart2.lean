/- Reading edition
Pushes prime-power combinations along a core map, transferring combination laws, block
data and admissibility, and realizes Gaussian embeddings through dimension-preserving
filtration maps.
-/

module
public import P.CoordinateModels.T.TameSubmoduleFiltrationLawsPart2
public import P.PrimeCoordinates.M.MatrixStepsAndFiltrationProfiles
public import P.PrimeCoordinates.D.DenseCorePushforwardTransportPart2
import P.CoordinateModels.P.PullbackAlongDimensionPreservingMapsPart2
import all P.PrimeCoordinates.D.DenseCorePushforwardTransportPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime]

theorem exists_equivariant_realization {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m → M.F} (h : IsGaussianEmbedding m κ ζ)
    (inv : InvariantAction.MatrixDimInvariant (fun N : {N : Condition p m // isTame N} => ζ N.1)
      fun (g : LinearGroup p m) N => ⟨modularAction g N.1, N.2.modularAction g⟩)
    (hExistsOpposite : ∀ l j, j ≤ m + 1 → ∃ o, Filtration2.IsOpposite (ζ (linearCombo (PrimeCoordinates.survives (1 : LinearGroup p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = linearCombo (PrimeCoordinates.survives (1 : LinearGroup p m) l) j') ∨ compatibleAt 1 l N →
        Filtration2.CancelsOnSteps (ζ (linearCombo (PrimeCoordinates.survives (1 : LinearGroup p m) l) j)) o (ζ N)) :
    ∃ (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (X : TorusOrbits m Ω κ) (φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ),
      ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = ζ N := by
  obtain ⟨Ω, φ, hφ, a, x, mass, hx, move⟩ := InvariantAction.exists_action_of_matrixDimInvariant
    (fun N => Subtype.ext (actOn_one N.1)) (fun g g' N => Subtype.ext (actOn_mul g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [act_bot] using h.bot
  classical
  let extendedX : Condition p m → Ω.F := fun N => if hN : isTame N then x ⟨N, hN⟩ else 0
  have e₀ : ∀ N (hN : isTame N), extendedX N = x ⟨N, hN⟩ := fun N hN => dite_eq_left hN
  have e : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (extendedX N) = ζ N := fun N hN => by rw [e₀ N hN, hx]
  refine ⟨Ω, ⟨⟨a.toGroupAction2, a.size2⟩, extendedX, h.pull φ (hφ Unit) e mass, fun g N hN => ?_, fun g l j hj => ?_⟩,
    φ, hφ, e⟩
  · rw [e₀ N hN, e₀ _ (hN.modularAction g)]; exact move g _
  obtain ⟨o, hSlotMembership, hSlotIndex⟩ := hExistsOpposite l j hj
  have kl : FiniteRankModel.PreservesDim (φ.comp (a.hom g⁻¹)) := fun ι _ S => (hφ ι _).trans (a.size2 g⁻¹ ι S)
  have back : ∀ N, isTame N → FiniteRankModel.mapFiltration _ (kl Unit) (extendedX N) = ζ (modularAction g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.modularAction g⁻¹), e₀ N hN, e₀ _ (hN.modularAction g⁻¹), ← move g⁻¹ ⟨N, hN⟩]
    rfl
  have hInvLinearComboEq : ∀ i, modularAction g⁻¹ (linearCombo (PrimeCoordinates.survives g l) i) = linearCombo (PrimeCoordinates.survives 1 l) i := fun i => by
    rw [act_linePoint, ← inv_mul_cancel g]; rfl
  have hg : ∀ i, isTame (linearCombo (PrimeCoordinates.survives g l) i) := fun _ => admissible_span_of_finite (Set.toFinite _)
  refine ⟨M, _, kl, o, by rw [back _ (hg j), hInvLinearComboEq]; exact hSlotMembership, fun N hN => ?_⟩
  have hN' : isTame N := hN.elim (fun ⟨i, _, hi⟩ => hi ▸ hg i) compatibleAt.is_tame
  rw [back _ (hg j), back _ hN', hInvLinearComboEq]
  refine hSlotIndex _ (hN.imp (fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [e, hInvLinearComboEq]⟩) fun h => ?_)
  simpa only [inv_mul_cancel] using h.modularAction g⁻¹

variable [NeZero p] {W : ResidueClosureModel p} (c : Core W) {n : ℕ}

def pushforwardFrame (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination c.W' n) : EffectiveMixedShimuraModelForm.PrimePowerCombination W n := fun E a => c.shiftIncrement (ζ E a)

omit [NeZero p] in
private theorem pushforward_shifted_step (l : ℝ≥0) {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) :
    c.shiftIncrement (EffectiveMixedShimuraModelForm.component2 c.W' l Z) = EffectiveMixedShimuraModelForm.component2 W l Z := by
  rw [EffectiveMixedShimuraModelForm.component2, c.pushforward_smul]
  exact congrArg (l • ·) (c.pushforward_partitionElement h)

omit [NeZero p] in
private theorem map_filtration_core_comp {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleModel.Hom c.W'.M.toSubmoduleModel}
    (h : FiniteRankModel.PreservesDim φ) (x : Ω.F) :
    FiniteRankModel.mapFiltration (c.φ.comp φ) (h.comp c.size2 Unit) x = c.shiftIncrement (FiniteRankModel.mapFiltration φ (h Unit) x) := rfl

theorem frame_laws_pushforward {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : EffectiveMixedShimuraModelForm.PrimePowerCombinationLaws ζ κ κ₁ l) :
    EffectiveMixedShimuraModelForm.PrimePowerCombinationLaws (pushforwardFrame c ζ) κ κ₁ l where
  add E a b hE := by simp only [pushforwardFrame, h.add E a b hE, c.pushforward_add]
  smul E t a hE := by simp only [pushforwardFrame, h.smul E t a hE, c.pushforward_smul]
  gram E a b hE := by simp only [pushforwardFrame, (c.gram_norm_pushforward _ _).1, h.gram E a b hE]
  sub E i a hE ha := by simp only [pushforwardFrame, h.sub E i a hE ha]
  hEquivariant E a g hE := by simp only [pushforwardFrame, ← c.pushforward_action, h.hEquivariant E a g hE]
  shearMatrix E a α γ β χ ne hβ hE hl := by simp only [pushforwardFrame, h.shearMatrix E a α γ β χ ne hβ hE hl]
  independent_shift E Z f a hE hDataZ ha := by
    simp only [pushforwardFrame, ← pushforward_shifted_step c l hDataZ.2.1, ← c.pushforward_add, h.independent_shift E Z f a hE hDataZ ha]
  mod E E' a hE hRenamed := by simpa only [pushforwardFrame, c.isometry_pushforward.dist_eq] using h.mod E E' a hE hRenamed
  independentZeta E Z a hE hDataZ := by
    show pairing2 (c.shiftIncrement _) _ = _
    rw [← pushforward_shifted_step c 1 (hDataZ.1.pair2 hDataZ.2.1), (c.gram_norm_pushforward _ _).1]
    exact h.independentZeta E Z a hE hDataZ
  combination_mem E a _ := (c.mem_range_iff_generated _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE hDataZ hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.generated_fixed_iff_exists_lift.1 hy
    obtain ⟨x', hx', rfl⟩ := c.generated_fixed_iff_exists_lift.1 hy'
    simpa only [pushforwardFrame, ← c.pushforward_add, c.isometry_pushforward.dist_eq] using h.prod E Z a b x x' hE hDataZ hx hx'
  mean E a hE := by simp only [pushforwardFrame, (c.measure_first_moment_pushforward _).2, h.mean E a hE]
  tail E a A hE := by
    simp only [pushforwardFrame, ← c.shift_commute, c.isometry_pushforward.dist_eq, (c.gram_norm_pushforward (ζ E a) (ζ E a)).2]
    exact h.tail E a A hE

private def transportBlockData {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ}
    {E : σ × Bool → SampleDomain → ZMod (p ^ n)} (b : BlockData ζ κ j E) : BlockData (pushforwardFrame c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  size2 β := (b.size2 β).comp c.size2
  trace_zero_on_real_span β β' N N' ne hN hN' := by
    rw [map_filtration_core_comp c (b.size2 β), map_filtration_core_comp c (b.size2 β'), (c.gram_norm_pushforward _ _).1]
    exact b.trace_zero_on_real_span β β' N N' ne hN hN'
  shiftValue β y i hi := congrArg c.shiftIncrement (b.shiftValue β y i hi)
  unitValue β i hi := congrArg c.shiftIncrement (b.unitValue β i hi)

theorem IsAdmissibleZeta.shiftIncrement {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination c.W' n} {κ : ℝ} (h : IsAdmissibleZeta ζ κ) : IsAdmissibleZeta (pushforwardFrame c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, hz⟩ := h.zeta; ⟨κ₁, l, frame_laws_pushforward c hz⟩
  normal E a hE := by
    show MatchedGenerated (c.shiftIncrement (ζ E a))
    rw [MatchedGenerated, (c.measure_first_moment_pushforward _).1, (c.gram_norm_pushforward (ζ E a) (ζ E a)).2]
    exact h.normal E a hE
  blocks j E hj hE := let ⟨b⟩ := h.blocks j E hj hE; ⟨transportBlockData c b⟩

end AuxiliaryTheory.CoordinateModels
