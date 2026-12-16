/- Reading edition
Shows finitary linear maps supported on an initial segment preserve the corresponding
coordinate subspace, defines vector and form tags with their subspaces, and verifies
transport and opposition properties of the associated filtration profile.
-/

module

public import P.AuxiliaryBounds.S.SubspaceLiftOrthogonality

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantAsymptoticLimit
export _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantAsymptoticLimit (transfer_equivariant)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantAsymptoticLimit
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction
export _root_.AuxiliaryTheory.PrimeCoordinates.InvariantAction (FiltrationProfile Tag MatrixDimInvariant dim_matrixSteps_of_hom admissible_coordForm admissible_coordForm_zero_add_one)
export _root_.AuxiliaryTheory.PrimeCoordinates.InvariantAction (admissible_smul_iff matrixSteps)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction.Tag
export _root_.AuxiliaryTheory.PrimeCoordinates.InvariantAction.Tag (move)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction.Tag
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (coordForm_e admissible_coordForm dim_matrix_steps_of_common_opposites)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.InvariantAction

open MetricCone CompleteCATZeroSpace FiniteRankModel Submodule

section MainLemmas

variable {K : Type} [Field K] {N : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrixSteps_ite (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F)
    (α : ι → ℝ) : matrixSteps t (fun i => if c i then x i else y i) α =
      matrixSteps (fun k i => if c i then t k i else 0) x α ⊔
        matrixSteps (fun k i => if c i then 0 else t k i) y α := by
  simp only [matrixSteps, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  split_ifs <;> simp only [SubmoduleModel.Sub.mapVector] <;>
    rw [show Matrix.of (fun _ _ => (0 : K)) = (0 : Matrix κ Unit K) by ext; rfl,
      SubmoduleModel.Sub.map_zero2] <;> simp

theorem hom_dim_invariant (ψ : N.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), size2 (M := N) (ψ.app ι S) = size2 S) {a b : N.F}
    (o : Filtration2.IsOpposite a b) (ha : mapFiltration ψ (hψ Unit) a = a) {x y x' y' : ι → N.F}
    (hx : ∀ i, mapFiltration ψ (hψ Unit) (x i) = x' i) (hy : ∀ i, mapFiltration ψ (hψ Unit) (y i) = y' i)
    (k : ∀ i, Filtration2.CancelsOnSteps a b (x i) ∧ Filtration2.CancelsOnSteps a b (y i))
    (k' : ∀ i, Filtration2.CancelsOnSteps a b (x' i) ∧ Filtration2.CancelsOnSteps a b (y' i)) (c : ι → Prop) [DecidablePred c]
    (t : Matrix κ ι K) (α : ι → ℝ) : size2 (matrixSteps t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      size2 (matrixSteps t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : Filtration2.IsOpposite a (mapFiltration ψ (hψ Unit) b) := ha ▸ FiniteRankModel.isoTransfer_equiv ψ _ o
  have hCancelsLeft := fun i => FiniteRankModel.mapFiltration_cancelsOnSteps_iff ψ (hψ Unit) o (k i).1
  have hCancelsRight := fun i => FiniteRankModel.mapFiltration_cancelsOnSteps_iff ψ (hψ Unit) o (k i).2
  simp only [ha, hx, hy] at hCancelsLeft hCancelsRight
  rw [← hψ κ (matrixSteps t (fun i => if c i then x i else y i ⊞₂ b) α), dim_matrixSteps_of_hom ψ (hψ Unit)]
  have e : (fun i => mapFiltration ψ (hψ Unit) (if c i then x i else y i ⊞₂ b)) =
      fun i => if c i then x' i else y' i ⊞₂ mapFiltration ψ (hψ Unit) b :=
    funext fun i => by split_ifs <;> simp [FiniteRankModel.isoTransfer_add, hx, hy]
  rw [e, matrixSteps_ite, matrixSteps_ite]
  exact dim_matrix_steps_of_common_opposites o o' x' y' (fun i => ⟨(k' i).1, hCancelsLeft i⟩) (fun i => ⟨(k' i).2, hCancelsRight i⟩) _ _ α α

end MainLemmas

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem supportedOn_mono2 {R : Type} [CommRing R] {g : finitaryLinearGroup R} {d d' : ℕ} (h : finitaryLinearGroup.Support2 g d) (hd : d ≤ d') :
    finitaryLinearGroup.Support2 g d' := by
  refine ⟨fun l hl => h.1 l (hd.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hl' | hl'
  · exact (h.2 l hl').trans (Finset.range_subset_range.2 hd)
  · rw [h.1 l hl']
    exact Finsupp.support_single_subset.trans (by simpa using hl)

theorem map_firstCoordsSubmodule_le {g : finitaryLinearGroup (ZMod p)} {d : ℕ} (h : finitaryLinearGroup.Support2 g d) :
    (initialCoordSubspace p d).map g.1.toLinearMap ≤ initialCoordSubspace p d := by
  conv_lhs => rw [initialCoordSubspace, Finsupp.supported_eq_span_single]
  rw [Submodule.map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact mem_firstCoordsSubmodule_iff.2 (h.2 i (by simpa using hi))

theorem map_firstCoordsSubmodule_eq {g : finitaryLinearGroup (ZMod p)} {d : ℕ} (h : finitaryLinearGroup.Support2 g d) (h' : finitaryLinearGroup.Support2 g⁻¹ d) :
    (initialCoordSubspace p d).map g.1.toLinearMap = initialCoordSubspace p d := by
  exact le_antisymm (map_firstCoordsSubmodule_le h) fun v hWitness =>
    ⟨(g⁻¹).1 v, map_firstCoordsSubmodule_le h' ⟨v, hWitness, rfl⟩, g.1.apply_symm_apply v⟩

theorem span_add_sup_span_eq (d d' : CoordSpace p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [span_singleton_le_iff_mem]
  · exact add_mem (mem_sup_left (mem_span_singleton_self d))
      (mem_sup_right (mem_span_singleton_self d'))
  · simpa using sub_mem (mem_sup_left (mem_span_singleton_self (d + d')))
      (mem_sup_right (mem_span_singleton_self d'))

private theorem span_inf_span_eq_bot {u v : CoordSpace p} {φ : CoordDual p} (hu : φ u ≠ 0) (hWitness : φ v = 0) :
    span (ZMod p) {u} ⊓ span (ZMod p) {v} = ⊥ := by
  refine eq_bot_iff.2 fun w ⟨hw, hw'⟩ => ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
  obtain ⟨c', hc⟩ := mem_span_singleton.1 hw'
  have e := congrArg φ hc
  rw [map_smul, map_smul, hWitness, _root_.smul_zero, smul_eq_mul] at e
  simp [(mul_eq_zero.1 e.symm).resolve_right hu]

def Tag.sub2 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (CoordSpace p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ initialCoordSubspace p d₀

def Tag.ImportedBelow (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ initialCoordSubspace p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0

theorem Tag.eventually_importedBelow : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.ImportedBelow d₀ := by
  rintro (d | ⟨φ, hφ⟩)
  · exact eventually_mem_firstCoordsSubmodule d
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    filter_upwards [eventually_ge_atTop N] with d₀ hd i hi using hN i (hd.trans hi)

theorem Tag.ImportedBelow.sub_le_firstCoords {d₀ : ℕ} : ∀ {τ : Tag p}, τ.ImportedBelow d₀ → τ.sub2 d₀ ≤ initialCoordSubspace p d₀ := by
  rintro (d | φ) h
  · exact (span_singleton_le_iff_mem _ _).2 h
  · exact inf_le_right

theorem Tag.sub_move2 {d₀ : ℕ} {g : finitaryGL p} (hg : (initialCoordSubspace p d₀).map g.1.toLinearMap = initialCoordSubspace p d₀) :
    ∀ τ : Tag p, (τ.move g).sub2 d₀ = (τ.sub2 d₀).map g.1.toLinearMap := by
  rintro (d | φ)
  · simp [Tag.move, Tag.sub2, Submodule.map_span]
  · rw [Tag.move, Tag.sub2, Tag.sub2, Submodule.map_inf _ g.1.injective, hg,
      Submodule.map_equiv_eq_comap_symm, LinearMap.ker_comp]

variable {G : DigitFamily W j} (T : EquivariantAsymptoticLimit (evenAction W j) (initialLiftSum G)) [W.IsDense] {D : WeightedSupportData W} {η l : ℝ}
  (h : WindowBounds p η l) (hG : Good D η l j G)

include h hG

theorem action_compatibility2 {d₀ : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d₀) {g' : CoordSpace p ≃ₗ[ZMod p] CoordSpace p}
    (lift : ∀ a, g' (reduceCoeffs a) = reduceCoeffs (g.1 a)) {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)}
    (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (e : otherSubmodule = baseSubmodule.map g'.toLinearMap) :
    T.b.toFiltration3 g (lowSubspaceValue T baseSubmodule) = lowSubspaceValue T otherSubmodule ∧ T.b.toFiltration3 g (mappedLift T d₀ baseSubmodule) = mappedLift T d₀ otherSubmodule := by
  have hρ : ∀ d, d₀ ≤ d → (evenAction W j).toFiltration3 g (levelContribution G baseSubmodule d) = levelContribution G otherSubmodule d := fun d hd => by
    rw [even_action_to_filtration]
    exact smul_subspace_lift_sum h hG (hB.trans (firstCoordsSubmodule_mono hd)) (supportedOn_mono2 hg hd) fun a => by
      rw [← lift, e]; simp [mem_map_equiv]
  have ev := (eventually_ge_atTop d₀).mono hρ
  refine ⟨?_, by rw [mappedLift, mappedLift, EquivariantAsymptoticLimit.transfer_equivariant, hρ d₀ le_rfl]⟩
  rw [lowSubspaceValue, lowSubspaceValue, T.toFiltration_low g _ (admissible_extension_subspace_lift_sum h hG hB)]
  exact T.low_congr ((admissible_extension_subspace_lift_sum h hG hB').congr (ev.mono fun _ e => e.symm)) ev

theorem tagFamily_eq_ite {d₀ : ℕ} : ∀ {τ : Tag p}, τ.ImportedBelow d₀ →
    Sum.elim (fun d => lowSubspaceValue T (span (ZMod p) {d})) (fun φ => T.inducedMap.toFiltration3 (hyperplaneLift D η l G φ.1)) τ =
      if τ.isLeft then lowSubspaceValue T (τ.sub2 d₀) else mappedLift T d₀ (τ.sub2 d₀) ⊞₂ mappedCorrection T D η l d₀ := by
  rintro (d | φ) hb
  · rfl
  · exact functional_eq_mappedLift_ker T h hG φ.2 hb

theorem matrixDimInvariant_tagFamily :
    MatrixDimInvariant (Sum.elim (fun d => lowSubspaceValue T (span (ZMod p) {d})) fun φ => T.inducedMap.toFiltration3 (hyperplaneLift D η l G φ.1))
      (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  obtain ⟨d₀, ha, ha', hi, hi'⟩ := ((eventually_all.2 fun i => Tag.eventually_importedBelow (a i)).and
    ((eventually_all.2 fun i => Tag.eventually_importedBelow (Tag.move g (a i))).and
    ((finitaryLinearGroup.eventually_supportedOn (⟨g.1, g.2⟩ : finitaryLinearGroup (ZMod p))).and
      (finitaryLinearGroup.eventually_supportedOn (⟨g.1, g.2⟩ : finitaryLinearGroup (ZMod p))⁻¹)))).exists
  have hIndexPair := map_firstCoordsSubmodule_eq hi hi'
  obtain ⟨b, -, hb, hl⟩ := exists_surjective_group_reduction (p := p) (n := j)
  obtain ⟨G', hG', hLiftCond⟩ := hl _ d₀ hi
  have lift : ∀ a, g.1 (reduceCoeffs a) = reduceCoeffs (G'.1 a) := fun a => by rw [← hb, hG']
  have s := fun i => Tag.ImportedBelow.sub_le_firstCoords (ha i)
  have s' := fun i => Tag.ImportedBelow.sub_le_firstCoords (ha' i)
  have mv := fun i => action_compatibility2 T h hG hLiftCond lift (s i) (s' i) (Tag.sub_move2 hIndexPair (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  have pe' := fun i => tagFamily_eq_ite T h hG (ha' i)
  simp only [left] at pe'
  simp only [fun i => tagFamily_eq_ite T h hG (ha i), pe']
  exact hom_dim_invariant (T.b.hom G') (T.b.size2 G') (isOpposite_mappedLift_correction T h hG d₀)
    (action_compatibility2 T h hG hLiftCond lift le_rfl le_rfl hIndexPair.symm).2 (fun i => (mv i).1) (fun i => (mv i).2)
    (fun i => ⟨cancelsOnSteps_lowSubspaceValue T h hG (s i), cancelsOnSteps_mappedLift T h hG (s i)⟩)
    (fun i => ⟨cancelsOnSteps_lowSubspaceValue T h hG (s' i), cancelsOnSteps_mappedLift T h hG (s' i)⟩)
    (fun i => (a i).isLeft = true) t α

theorem isOpposite_span_functional {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) :
    Filtration2.IsOpposite (lowSubspaceValue T (span (ZMod p) {d})) (T.inducedMap.toFiltration3 (hyperplaneLift D η l G φ)) := by
  obtain ⟨d₀, hd₀, hb⟩ := ((eventually_mem_firstCoordsSubmodule d).and (Tag.eventually_importedBelow (.inr ⟨φ, hφ⟩))).exists
  have hB := (span_singleton_le_iff_mem _ _).2 hd₀
  rw [functional_eq_mappedLift_ker T h hG hφ hb]
  refine isOpposite_lowSubspaceValue_complement T h hG hB inf_le_right (eq_bot_iff.2 ?_)
    (sup_ker_inf_eq hB (mem_span_singleton_self d) hd)
  rintro v ⟨hWitness, hv', -⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hWitness
  simp_all [LinearMap.mem_ker]

theorem filtrationProfile_tagFamily :
    FiltrationProfile (fun d => lowSubspaceValue T (span (ZMod p) {d})) fun φ => T.inducedMap.toFiltration3 (hyperplaneLift D η l G φ) := by
  have z : (0 : ℕ) < 2 := two_pos
  have w : (1 : ℕ) < 2 := one_lt_two
  have hb : ∀ k, k < 2 → ∀ i, 2 ≤ i → coordForm2 p k (Finsupp.single i 1) = 0 :=
    fun k hk i hi => (coordForm_e k i).trans (if_neg (by omega))
  have H0 := functional_eq_mappedLift_ker T h hG (admissible_coordForm 0) (hb 0 z)
  have H1 := functional_eq_mappedLift_ker T h hG (admissible_coordForm 1) (hb 1 w)
  have hDimTwo := functional_eq_mappedLift_ker T h hG admissible_coordForm_zero_add_one (d₀ := 2) fun i hi => by
    simp [hb 0 z i hi, hb 1 w i hi]
  have m : ∀ i, i < 2 → span (ZMod p) {e p i} ≤ initialCoordSubspace p 2 :=
    fun i hi => (span_singleton_le_iff_mem _ _).2 (single_mem_firstCoordsSubmodule hi)
  have hBasisMemKerInfFirst : ∀ i k, i ≠ k → k < 2 → e p k ∈ LinearMap.ker (coordForm2 p i) ⊓ initialCoordSubspace p 2 :=
    fun i k hik hk => ⟨by simp [LinearMap.mem_ker, coordForm_e, hik], single_mem_firstCoordsSubmodule hk⟩
  have hSupKerCoordOne := sup_ker_inf_eq inf_le_right (hBasisMemKerInfFirst 0 1 zero_ne_one w) (φ := coordForm2 p 1) (by simp [coordForm_e])
  have hCoordZeroPair := span_inf_span_eq_bot (φ := coordForm2 p 0) (u := e p 0) (v := e p 1) (by simp [coordForm_e])
    (by simp [coordForm_e])
  have hPairAux := gram_lowSubspaceValue_eq_zero T h hG (m 0 z) (m 1 w) hCoordZeroPair
  refine ⟨?_, matrixDimInvariant_tagFamily T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_, firstMoment_lowSubspaceValue T h hG (m 0 z),
    isOpposite_span_functional T h hG (admissible_coordForm 0) (by simp [coordForm_e]), hPairAux, ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_eq_bot.2 rfl, lowSubspaceValue_bot T h hG]
  · rw [span_singleton_smul_eq (isUnit_iff_ne_zero.2 hc)]
  · obtain ⟨d₀, hd⟩ := (Tag.eventually_importedBelow (.inr ⟨φ, hφ⟩ : Tag p)).exists
    have hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0 := hd
    rw [functional_eq_mappedLift_ker T h hG ((admissible_smul_iff hc).2 hφ) (fun i hi => by simp [hd i hi]), functional_eq_mappedLift_ker T h hG hφ hd,
      LinearMap.ker_smul _ _ hc]
  · have o := isOpposite_span_functional T h hG (admissible_coordForm 1) (d := e p 1) (by simp [coordForm_e])
    have n0 : 0 ≤ pairing2 (lowSubspaceValue T (span (ZMod p) {e p 0})) (T.inducedMap.toFiltration3 (hyperplaneLift D η l G (coordForm2 p 1))) := by
      rw [H1]
      exact gram_lowSubspaceValue_nonneg T h hG
        ((span_singleton_le_iff_mem _ _).2 (hBasisMemKerInfFirst 1 0 one_ne_zero z)) inf_le_right
    linarith [Filtration2.IsOpposite.inner_add_inner_nonpos o (lowSubspaceValue T (span (ZMod p) {e p 0}))]
  · rw [H0, H1]
    exact gram_mappedLift_eq_zero_of_sup T h hG inf_le_right inf_le_right hSupKerCoordOne
  · have hSpanSumLeFirstTwo : span (ZMod p) {e p 0 + e p 1} ≤ initialCoordSubspace p 2 :=
      (span_singleton_le_iff_mem _ _).2 (add_mem (single_mem_firstCoordsSubmodule z) (single_mem_firstCoordsSubmodule w))
    rw [lowSubspaceValue_box_of_disjoint T h hG hSpanSumLeFirstTwo (m 1 w) (span_inf_span_eq_bot (φ := coordForm2 p 0) (by simp [coordForm_e]) (by simp [coordForm_e])),
      lowSubspaceValue_box_of_disjoint T h hG (m 0 z) (m 1 w) hCoordZeroPair, span_add_sup_span_eq]
  · have hSupKerCoordZero := (sup_comm _ _).trans (sup_ker_inf_eq inf_le_right (hBasisMemKerInfFirst 1 0 one_ne_zero z)
      (φ := coordForm2 p 0 + coordForm2 p 1) (by simp [coordForm_e]))
    have hKerSumInfKerOne : LinearMap.ker (coordForm2 p 0 + coordForm2 p 1) ⊓ initialCoordSubspace p 2 ⊓ (LinearMap.ker (coordForm2 p 1) ⊓ initialCoordSubspace p 2)
        = LinearMap.ker (coordForm2 p 0) ⊓ initialCoordSubspace p 2 ⊓ (LinearMap.ker (coordForm2 p 1) ⊓ initialCoordSubspace p 2) := by
      ext v
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> simp_all
    rw [hDimTwo, H1, H0, mappedLift_box_box T h hG inf_le_right inf_le_right,
      mappedLift_box_box T h hG inf_le_right inf_le_right, hSupKerCoordZero, hSupKerCoordOne, hKerSumInfKerOne]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction
