/- Reading edition
For a uniform pair mod p^(m+1) in a dense model and window weights γ, γ′, the weightedSlopeSum
pairing is (8m+5) logInner p γ γ′. Squared distance is (8m+5) logDistSq p γ γ′.
-/

module
public import P.CoordinateModels.S.ShiftedThreePointFiltrationFamilies
public import P.CoordinateModels.G.GeneratorLevelReductionAndProjection
public import P.CoordinateModels.C.ConeMidpointsAndThreePointLimits

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WeightedProjectiveGeometry
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime]

section NumericalBounds2
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem weightPairing_comm (γ γ' : ℝ → ℝ≥0) : logInner p γ γ' = logInner p γ' γ := by simp only [logInner, mul_comm]
theorem weightPairing_zero_right (γ : ℝ → ℝ≥0) : logInner p γ 0 = 0 := by simp [logInner]
theorem weightPairing_sum_right {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (hf : ∀ i ∈ s, isWindowWeight p (f i)) :
    logInner p γ (∑ i ∈ s, f i) = ∑ i ∈ s, logInner p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightPairing_zero_right]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, isWindowWeight p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, logInner_add_right (hf a (Finset.mem_insert_self a s)).1 (isWindowWeight.sum2 hs).1 hγ.1,
      ih hs]

abbrev scaledWindow (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • windowIndicator η l

omit [Fact p.Prime] in
theorem half_le_lo (h : PrimeCoordinates.WindowParams p η l) : l / 2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.eta_lt_quarter, h.two_le_l]
theorem weightPairing_window_self (h : PrimeCoordinates.WindowParams p η l) : logInner p (scaledWindow η l) (scaledWindow η l) = lo η l ^ 2 * windowLogWidth η := by
  have hLoNonneg : 0 ≤ lo η l := by linarith [half_le_lo h, h.two_le_l]
  rw [← h.window_indicator_moments.1, ← MeasureTheory.integral_const_mul, logInner]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ scaleWindow η l <;> simp [windowIndicator, hμ, hLoNonneg, pow_two]
theorem weightPairing_separated_windows {l' : ℝ} (h : upperWindow η l ≤ lo η l') : logInner p (scaledWindow η l) (scaledWindow η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ scaleWindow η l
  · simp [windowIndicator, show μ ∉ scaleWindow η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [windowIndicator, hμ]
theorem weightPairing_window_sum_self {Λ : Finset ℝ} (h : DigitCombination.SeparatedWindows p η Λ) (hI : ∀ l ∈ Λ, scaleWindow η l ⊆ admissibleWindow p) :
    logInner p (∑ l ∈ Λ, scaledWindow η l) (∑ l ∈ Λ, scaledWindow η l) = ∑ l ∈ Λ, logInner p (scaledWindow η l) (scaledWindow η l) := by
  have pf : ∀ l ∈ Λ, isWindowWeight p (scaledWindow η l) := fun l hl => (isWindowWeight_windowIndicator (hI l hl)).smul _
  rw [weightPairing_sum_right (isWindowWeight.sum2 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [weightPairing_comm, weightPairing_sum_right (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [weightPairing_comm, weightPairing_separated_windows (h.hDisjoint7 l' hl' l hl lt)]
  · exact weightPairing_separated_windows (h.hDisjoint7 l hl l' hl' lt)
theorem scaledWindow_le_restrictedWeight {U : Set ℝ} (h : scaleWindow η l ⊆ U) : scaledWindow η l ≤ identityIndicatorWeight U := fun μ => by
  by_cases hμ : μ ∈ scaleWindow η l
  · simpa [windowIndicator, identityIndicatorWeight, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [windowIndicator, hμ]
theorem window_errors_le_weightPairing (h : PrimeCoordinates.WindowParams p η l) {t : ℝ} (ht : 0 < t) (htLeOne : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * windowLogWidth η) ≤ 4 * t * logInner p (scaledWindow η l) (scaledWindow η l) ∧
      2 * (η * l) ^ 2 * windowLogWidth η ≤ 8 * t * logInner p (scaledWindow η l) (scaledWindow η l) := by
  have eta_pos := h.eta_pos
  have hEtaFactorNonneg : 0 ≤ windowLogWidth η := by linarith [h.windowLogWidth_bounds.1]
  have hHalfLeLo := half_le_lo h
  have one : 1 ≤ lo η l ^ 2 := one_le_pow₀ (by linarith [h.two_le_l])
  have sq : l ^ 2 ≤ 4 * lo η l ^ 2 := by nlinarith [h.two_le_l]
  rw [weightPairing_window_self h]
  have low : η / 2 ≤ lo η l ^ 2 * windowLogWidth η := h.windowLogWidth_bounds.1.trans (le_mul_of_one_le_left hEtaFactorNonneg one)
  have err : 2 * (η * l) ^ 2 * windowLogWidth η ≤ 8 * η ^ 2 * (lo η l ^ 2 * windowLogWidth η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) hEtaFactorNonneg)]
  generalize lo η l ^ 2 * windowLogWidth η = P at low err
  have P0 : 0 ≤ P := by linarith
  have hEtaLeT : η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have : η ^ 2 ≤ t ^ 2 * (2 * P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) eta_pos.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.eta_lt_quarter]
end NumericalBounds2

variable {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : WindowWeightScheme D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

theorem exists_common_flat_orthogonal_pair {A B : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 A B)) : ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧
    (∀ {γ j}, isWindowWeight p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, isWindowWeight p γ → isWindowWeight p γ' → j ≤ n → j' ≤ n → pairing2 (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : Uniform2 fun ω α => ![A, B] α ω := by
    convert hE.comp (uniform_fibers_equiv (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, trace_zero_on_real_span⟩ := S.exists_common_flat_orthogonal_cone two
  have gen : ∀ {γ j} (E : SampleDomain → ZMod (p ^ n)), isWindowWeight p γ → j ≤ n → Cone (S.coneGenerators n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => trace_zero_on_real_span 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩

theorem box_growth_add_weights (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) {A B : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 A B)) : S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨ℒ, flat, mem, -⟩ := exists_common_flat_orthogonal_pair S hE
  obtain ⟨hA, hB, -⟩ := uniform_pair_iff.1 hE
  rw [S.generator_add_weight hγ hγ' hj hA, S.generator_add_weight hγ hγ' hj' hB,
    flat.box_box_comm2 (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]

theorem gram_growth_nonneg (hγ : isWindowWeight p γ) {j : ℕ} (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) {u : W.M.F}
    (hu : FixedByFiniteCoordStabilizer u) : 0 ≤ pairing2 u (S.G γ n j E) :=
  (gram_nonneg_of_le_self (S.up_symmetric hγ hj) (S.generator_mono hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (inner_comm _ _)

variable {m : ℕ} {X Y : SampleDomain → ZMod (p ^ (m + 1))}

abbrev weightedProjectiveTriple (γ : ℝ → ℝ≥0) (X Y : SampleDomain → ZMod (p ^ (m + 1))) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  middleShiftedTriple (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev weightedFirstShiftedTriple (γ : ℝ → ℝ≥0) (X Y : SampleDomain → ZMod (p ^ (m + 1))) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  firstShiftedTriple (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev weightedSlopeSum (γ : ℝ → ℝ≥0) (X Y : SampleDomain → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  finiteSlopeSum (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : Uniform2 (pair2 X Y))
include hE

omit [W.IsDense] in
theorem nondegenerate_pair_add_left : Uniform2 (pair2 (fun ω => X ω + Y ω) Y) := by simpa only [one_mul] using DigitCombination.nondegenerate_shear2 hE 1

theorem weightedProjectiveTriple_add (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (v) : weightedProjectiveTriple S (γ + γ') X Y v = weightedProjectiveTriple S γ X Y v ⊞₂ weightedProjectiveTriple S γ' X Y v := by
  obtain ⟨hX, hY, -⟩ := uniform_pair_iff.1 hE
  simp only [weightedProjectiveTriple, middleShiftedTriple]
  rw [← projectiveTriple_box, box_growth_add_weights S hγ hγ' le_rfl m.le_succ (nondegenerate_pair_add_left hE), S.generator_add_weight hγ hγ' le_rfl hX,
    S.generator_add_weight hγ hγ' le_rfl hY]
theorem weightedFirstShiftedTriple_add (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (v) : weightedFirstShiftedTriple S (γ + γ') X Y v = weightedFirstShiftedTriple S γ X Y v ⊞₂ weightedFirstShiftedTriple S γ' X Y v := by
  obtain ⟨hS, hY, -⟩ := uniform_pair_iff.1 (nondegenerate_pair_add_left hE)
  simp only [weightedFirstShiftedTriple, firstShiftedTriple]
  rw [← projectiveTriple_box, box_growth_add_weights S hγ hγ' le_rfl m.le_succ hE, S.generator_add_weight hγ hγ' le_rfl hS, S.generator_add_weight hγ hγ' le_rfl hY]

omit [W.IsDense] in
theorem projective_triples_property {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, Uniform2 E → determinedBy E (pair2 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (weightedProjectiveTriple S γ X Y v) ∧ P (weightedFirstShiftedTriple S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := uniform_pair_iff.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (uniform_pair_iff.1 (nondegenerate_pair_add_left hE)).1 fun _ _ e =>
    congrArg (fun a : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => a.1 + a.2) e
  exact ⟨projectiveTriple_property x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, projectiveTriple_property (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩

theorem projective_triples_fixedByPair (hγ : isWindowWeight p γ) (v) : Invariant2 (pair2 X Y) (weightedProjectiveTriple S γ X Y v) ∧ Invariant2 (pair2 X Y) (weightedFirstShiftedTriple S γ X Y v) :=
  projective_triples_property S hE (fun x y hx hy => (stabilizer_fixed_closed_subcone _).1.box x hx y hy)
    (fun _ hj _ hUnif fn => ((S.up_symmetric hγ hj).eqv.invariant_of_uniform hUnif).mono fn) v
theorem gram_projective_triples_nonneg (hγ : isWindowWeight p γ) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) (v) :
    0 ≤ pairing2 u (weightedProjectiveTriple S γ X Y v) ∧ 0 ≤ pairing2 u (weightedFirstShiftedTriple S γ X Y v) :=
  projective_triples_property S hE (P := fun x => 0 ≤ pairing2 u x) (fun x y hx hy => (add_nonneg hx hy).trans (inner_add_le_inner_box u x y))
    (fun _ hj _ hUnif _ => gram_growth_nonneg S hγ hj hUnif hu) v

theorem norm_sq_le_gram_projectiveLimits (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (le : γ ≤ γ') :
    norm2 (projectiveLimit p (threePoints p) (weightedProjectiveTriple S γ X Y)) ^ 2 ≤ pairing2 (projectiveLimit p (threePoints p) (weightedProjectiveTriple S γ X Y)) (projectiveLimit p (threePoints p) (weightedProjectiveTriple S γ' X Y)) ∧
    norm2 (projectiveLimit p (threePoints p) (weightedFirstShiftedTriple S γ X Y)) ^ 2 ≤ pairing2 (projectiveLimit p (threePoints p) (weightedFirstShiftedTriple S γ X Y)) (projectiveLimit p (threePoints p) (weightedFirstShiftedTriple S γ' X Y)) := by
  have hGammaDiff : isWindowWeight p (γ' - γ) := hγ'.sub2 hγ.1.1
  have split : γ' = γ + (γ' - γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine norm_sq_le_gram_limit_of_add p (r := weightedProjectiveTriple S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← weightedProjectiveTriple_add S hE hγ hGammaDiff, ← split]
    · exact ((gram_projective_triples_nonneg S hE hGammaDiff ((supportFiberLimit_fixedByStabilizer (fun v _ => (projective_triples_fixedByPair S hE hγ v).1) s).fixed_by_finite_coord_stabilizer hE.1) v).1).trans_eq
        (inner_comm _ _)
  · refine norm_sq_le_gram_limit_of_add p (r := weightedFirstShiftedTriple S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← weightedFirstShiftedTriple_add S hE hγ hGammaDiff, ← split]
    · exact ((gram_projective_triples_nonneg S hE hGammaDiff ((supportFiberLimit_fixedByStabilizer (fun v _ => (projective_triples_fixedByPair S hE hγ v).2) s).fixed_by_finite_coord_stabilizer hE.1) v).2).trans_eq
        (inner_comm _ _)

theorem gram_weightedSlopeSum (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (s : ZMod p) :
    pairing2 (weightedSlopeSum S γ X Y s) (weightedSlopeSum S γ' X Y s) = (8 * m + 5) * logInner p γ γ' := by
  have hShear := DigitCombination.nondegenerate_shear2 hE (s.val : ZMod (p ^ (m + 1)))
  have frame : ∀ {γ}, isWindowWeight p γ → S.G γ (m + 1) (m + 1) X ⊞₂ S.G γ (m + 1) (m + 1) Y =
      S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂ S.G γ (m + 1) (m + 1) Y :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.generator_digit_relation_pow_mul (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, hOrth⟩ := exists_common_flat_orthogonal_pair S hShear
  obtain ⟨hA, hY, -⟩ := uniform_pair_iff.1 hShear
  simp only [weightedSlopeSum, finiteSlopeSum]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) = A at *
  have right : ∀ {z}, z ∈ ℒ → ∀ {γ}, isWindowWeight p γ → pairing2 z ((S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) m Y)) = 2 * pairing2 z (S.G γ (m + 1) (m + 1) A) +
        pairing2 z (S.G γ (m + 1) (m + 1) Y) + pairing2 z (S.G γ (m + 1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', inner_comm _ (S.G γ' _ _ A),
    inner_comm _ (S.G γ' _ (m + 1) Y), inner_comm _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, hOrth hγ' hγ le_rfl le_rfl, hOrth hγ' hγ le_rfl m.le_succ,
    inner_comm (S.G γ' _ (m + 1) Y) (S.G γ _ _ A), inner_comm (S.G γ' _ m Y) (S.G γ _ _ A), hOrth hγ hγ' le_rfl le_rfl,
    hOrth hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, weightPairing_comm γ' γ]
  push_cast
  ring

theorem norm_weightedSlopeSum_sq (hγ : isWindowWeight p γ) (s : ZMod p) : norm2 (weightedSlopeSum S γ X Y s) ^ 2 = (8 * m + 5) * logInner p γ γ := by
  rw [← inner_self, gram_weightedSlopeSum S hE hγ hγ]
theorem dist_weightedSlopeSum_sq (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (s : ZMod p) :
    dist (weightedSlopeSum S γ X Y s) (weightedSlopeSum S γ' X Y s) ^ 2 = (8 * m + 5) * logDistSq p γ γ' := by
  rw [dist_sq_eq_norm_sq_sub_inner, norm_weightedSlopeSum_sq S hE hγ, norm_weightedSlopeSum_sq S hE hγ', gram_weightedSlopeSum S hE hγ hγ', logDistSq_eq hγ.1 hγ'.1]
  ring
theorem weightedSlopeSum_add (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (s : ZMod p) :
    weightedSlopeSum S (γ + γ') X Y s = weightedSlopeSum S γ X Y s ⊞₂ weightedSlopeSum S γ' X Y s := by
  have sum := hγ.add hγ'
  have norm : norm2 (weightedSlopeSum S γ X Y s ⊞₂ weightedSlopeSum S γ' X Y s) ^ 2 = (8 * m + 5) * logInner p (γ + γ') (γ + γ') := by
    rw [normOf_box_sq, norm_weightedSlopeSum_sq S hE hγ, norm_weightedSlopeSum_sq S hE hγ', gram_weightedSlopeSum S hE hγ hγ', logInner_add_right hγ.1 hγ'.1 sum.1,
      weightPairing_comm (γ + γ') γ, weightPairing_comm (γ + γ') γ', logInner_add_right hγ.1 hγ'.1 hγ.1, logInner_add_right hγ.1 hγ'.1 hγ'.1, weightPairing_comm γ' γ]
    ring
  refine eq_add_of_norm_le ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 ?_) ?_
  · rw [norm, norm_weightedSlopeSum_sq S hE sum]
  · rw [norm, gram_weightedSlopeSum S hE sum hγ, gram_weightedSlopeSum S hE sum hγ', logInner_add_right hγ.1 hγ'.1 sum.1, mul_add]
theorem sum_gram_le_gram_weightedSlopeSum {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, isWindowWeight p (f i)) (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, pairing2 u (weightedSlopeSum S (f i) X Y s) ≤ pairing2 u (weightedSlopeSum S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := norm_weightedSlopeSum_sq S hE isWindowWeight.zero_weight s
    rw [weightPairing_zero_right, mul_zero, pow_eq_zero_iff two_ne_zero, normOf_eq_zero] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, inner_zero_right2]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, isWindowWeight p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weightedSlopeSum_add S hE (hf a (Finset.mem_insert_self a t)) (isWindowWeight.sum2 ht)]
    exact (add_le_add le_rfl (ih ht)).trans (inner_add_le_inner_box ..)

end AuxiliaryTheory.CoordinateModels.WeightedProjectiveGeometry
