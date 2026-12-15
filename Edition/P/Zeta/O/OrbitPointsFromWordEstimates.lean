/- Reading edition
Constructs orbit points as geometric limits of Frobenius-twisted word sequences, proving
they are well defined, equivariant under generators fixing the base vector, and compatible
with torus scaling.
-/

module

public import P.Zeta.W.WittOrbitLineSpecifications
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.PrimeCoordinates.W.WeightedSupportSystemProperties
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.CoordinateModels.T.TorusConjugatedTransvectionsPart2
public import P.CoordinateModels.T.TorusOrbitPointProducts
public import P.CoordinateModels.C.CoefficientChainsAndTorusOrbits
public import P.Zeta.W.WittCoordinateCongruenceLemmas

@[expose] public section

open Filter
noncomputable section
namespace ZetaTheory.WittFrameConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace OrbitPointsOfWordEstimates
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
theorem generator_apply_zero_of_mem_hyperplane {g : LinearGroup p m} (hH : modularAction g (hyp 1 0) = hyp 1 0) {v : LevelVector p m} (hWitness : v 0 = 0) : g.1 v 0 = 0 :=
  mem_hyp_one_iff.1 (hH.le (Submodule.mem_map_of_mem (mem_hyp_one_iff.2 hWitness)))

omit [Fact p.Prime] in
theorem generator_eq_origin_smul_add_map_erase {g : LinearGroup p m} (hg : g.1 (basisVector 0) = basisVector 0) (v : LevelVector p m) : g.1 v = v 0 • basisVector 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem generator_mul_transvection {g : LinearGroup p m} (hg : g.1 (basisVector 0) = basisVector 0) (hH : modularAction g (hyp 1 0) = hyp 1 0) (u : LevelVector p m) :
    g * transvectionElem 0 u = transvectionElem 0 (g.1 u) * g := by
  have off : ∀ v : LevelVector p m, g.1 (v.erase 0) 0 = 0 := fun v => generator_apply_zero_of_mem_hyperplane hH Finsupp.erase_same
  have zero : ∀ v : LevelVector p m, g.1 v 0 = v 0 := fun v => by
    rw [generator_eq_origin_smul_add_map_erase hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [generator_eq_origin_smul_add_map_erase hg u, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((transvectionElem 0 u).1 v) = (transvectionElem 0 (g.1 u)).1 (g.1 v)
  rw [transvectionElem_apply, transvectionElem_apply, map_add, map_smul, zero, erase]

section Action
variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {g : LinearGroup p m}

theorem act_mul_torus_conjugate (hg : g.1 (basisVector 0) = basisVector 0) (hH : modularAction g (hyp 1 0) = hyp 1 0) (u : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.a g * X.indicatorWeight 0 u D t = X.indicatorWeight 0 (g.1 u) D t * X.a g := by
  have fix : X.actGrading g (X.coordGrading 0) = X.coordGrading 0 := by
    rw [← X.base_grading_zero, X.limitSmul_baseGrading hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (PrimeFieldClosure p)ˣ, X.a g * unitAction2 ((X.coordGrading 0).tor p D s) = unitAction2 ((X.coordGrading 0).tor p D s) * X.a g :=
    fun s => by rw [X.action_mul_torus, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.torusConjugate_zero, X.torusConjugate_zero, mul_one, one_mul]
  · simp only [TorusOrbits.indicatorWeight, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (transvectionElem 0 u)), ← map_mul, generator_mul_transvection hg hH,
      map_mul, mul_assoc, comm]

theorem act_mul_level_product (hg : g.1 (basisVector 0) = basisVector 0) (hH : modularAction g (hyp 1 0) = hyp 1 0) (u : List (LevelVector p m × PrimeFieldClosure p)) (D : ℕ) :
    X.a g * X.levelProduct D u = X.levelProduct D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [TorusOrbits.levelProduct]
  | cons x u ih =>
    simp only [TorusOrbits.levelProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, act_mul_torus_conjugate X hg hH, mul_assoc, ih, mul_assoc]

theorem act_smul_tensor_pow (hg : g.1 (basisVector 0) = basisVector 0) (hH : modularAction g (hyp 1 0) = hyp 1 0) (u : List (LevelVector p m × PrimeFieldClosure p)) (D : ℕ) :
    X.a g • X.scale2 D u = X.scale2 D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [TorusOrbits.scale2, TorusOrbits.scale2, ← mul_smul, act_mul_level_product X hg hH, mul_smul, X.action_smul_zeta g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [modularAction, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def scaleWordCoordinate (a : ℕ) (t : PrimeFieldClosure p) (u : List (LevelVector p m × PrimeFieldClosure p)) : List (LevelVector p m × PrimeFieldClosure p) :=
  u.flatMap fun x => [(x.1 - x.1 a • basisVector a, x.2), (x.1 a • basisVector a, t * x.2)]

theorem scale_coordinate_preserves_zero_at_origin {a : ℕ} (ha : a ≠ 0) (t : PrimeFieldClosure p) {u : List (LevelVector p m × PrimeFieldClosure p)} (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ scaleWordCoordinate a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem word_sum_scale_coordinate_apply (a : ℕ) (t : PrimeFieldClosure p) (u : List (LevelVector p m × PrimeFieldClosure p)) (l : ℕ) :
    wordSum (scaleWordCoordinate a t u) l = if l = a then WittVector.teichmuller p t * wordSum u l else wordSum u l := by
  induction u with
  | nil => simp [scaleWordCoordinate, word_sum_nil]
  | cons x u ih =>
    rw [scaleWordCoordinate, List.flatMap_cons, ← scaleWordCoordinate, word_sum_append, word_sum_cons, word_sum_cons, word_sum_nil,
      word_sum_cons]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, lift_level_vector_apply2, ih, map_mul, add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem scaled_coordinate_word_sum_congr {a : ℕ} (t : PrimeFieldClosure p) {u : List (LevelVector p m × PrimeFieldClosure p)} {w : WittCoordinateVector p}
    (h : (wordSum u).CompatibleOrder (m + 1) w) :
    (wordSum (scaleWordCoordinate a t u)).CompatibleOrder (m + 1) (w.update a (WittVector.teichmuller p t * w a)) := fun l => by
  rw [word_sum_scale_coordinate_apply, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def indexedFrobeniusWord (u : List (LevelVector p m × PrimeFieldClosure p)) : IndexedLevelList p m ℕ := u.map fun x => (x.1, fun i => inverseFrobenius2 i x.2)

def coordinateCoeff (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : MulGroupRing (ℕ → PrimeFieldClosure p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • monoElt fun i => inverseFrobenius2 i x.2).sum

def remainingCoeffChains (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : CoeffChains p m ℕ :=
  toFinsupp2 (u.map fun x => (x.1 - x.1 a • basisVector a, fun i => inverseFrobenius2 i x.2))

theorem int_val_smul_eq_zmod_smul (c : ZMod (p ^ (m + 1))) (v : LevelVector p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem to_finsupp_eq_scale_chain_add_remainder (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    toFinsupp2 (indexedFrobeniusWord u) = scaleChain (coordinateCoeff a u) (basisVector a) + remainingCoeffChains a u := by
  induction u with
  | nil => simp [indexedFrobeniusWord, coordinateCoeff, remainingCoeffChains, toFinsupp2, scaleChain_zero]
  | cons x u ih =>
    simp only [indexedFrobeniusWord, coordinateCoeff, remainingCoeffChains, List.map_cons, List.sum_cons, toFinsupp_cons] at ih ⊢
    rw [ih, scaleChain_add, scaleChain_single, int_val_smul_eq_zmod_smul]
    have e : (Finsupp.single (fun i => inverseFrobenius2 i x.2) x.1 : CoeffChains p m ℕ) =
        Finsupp.single (fun i => inverseFrobenius2 i x.2) (x.1 a • basisVector a) +
          Finsupp.single (fun i => inverseFrobenius2 i x.2) (x.1 - x.1 a • basisVector a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem remaining_coeff_chains_apply_self (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) (s : ℕ → PrimeFieldClosure p) : remainingCoeffChains a u s a = 0 := by
  classical
  induction u with
  | nil => simp [remainingCoeffChains, toFinsupp2]
  | cons x u ih =>
    simp only [remainingCoeffChains, List.map_cons, toFinsupp_cons] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem inverse_frobenius_mul (D : ℕ) (t s : PrimeFieldClosure p) : inverseFrobenius2 D (t * s) = inverseFrobenius2 D t * inverseFrobenius2 D s :=
  map_mul _ t s

theorem mono_elt_mul_zsmul_mono_elt (r s : ℕ → PrimeFieldClosure p) (z : ℤ) : monoElt r * (z • monoElt s) = z • monoElt (r * s) := by
  rw [mul_smul_comm, monoElt, monoElt, monoElt, MonoidAlgebra.single_mul_single, one_mul]

theorem to_finsupp_scaled_coordinate_word (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    toFinsupp2 (indexedFrobeniusWord (scaleWordCoordinate a (t : PrimeFieldClosure p) u)) =
      scaleChain ((monoElt fun i => ((inverseFrobeniusUnit2 i t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) * coordinateCoeff a u) (basisVector a) + remainingCoeffChains a u := by
  induction u with
  | nil => simp [indexedFrobeniusWord, scaleWordCoordinate, coordinateCoeff, remainingCoeffChains, toFinsupp2, scaleChain_zero]
  | cons x u ih =>
    have e : (fun i => inverseFrobenius2 i ((t : PrimeFieldClosure p) * x.2)) =
        (fun i => ((inverseFrobeniusUnit2 i t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) * fun i => inverseFrobenius2 i x.2 :=
      funext fun i => inverse_frobenius_mul i _ _
    simp only [indexedFrobeniusWord, scaleWordCoordinate, coordinateCoeff, remainingCoeffChains, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_cons, toFinsupp_append, toFinsupp_cons] at ih ⊢
    rw [ih, mul_add, scaleChain_add, mono_elt_mul_zsmul_mono_elt, scaleChain_single, int_val_smul_eq_zmod_smul, ← e, show toFinsupp2 ([] : IndexedLevelList p m ℕ) = 0 from rfl]
    abel

section Points
variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

def wordSequence (u : List (LevelVector p m × PrimeFieldClosure p)) (D : ℕ) : Ω.F := X.scale2 D (inverseFrobeniusWord D u)

def IsOrbitPointLimit (w : WittCoordinateVector p) (y : Ω.F) : Prop := ∃ u : List (LevelVector p m × PrimeFieldClosure p), (∀ x ∈ u, x.1 0 = 0) ∧
  (wordSum u).CompatibleOrder (m + 1) w ∧ IsControlledLimit p (wordSequence X u) y

def orbitPoint4 (w : WittCoordinateVector p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (IsOrbitPointLimit X w)

omit [Fact p.Prime] in
theorem controlled_limit_of_eventual_approx {L : Type} [CompleteValuedLattice L] {x x' : ℕ → Filtration2 L} {y : Filtration2 L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : IsControlledLimit p x' y) : IsControlledLimit p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem word_sequence_limit_orbit_point (lim : ControlledLimitLaws) (hcg : WordCongruenceEstimate X) (hca : WordCauchyEstimate X)
    (u : List (LevelVector p m × PrimeFieldClosure p)) (w : WittCoordinateVector p) (hu : ∀ x ∈ u, x.1 0 = 0) (hw : (wordSum u).CompatibleOrder (m + 1) w) :
    IsControlledLimit p (wordSequence X u) (orbitPoint4 X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (wordSequence X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := IsOrbitPointLimit X w) ⟨y, u, hu, hw, hy⟩
  exact controlled_limit_of_eventual_approx (hcg u u' hu hu' (compatible_order_trans2 hw (compatible_order_symm hw'))) hl

theorem act_smul_orbit_point (lim : ControlledLimitLaws) (hcg : WordCongruenceEstimate X) (hca : WordCauchyEstimate X) (g : LinearGroup p m) (w : WittCoordinateVector p)
    (hw : w 0 = 0) (hg : g.1 (basisVector 0) = basisVector 0) (hH : modularAction g (hyp 1 0) = hyp 1 0) :
    X.a g • orbitPoint4 X w = orbitPoint4 X (liftedGeneratorAction g w) := by
  obtain ⟨u, hu, hc⟩ := exists_generated_preimage (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact generator_apply_zero_of_mem_hyperplane hH (hu y hy)
  have hActionRel : IsControlledLimit p (wordSequence X (u.map fun x => (g.1 x.1, x.2))) (X.a g • orbitPoint4 X w) := by
    obtain ⟨c, hc'⟩ := word_sequence_limit_orbit_point X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : wordSequence X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • wordSequence X u D := by
      rw [wordSequence, wordSequence, act_smul_tensor_pow X hg hH]
      simp [inverseFrobeniusWord, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ hActionRel (word_sequence_limit_orbit_point X lim hcg hca _ _ hu'
    (compatible_order_trans2 (compatible_order_symm (lifted_action_word_sum_congr g u)) (lifted_generator_action_congr g hc)))

theorem torus_action_word_sequence_estimate {a : ℕ} (ha : a ≠ 0) (t : (PrimeFieldClosure p)ˣ) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)) • wordSequence X u D)
      (wordSequence X (scaleWordCoordinate a (t : PrimeFieldClosure p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.stable_projectiveNumerator (indexedFrobeniusWord u)).smul fun D i => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 i t))
  rw [to_finsupp_eq_scale_chain_add_remainder a u] at s₁
  have s₂ := X.stable_torus_scale ha (coordinateCoeff a u) (remaining_coeff_chains_apply_self a u) fun i => inverseFrobeniusUnit2 i t
  have s₃ := X.stable_projectiveNumerator (indexedFrobeniusWord (scaleWordCoordinate a (t : PrimeFieldClosure p) u))
  rw [to_finsupp_scaled_coordinate_word a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (LevelVector p m × PrimeFieldClosure p), ∀ D, X.orbitPoint (indexedFrobeniusWord v) D D = wordSequence X v D := fun v D => by
    simp [TorusOrbits.orbitPoint, IndexedLevelList.at, indexedFrobeniusWord, wordSequence, inverseFrobeniusWord, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem torus_action_limit_orbit_point (lim : ControlledLimitLaws) (hcg : WordCongruenceEstimate X) (hca : WordCauchyEstimate X) {a : ℕ} (t : (PrimeFieldClosure p)ˣ)
    (w : WittCoordinateVector p) (ha : a ≠ 0) (hw : w 0 = 0) :
    IsControlledLimit p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)) • orbitPoint4 X w)
      (orbitPoint4 X (w.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := exists_generated_preimage (m := m) w hw
  obtain ⟨c₁, h₁⟩ := word_sequence_limit_orbit_point X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := torus_action_word_sequence_estimate X ha t u
  obtain ⟨c₃, h₃⟩ := word_sequence_limit_orbit_point X lim hcg hca _ _ (scale_coordinate_preserves_zero_at_origin ha _ hu) (scaled_coordinate_word_sum_congr (t : PrimeFieldClosure p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end OrbitPointsOfWordEstimates

open OrbitPointsOfWordEstimates in
theorem orbit_points_of_word_estimates : OrbitPointsOfWordEstimates := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := orbitPoint4 X
           word := fun u w hu hw => word_sequence_limit_orbit_point X lim hcg hca u w hu hw
           move := fun g w hw hg hH => act_smul_orbit_point X lim hcg hca g w hw hg hH
           limit_spec := fun a t w ha hw => torus_action_limit_orbit_point X lim hcg hca t w ha hw }⟩

end ZetaTheory.WittFrameConstruction
