/- Reading edition
Proves Teichmüller word sums congruent modulo p^(m+1) give geometrically close word
sequences, using swap generators, powers of a defect ideal and coordinatewise
decompositions of words.
-/

module

public import P.Zeta.O.OddPrimeTorusOrbitStatements
public import P.CoordinateModels.A.ActiveTorusProductPackings
public import P.CoordinateModels.G.GradingEquivariantAutomorphisms
public import P.CoordinateModels.F.FinitaryTransvectionsAndLevelSets
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.W.WittLiftsAndAdditivityDefects
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.CoordinateModels.T.TorusConjugatedTransvectionsPart2
public import P.CoordinateModels.T.TorusOrbitPointProducts
public import P.CoordinateModels.C.CoefficientChainsAndTorusOrbits
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations
public import P.Zeta.D.DefectIdealPowerCriterion

@[expose] public section

open Filter
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates ZetaTheory.WittFrameConstruction

namespace OddPrimeWordCongruenceEstimate


section Swap
variable {p m : ℕ}

def swapElem (a b : ℕ) : LinearGroup p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem swap_elem_apply (a b : ℕ) (v : LevelVector p m) (l : ℕ) : (swapElem a b : LinearGroup p m).1 v l = v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem swap_elem_basis_vector (a b l : ℕ) : (swapElem a b : LinearGroup p m).1 (basisVector l) = basisVector (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_eq_zero_iff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem swap_elem_apply_zero (v : LevelVector p m) : (swapElem a b : LinearGroup p m).1 v 0 = v 0 := by
  rw [swap_elem_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swap_elem_basis_vector_zero : (swapElem a b : LinearGroup p m).1 (basisVector 0) = basisVector 0 := by
  rw [swap_elem_basis_vector, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swap_elem_mul_transvection (u : LevelVector p m) :
    swapElem a b * transvectionElem 0 u = transvectionElem 0 ((swapElem a b : LinearGroup p m).1 u) * swapElem a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (swapElem a b : LinearGroup p m).1 (u.erase 0) = ((swapElem a b : LinearGroup p m).1 u).erase 0 := by
    ext l
    rw [swap_elem_apply, Finsupp.erase_apply, Finsupp.erase_apply, swap_elem_apply]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((swap_eq_zero_iff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (swap_eq_zero_iff ha hb l).1 hl)]
  rw [transvectionElem_apply, transvectionElem_apply, map_add, map_smul, e, swap_elem_apply_zero ha hb]

theorem swap_elem_preserves_single_zero : mapsLevels (swapElem a b : LinearGroup p m) (Finsupp.single 0 1) (Finsupp.single 0 1) := fun c => by
  have e : (swapElem a b : LinearGroup p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [modularAction, levelSet, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section PairingTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type} {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_mul_torus_conjugate (u : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.a (swapElem a b) * X.indicatorWeight 0 u D t = X.indicatorWeight 0 ((swapElem a b : LinearGroup p m).1 u) D t * X.a (swapElem a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [TorusOrbits.torusConjugate_zero, TorusOrbits.torusConjugate_zero, mul_one, one_mul]
  · have c := IteratedTorusShears.commute_tor_of_preserves_grading X (swap_elem_preserves_single_zero (p := p) (m := m) ha hb) D t
    have hS : X.a (swapElem a b) * X.a (transvectionElem 0 u) = X.a (transvectionElem 0 ((swapElem a b : LinearGroup p m).1 u)) * X.a (swapElem a b) := by
      rw [← map_mul, ← map_mul, swap_elem_mul_transvection ha hb]
    rw [TorusOrbits.indicatorWeight, TorusOrbits.indicatorWeight, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val, map_inv]
    set A := X.a (swapElem a b)
    set T := unitAction2 ((X.coordGrading 0).tor p D t)
    have hATComm : A * T = T * A := c.eq
    have hATInvComm : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (transvectionElem 0 u) * T) = (A * T⁻¹) * X.a (transvectionElem 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (transvectionElem 0 u)) * T := by rw [hATInvComm]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (transvectionElem 0 ((swapElem a b : LinearGroup p m).1 u)) * (A * T) := by rw  [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (transvectionElem 0 ((swapElem a b : LinearGroup p m).1 u)) * T * A := by rw [hATComm]; simp only [mul_assoc]

theorem swap_mul_level_product (D : ℕ) (w : List (LevelVector p m × PrimeFieldClosure p)) :
    X.a (swapElem a b) * X.levelProduct D w =
      X.levelProduct D (w.map fun l => ((swapElem a b : LinearGroup p m).1 l.1, l.2)) * X.a (swapElem a b) := by
  induction w with
  | nil => simp [TorusOrbits.levelProduct]
  | cons l w ih =>
    simp only [TorusOrbits.levelProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, swap_mul_torus_conjugate X ha hb, mul_assoc, ih, mul_assoc]

theorem swap_smul_zeta_basis_vector_zero : X.a (swapElem a b) • X.ζ (toFamily2 (basisVector 0)) = X.ζ (toFamily2 (basisVector 0)) := by
  rw [X.action_smul_zeta _ (admissible_line _), modularAction_span_singleton, swap_elem_basis_vector_zero ha hb]

theorem swap_smul_orbit_point (w : IndexedLevelList p m ι) (D : ℕ) (i : ι) :
    X.a (swapElem a b) • X.orbitPoint w D i = X.orbitPoint (w.map fun l => ((swapElem a b : LinearGroup p m).1 l.1, l.2)) D i := by
  rw [TorusOrbits.orbitPoint, TorusOrbits.orbitPoint, TorusOrbits.scale2, TorusOrbits.scale2, ← mul_smul, swap_mul_level_product X ha hb, mul_smul, swap_smul_zeta_basis_vector_zero X ha hb]
  simp [IndexedLevelList.at, List.map_map, Function.comp_def]

omit ha hb in
theorem to_finsupp_map_swap (w : IndexedLevelList p m ι) :
    toFinsupp2 (w.map fun l => ((swapElem a b : LinearGroup p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (swapElem a b : LinearGroup p m).1.toLinearMap.toAddMonoidHom (toFinsupp2 w) := by
  induction w with
  | nil => simp [toFinsupp2]
  | cons l w ih =>
    rw [List.map_cons, toFinsupp_cons, toFinsupp_cons, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem packed_stages_swap_projective_numerator (x : CoeffChains p m ι) :
    UniformGeometricApprox p (fun D i => X.a (swapElem a b) • X.projectiveNumerator x D i)
      (X.projectiveNumerator (Finsupp.mapRange.addMonoidHom (swapElem a b : LinearGroup p m).1.toLinearMap.toAddMonoidHom x)) :=
  (UniformGeometricApprox.of_eq2 fun D i => by rw [TorusOrbits.projectiveNumerator, swap_smul_orbit_point X ha hb]).trans
    ((X.stable_projectiveNumerator _).trans (UniformGeometricApprox.of_eq2 fun D i => by rw [to_finsupp_map_swap, toFinsupp_toList]))
end PairingTheory

theorem packed_stages_defect_chain_zero {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : MulGroupRing (ι → PrimeFieldClosure p)} (hδ : δ ∈ defectIdeal (ι → PrimeFieldClosure p) ^ (m + 1)) :
    UniformGeometricApprox p (X.projectiveNumerator (scaleChain δ (basisVector a))) (X.projectiveNumerator (0 : CoeffChains p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (swapElem 1 a : LinearGroup p m).1.toLinearMap.toAddMonoidHom (scaleChain δ (basisVector 1)) =
      scaleChain δ (basisVector a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, scaleChain_apply, scaleChain_apply]
    change (swapElem 1 a : LinearGroup p m).1 (δ.coeff t • basisVector 1) = _
    rw [map_zsmul, swap_elem_basis_vector, Equiv.swap_apply_left]
  have h₁ := (X.packed_of_sub_mem_pow (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ => X.a (swapElem 1 a)
  rw [scaleChain_zero] at h₁
  have h₂ := packed_stages_swap_projective_numerator X one_ne_zero ha (scaleChain δ (basisVector 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (UniformGeometricApprox.of_eq2 fun D i => ?_))
  rw [TorusOrbits.projectiveNumerator_zero, swap_smul_zeta_basis_vector_zero X one_ne_zero ha]

section CMFieldProperties2
variable {p m : ℕ} [Fact p.Prime]

def inverseFrobeniusSequence2 (p : ℕ) [Fact p.Prime] : PrimeFieldClosure p →+* (ℕ → PrimeFieldClosure p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (PrimeFieldClosure p) p i).symm : PrimeFieldClosure p ≃+* PrimeFieldClosure p).toRingHom

def inverseFrobeniusWord2 (u : List (LevelVector p m × PrimeFieldClosure p)) : IndexedLevelList p m ℕ := u.map fun l => (l.1, inverseFrobeniusSequence2 p l.2)

theorem tensor_pow_eq_orbit_point_diagonal {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) (D : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    X.scale2 D (inverseFrobeniusWord D u) = X.orbitPoint (inverseFrobeniusWord2 u) D D := by
  simp only [TorusOrbits.orbitPoint, IndexedLevelList.at, inverseFrobeniusWord2, inverseFrobeniusWord, List.map_map, Function.comp_def]
  rfl

def coordWord (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : MulGroupRing (ℕ → PrimeFieldClosure p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • monoElt (inverseFrobeniusSequence2 p l.2)).sum

theorem sum_val_smul_basis_vector_eq (S : Finset ℕ) (w : LevelVector p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (basisVector a : LevelVector p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)), smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem to_finsupp_eq_sum_scale_chain_coord_word (S : Finset ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    toFinsupp2 (inverseFrobeniusWord2 u) = ∑ a ∈ S, scaleChain (coordWord a u) (basisVector a) := by
  induction u with
  | nil => simp [inverseFrobeniusWord2, toFinsupp2, coordWord, scaleChain_zero]
  | cons l u ih =>
    have e : inverseFrobeniusWord2 (l :: u) = (l.1, inverseFrobeniusSequence2 p l.2) :: inverseFrobeniusWord2 u := rfl
    rw [e, toFinsupp_cons, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [coordWord, List.map_cons, List.sum_cons, scaleChain_add, Finset.sum_add_distrib, scaleChain_single]
    rw [← Finsupp.single_finsetSum, sum_val_smul_basis_vector_eq S l.1 (hS l List.mem_cons_self)]

theorem witt_eval_coord_word_eq_map_word_sum (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    doubleLowerThreshold p (ℕ → PrimeFieldClosure p) (coordWord a u) = WittVector.map (inverseFrobeniusSequence2 p) (wordSum u a) := by
  induction u with
  | nil => simp [coordWord, wordSum]
  | cons l u ih =>
    have e : wordSum (l :: u) = WittVector.teichmuller p l.2 • liftLevelVector l.1 + wordSum u := by
      simp [wordSum]
    simp only [coordWord, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, witt_monoElt, Finsupp.smul_apply, liftLevelVector, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast, mul_comm]
end CMFieldProperties2

private theorem perfect_ring_residue_sequences (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → PrimeFieldClosure p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PrimeFieldClosure p) (p := p)).comp_left⟩

theorem coord_word_sub_mem_defect_ideal_pow {p m : ℕ} [Fact p.Prime] {u u' : List (LevelVector p m × PrimeFieldClosure p)}
    (h : (wordSum u).CompatibleOrder (m + 1) (wordSum u')) (a : ℕ) :
    coordWord a u - coordWord a u' ∈ defectIdeal (ℕ → PrimeFieldClosure p) ^ (m + 1) := by
  have := perfect_ring_residue_sequences p
  refine mem_defect_ideal_pow_of_pow_dvd_witt_eval p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (inverseFrobeniusSequence2 p) c, ?_⟩
  rw [map_sub, witt_eval_coord_word_eq_map_word_sum, witt_eval_coord_word_eq_map_word_sum, ← map_sub, hc, map_mul, map_pow, map_natCast]

section Sampling
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

theorem packed_stages_add_defect_chain (z : CoeffChains p m ι) {a : ℕ} (ha : a ≠ 0) {δ : MulGroupRing (ι → PrimeFieldClosure p)}
    (hδ : δ ∈ defectIdeal (ι → PrimeFieldClosure p) ^ (m + 1)) : UniformGeometricApprox p (X.projectiveNumerator (z + scaleChain δ (basisVector a))) (X.projectiveNumerator z) :=
  (X.stable_chainAction_add z _).symm.trans (((packed_stages_defect_chain_zero X ha hδ).smul fun D i => X.chainAction z D i).trans
    ((X.stable_chainAction_add z 0).trans (UniformGeometricApprox.of_eq2 fun D i => by rw [add_zero])))

theorem packed_stages_add_sum_defect_chains (z : CoeffChains p m ι) (S : Finset ℕ) (δ : ℕ → MulGroupRing (ι → PrimeFieldClosure p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ defectIdeal (ι → PrimeFieldClosure p) ^ (m + 1)) :
    UniformGeometricApprox p (X.projectiveNumerator (z + ∑ a ∈ S, scaleChain (δ a) (basisVector a))) (X.projectiveNumerator z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using UniformGeometricApprox.refl2 _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (scaleChain _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (packed_stages_add_defect_chain X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end Sampling

end OddPrimeWordCongruenceEstimate

open OddPrimeWordCongruenceEstimate in
theorem odd_prime_word_congruence_estimate : OddPrimeWordCongruenceEstimate := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 hSupport l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (hSupport l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : toFinsupp2 (inverseFrobeniusWord2 u) = toFinsupp2 (inverseFrobeniusWord2 u') + ∑ a ∈ S, scaleChain (coordWord a u - coordWord a u') (basisVector a) := by
    rw [to_finsupp_eq_sum_scale_chain_coord_word S u (hS u hu fun l hl => List.mem_append_left _ hl),
      to_finsupp_eq_sum_scale_chain_coord_word S u' (hS u' hu' fun l hl => List.mem_append_right _ hl), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, scaleChain_add, scaleChain_neg]
    abel
  have hSupportResult := packed_stages_add_sum_defect_chains X (toFinsupp2 (inverseFrobeniusWord2 u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, coord_word_sub_mem_defect_ideal_pow hc a⟩
  rw [← e] at hSupportResult
  obtain ⟨c, hc⟩ := ((X.stable_projectiveNumerator _).trans hSupportResult).trans (X.stable_projectiveNumerator _).symm
  exact ⟨c, hc.mono fun D hD => by rw [tensor_pow_eq_orbit_point_diagonal, tensor_pow_eq_orbit_point_diagonal]; exact hD D⟩

end ZetaTheory.WittFrameConstruction.WittCoordinates2
