/- Reading edition
Shows that a set of Witt vector coordinates containing all lifted primitive level vectors,
and closed under congruence, lifted generator actions and Teichmüller rescalings, contains
every primitive vector vanishing on a forbidden finite set.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)
open Matrix

namespace PrimitiveClosureCriterion

variable {p : ℕ} [Fact p.Prime]

def patchState {B : Type} [Fintype B] (ν : B → ℕ) (x : B → ResidueClosureWittVectors p) : WittCoordinates3 p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def CancelsOnSteps {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (WittCoordinates3 p)) (M : Matrix B B (ResidueClosureWittVectors p)) : Prop :=
  ∀ x : B → ResidueClosureWittVectors p, patchState ν x ∈ C → patchState ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem patch_state_apply_image (hν : ν.Injective) (x : B → ResidueClosureWittVectors p) (b : B) : patchState ν x (ν b) = x b := by
  rw [patchState, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem patch_state_eq_zero_of_not_mem_range (x : B → ResidueClosureWittVectors p) {l : ℕ} (hl : l ∉ Set.range ν) : patchState ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem patchState_apply_of_forall_ne (x : B → ResidueClosureWittVectors p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : patchState ν x l = 0 :=
  patch_state_eq_zero_of_not_mem_range x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem eq_patch_state_of_eq_on_range (hν : ν.Injective) {w : WittCoordinates3 p} {x : B → ResidueClosureWittVectors p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = patchState ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, patch_state_apply_image hν]
  · rw [h' l hl, patch_state_eq_zero_of_not_mem_range x hl]

theorem lift_level_vector_apply {m : ℕ} (a : LevelVector p m) (l : ℕ) : liftLevelVector a l = ((a l).val : ResidueClosureWittVectors p) := by
  simp [liftLevelVector]

theorem liftLevelVector_single {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    liftLevelVector (Finsupp.single l c) = Finsupp.single l (c.val : ResidueClosureWittVectors p) := by
  ext k
  rw [lift_level_vector_apply]
  by_cases h : l = k <;> simp [h]

theorem liftLevelVector_basisVector {m : ℕ} (l : ℕ) : liftLevelVector (basisVector l : LevelVector p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [liftLevelVector_single, ZMod.val_one, Nat.cast_one]

theorem liftedGeneratorAction_transvectionElem {m : ℕ} (j : ℕ) (u : LevelVector p m) (w : WittCoordinates3 p) :
    liftedGeneratorAction (transvectionElem j u) w = w + w j • liftLevelVector (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, liftLevelVector ((transvectionElem j u).1 (basisVector l)) =
      Finsupp.single l 1 + if l = j then liftLevelVector (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [shear_basis_self, ↓reduceIte]
      ext k
      rw [lift_level_vector_apply, Finsupp.add_apply, Finsupp.add_apply, lift_level_vector_apply]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [shear_basis_of_ne u hl, hl, ↓reduceIte, add_zero, liftLevelVector_basisVector]
  unfold liftedGeneratorAction
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem pow_dvd_zmod_val_cast_sub {m : ℕ} (c : ℤ) :
    (p : ResidueClosureWittVectors p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : ResidueClosureWittVectors p) - (c : ResidueClosureWittVectors p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (ResidueClosureWittVectors p)).map_dvd h

omit [Fact p.Prime] in
theorem act_shear_hyp {m j f : ℕ} {u : LevelVector p m} (hu : u f = 0) : modularAction (transvectionElem j u) (hyp 1 f) = hyp 1 f :=
  modularAction_eq_of_mem_iff fun v => by
    rw [mem_hyp_one_iff, mem_hyp_one_iff, transvectionElem_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem transvection_mulVec_apply [DecidableEq B] (a b : B) (c : ResidueClosureWittVectors p) (x : B → ResidueClosureWittVectors p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply, Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (WittCoordinates3 p)}

theorem cancelsOnSteps_of_congr_mod_pow (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : WittCoordinates3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.CompatibleOrder (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (ResidueClosureWittVectors p)} (hgh : ∀ a b, (p : ResidueClosureWittVectors p) ^ (m + 1) ∣ g a b - h a b) (hg : CancelsOnSteps ν C g) :
    CancelsOnSteps ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => patchState_apply_of_forall_ne _ (hF f hf))
    (fun f hf => patchState_apply_of_forall_ne _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [patch_state_apply_image hν, patch_state_apply_image hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [patch_state_eq_zero_of_not_mem_range _ hl, patch_state_eq_zero_of_not_mem_range _ hl, sub_zero]
    exact dvd_zero _

theorem cancelsOnSteps_transvection [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : WittCoordinates3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.CompatibleOrder (m + 1) v' → v' ∈ C)
    (hAuxClosed : ∀ (g : LinearGroup p m) (v : WittCoordinates3 p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (basisVector f) = basisVector f ∧ modularAction g (hyp 1 f) = hyp 1 f) → liftedGeneratorAction g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : CancelsOnSteps ν C (transvection a b (c : ResidueClosureWittVectors p)) := by
  intro x hx
  have hNuNe : ν a ≠ ν b := hν.ne hab
  have hVanish : ∀ f ∈ F, patchState ν x f = 0 := fun f hf => patchState_apply_of_forall_ne _ (hF f hf)
  have hm := hAuxClosed (transvectionElem (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx hVanish fun f hf =>
    ⟨shear_basis_of_ne _ (hF f hf b).symm, act_shear_hyp (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [liftedGeneratorAction_transvectionElem, Finsupp.erase_single_ne hNuNe.symm, liftLevelVector_single, patch_state_apply_image hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => patchState_apply_of_forall_ne _ (hF f hf)) fun l => ?_
  · simp [hVanish f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [patch_state_apply_image hν, transvection_mulVec_apply, Finsupp.add_apply, patch_state_apply_image hν, Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : ResidueClosureWittVectors p),
          ← mul_sub]
        exact (pow_dvd_zmod_val_cast_sub c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, patch_state_eq_zero_of_not_mem_range _ hl, patch_state_eq_zero_of_not_mem_range _ hl, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem cancelsOnSteps_teichmuller_diagonal [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hUnitClosed : ∀ (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (v : WittCoordinates3 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a) ∈ C) (a : B) (t : (PrimeFieldClosure p)ˣ) :
    CancelsOnSteps ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : PrimeFieldClosure p)))) := by
  intro x hx
  have hs := hUnitClosed (ν a) t _ hx (fun f hf => patchState_apply_of_forall_ne _ (hF f hf)) fun h => hF _ h a rfl
  convert hs using 1
  symm
  refine eq_patch_state_of_eq_on_range hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, patch_state_apply_image hν, patch_state_apply_image hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, patch_state_eq_zero_of_not_mem_range _ hl]

end PrimitiveClosureCriterion

open PrimitiveClosureCriterion in
theorem primitive_mem_of_closure_props : PrimitiveClosureCriterion := by
  intro hBase hFAux p _ m F C hint hcong hAuxClosed hUnitClosed v hv hFamily
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have hvZero : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ hvZero)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ hvZero)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (hFamily _ hf)
  let w : Matrix Unit v.support (ResidueClosureWittVectors p) := fun _ l => v l
  have hw : IsFrame2 w := by
    obtain ⟨hvSupport, hvRest⟩ := hv
    rw [IsFrame2, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨hvSupport, Finsupp.mem_support_iff.2 hvRest.ne_zero⟩
    exact (hvRest.map WittVector.constantCoeff).ne_zero (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, hgSpec⟩ := hFAux p v.support Unit w hw
  have hQ := (hBase p (m + 1) (Option v.support) (CancelsOnSteps ν C)
    (fun a b c hab => cancelsOnSteps_transvection hν hF hcong hAuxClosed hab c) (fun a t => cancelsOnSteps_teichmuller_diagonal hν hF hUnitClosed a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => cancelsOnSteps_of_congr_mod_pow hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : patchState ν (Pi.single r 1) ∈ C := by
    have hmem := hint (basisVector (ν r)) ⟨swapBasis p m 0 (ν r), by simp [PrimeCoordinates.basisImage, swapBasis_basisVector]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [liftLevelVector_basisVector] at hmem
    convert hmem using 1
    symm
    refine eq_patch_state_of_eq_on_range hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine eq_patch_state_of_eq_on_range hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, hvZero, r, (hgSpec ()).1]
    · simp [ν, r, (hgSpec ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
