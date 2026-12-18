/- Reading edition
Defines torus products along words of level vectors and proves they transport along
filtration maps and generator relabelings, then shows a coordinate swap and a fixed
renaming act compatibly on tensor words.
-/

import P.NumberFields.O.OrbitLinesFromOrbitPointsPart3
import P.NumberFields.O.OrbitLineRenamingAssembly

section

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

def CancelsOnSteps {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (WittCoordinates3 p))
    (M : Matrix B B (ResidueClosureWittVectors p)) : Prop :=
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
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply,
      Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (WittCoordinates3 p)}

theorem cancelsOnSteps_of_congr_mod_pow (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : WittCoordinates3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.CompatibleOrder (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (ResidueClosureWittVectors p)} (hgh : ∀ a b, (p : ResidueClosureWittVectors p) ^ (m + 1) ∣ g a b - h a b)
    (hg : CancelsOnSteps ν C g) :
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
    (hcong : ∀ v v' : WittCoordinates3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.CompatibleOrder (m + 1) v' → v' ∈ C)
    (hAuxClosed : ∀ (g : LinearGroup p m) (v : WittCoordinates3 p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (basisVector f) = basisVector f ∧ modularAction g (hyp 1 f) = hyp 1 f) → liftedGeneratorAction g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : CancelsOnSteps ν C (transvection a b (c : ResidueClosureWittVectors p)) := by
  intro x hx
  have hNuNe : ν a ≠ ν b := hν.ne hab
  have hVanish : ∀ f ∈ F, patchState ν x f = 0 := fun f hf => patchState_apply_of_forall_ne _ (hF f hf)
  have hm := hAuxClosed (transvectionElem (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx hVanish fun f hf =>
    ⟨shear_basis_of_ne _ (hF f hf b).symm, act_shear_hyp (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [liftedGeneratorAction_transvectionElem, Finsupp.erase_single_ne hNuNe.symm, liftLevelVector_single, patch_state_apply_image hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => patchState_apply_of_forall_ne _ (hF f hf))
      fun l => ?_
  · simp [hVanish f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [patch_state_apply_image hν, transvection_mulVec_apply, Finsupp.add_apply, patch_state_apply_image hν,
          Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : ResidueClosureWittVectors p),
          ← mul_sub]
        exact (pow_dvd_zmod_val_cast_sub c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, patch_state_eq_zero_of_not_mem_range _ hl, patch_state_eq_zero_of_not_mem_range _ hl,
          Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem cancelsOnSteps_teichmuller_diagonal [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hUnitClosed : ∀ (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (v : WittCoordinates3 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a) ∈ C) (a : B) (t : (PrimeFieldClosure p)ˣ) :
    CancelsOnSteps ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : PrimeFieldClosure p)))) := by
  intro x hx
  have hs := hUnitClosed (ν a) t _ hx (fun f hf => patchState_apply_of_forall_ne _ (hF f hf)) fun h =>
      hF _ h a rfl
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
  intro hBase hFAux p _ m F C hint hcong hAuxClosed hUnitClosed v hWitness hFamily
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
    obtain ⟨hvSupport, hNeZero101⟩ := hWitness
    rw [IsFrame2, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨hvSupport, Finsupp.mem_support_iff.2 hNeZero101.ne_zero⟩
    exact (hNeZero101.map WittVector.constantCoeff).ne_zero
        (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, hgSpec⟩ := hFAux p v.support Unit w hw
  have hQ := (hBase p (m + 1) (Option v.support) (CancelsOnSteps ν C)
    (fun a b c hab => cancelsOnSteps_transvection hν hF hcong hAuxClosed hab c)
        (fun a t => cancelsOnSteps_teichmuller_diagonal hν hF hUnitClosed a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x
        hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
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

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace SwapRenamingWordCompatibility

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def torusWordProduct {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (L : LevelVector p m → GradingRep M) (D : ℕ) : LevelVector p m → List (LevelVector p m × PrimeFieldClosure p) →
    (EndomorphismAlgebra M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then torusWordProduct L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * torusWordProduct L D
          (v + l.1) u

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ)

theorem energy_eq_affine_line_energy (D : ℕ) (v : LevelVector p m) (u : List (LevelVector p m × PrimeFieldClosure p)) : X.affineTorusWordProduct D v u =
    torusWordProduct X.affineLineGrading D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [EquivariantGaussianEmbedding.affineTorusWordProduct, torusWordProduct, ih]

theorem torusWordProduct_map {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (hΦ : FiniteRankModel.PreservesDim Φ)
    (L : LevelVector p m → GradingRep M)
    (D : ℕ) (v : LevelVector p m) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    Units.map (liftEndo Φ).toMonoidHom (torusWordProduct L D v u) = torusWordProduct (fun w => GradingRep.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [torusWordProduct]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, GradingRep.map_tor, GradingRep.map_tor, ih]

theorem torusWordProduct_relabel {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (L L' : LevelVector p m → GradingRep M) (g : LinearGroup p m)
    (P : AddSubmonoid (LevelVector p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, torusWordProduct L D v u = torusWordProduct L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v hWitness
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hWitness (hu l List.mem_cons_self)
    simp only [List.map_cons, torusWordProduct]
    split_ifs
    · exact ih v hWitness
    · rw [hL v hWitness, hL _ hl, ih _ hl, map_add]

theorem upperStack_map_word (g : LinearGroup p m) (u : List (LevelVector p m × PrimeFieldClosure p)) : activeSum (u.map fun l => (g.1 l.1, l.2)) =
    g.1 (activeSum u) := by
  rw [activeSum, activeSum, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem upper_stack_mem {P : AddSubmonoid (LevelVector p m)} {u : List (LevelVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ u, l.1 ∈ P) :
    activeSum u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem tensor_pow_eq_energy_smul_up (D : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : X.levelOrbitPoint D u =
    unitAction2 (X.affineTorusWordProduct D 0 u) • (X.affineLineGrading (activeSum u)).up := by
  have h := X.shear_smul_word_filtration D 0 u
  rwa [transvectionElem_zero, map_one, one_smul, zero_add] at h

theorem mapFilt_tensorPow {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (hΦ : FiniteRankModel.PreservesDim Φ) (D : ℕ)
    (u : List (LevelVector p m × PrimeFieldClosure p)) :
    mapFilt hΦ (X.levelOrbitPoint D u) = unitAction2 (torusWordProduct (fun w => GradingRep.map hΦ (X.affineLineGrading w)) D 0 u) •
        (GradingRep.map hΦ (X.affineLineGrading (activeSum u))).up := by
  rw [tensor_pow_eq_energy_smul_up, mapFilt_unitAction, energy_eq_affine_line_energy, torusWordProduct_map]
  rfl

theorem mapFilt_act_smul {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (hΦ : FiniteRankModel.PreservesDim Φ) (g : LinearGroup p m)
    (x : Ω.F) :
    mapFilt hΦ (X.a g • x) = mapFilt ((X.act.hom_preserves_rank g).comp hΦ) x :=
  Filtration2.ext (funext fun _ => rfl)

theorem mapFilt_comp {M M' M'' : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} {Ψ : M'.toSubmoduleModel.Hom M''.toSubmoduleModel}
    (hΦ : FiniteRankModel.PreservesDim Φ) (hΨ : FiniteRankModel.PreservesDim Ψ) (x : M.F) : mapFilt (hΦ.comp hΨ) x =
        mapFilt hΨ (mapFilt hΦ x) :=
  Filtration2.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem swap_fix_of_coords_zero {s : LinearGroup p m} {i : ℕ} (hs : IsSwapGenerator s i) {w : LevelVector p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hNeZero101 : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hNeZero101 hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem modularAction_swap_hyp_zero {s : LinearGroup p m} {i : ℕ} (hs : IsSwapGenerator s i) : modularAction s (hyp 1 0) = hyp 1 i := by
  rw [act_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (basisVector _) = basisVector l
      rw [hs, Equiv.swap_apply_self]

theorem mapFilt_swap_lineGrading {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)
    (z : Condition p m → M.F)
    (hz : ∀ N, isTame N → mapFilt hφ (X.ζ N) = z N) {s : LinearGroup p m} {i : ℕ} (hs : IsSwapGenerator s i) {w : LevelVector p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    mapFilt ((X.act.hom_preserves_rank s).comp hφ) (X.affineLineGrading w).up = z (spanSingleton (basisVector i + w)) ∧
      mapFilt ((X.act.hom_preserves_rank s).comp hφ) (X.affineLineGrading w).down2 = z (hyp 1 i) := by
  constructor
  · change mapFilt _ (X.ζ (spanSingleton (basisVector 0 + w.erase 0))) = _
    rw [← mapFilt_act_smul, X.action_smul_zeta s (.inl (Submodule.fg_span_singleton _)), act_span, Set.image_singleton,
        map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), swap_fix_of_coords_zero hs h0 hi, hs,
          Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change mapFilt _ (X.ζ (hyp 1 0)) = _
    rw [← mapFilt_act_smul, X.action_smul_zeta s (.inr (SupportedCoordinates.isCofinite_hyp 0)), modularAction_swap_hyp_zero hs]
    exact hz _ (.inr (SupportedCoordinates.isCofinite_hyp i))

omit [Fact p.Prime] in
theorem coordForm_add (ι : ℕ ↪ ℕ) (a b : LevelVector p m) : coordForm ι (a + b) = coordForm ι a + coordForm ι b := by
  funext ω
  simp [coordForm, PrimeCoordinates.coordLinearForm, Finsupp.sum_add_index', add_mul]

def compatibleCoordSubmonoid (h : finiteRenamingGroup) (g : LinearGroup p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (LevelVector p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ rename2 h (coordForm ι w) = coordForm ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, ai, haMiddle, haLast, ha⟩ ⟨bZero, bi, hbMiddle, hbLast, hb⟩
    refine ⟨by simp [a0, bZero], by simp [ai, bi], by simp [haMiddle, hbMiddle], by simp [haLast, hbLast], ?_⟩
    rw [map_add, coordForm_add, coordForm_add, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [coordForm, PrimeCoordinates.coordLinearForm]

end SwapRenamingWordCompatibility

open SwapRenamingWordCompatibility in
theorem swap_renaming_word_compat : SwapRenamingWordCompatibility := by
  intro hHZ hBasisShift p _ _ W _ D S U lam m hU hUI hWithin ι Ω κ X φ hφ hPhiAux h g s i E u hs hiBound hu huAux hfix
  let K := (X.act.hom_preserves_rank s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ compatibleCoordSubmonoid h g ι i := hu
  have hL : ∀ w ∈ compatibleCoordSubmonoid h g ι i, GradingRep.map (K.comp (W.hActDim h)) (X.affineLineGrading w) =
      GradingRep.map K (X.affineLineGrading (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, hWitness⟩
    obtain ⟨up, down2⟩ := mapFilt_swap_lineGrading X hφ _ hPhiAux hs h0 hi
    obtain ⟨up', hUpAux⟩ := mapFilt_swap_lineGrading X hφ _ hPhiAux hs hg0 hgi
    refine GradingRep.ext ?_ ?_
    · change mapFilt (K.comp (W.hActDim h)) (X.affineLineGrading w).up = mapFilt K (X.affineLineGrading (g.1 w)).up
      rw [mapFilt_comp K (W.hActDim h), up, up']
      have e := hBasisShift p W D S U lam m hU hUI hWithin ι h (basisVector i + w) (basisVector i + g.1 w) (m + 1)
        (isPrimitive2_of_coord_eq_one (l := i) (by simp [hi])) (isPrimitive2_of_coord_eq_one (l := i) (by simp [hgi])) le_rfl
        (by rw [coordForm_add, coordForm_add, ← hWitness]; exact congrArg (· + rename2 h (coordForm ι w)) huAux)
      rwa [linePoint_full, linePoint_full] at e
    · change mapFilt (K.comp (W.hActDim h)) (X.affineLineGrading w).down2 = mapFilt K (X.affineLineGrading (g.1 w)).down2
      rw [mapFilt_comp K (W.hActDim h), down2, hUpAux]
      exact hfix _ (hHZ p W D S U lam m ι i hU hUI hWithin).2
  rw [mapFilt_act_smul, mapFilt_act_smul, show h • mapFilt K (X.levelOrbitPoint E u) = mapFilt (K.comp (W.hActDim h)) (X.levelOrbitPoint E u) from
    Filtration2.ext (funext fun _ => rfl), mapFilt_tensorPow, mapFilt_tensorPow,
        torusWordProduct_relabel _ (fun w => GradingRep.map K (X.affineLineGrading w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    upperStack_map_word, hL _ (upper_stack_mem hu')]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end
