/- Reading edition
Defines antitone lattice towers bounded below by shifted base lattices, takes their
ultralimits, and shows these limits form a sublattice closed under matrix images, meets
and tensor shifts, assembling a completed measured lattice.
-/

module
public import P.Auxiliary.C.ConstantCopyEmbeddingIntoLimit

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.SubmoduleTheory
open SubmoduleModel SubmoduleModel.Sub
variable {N : MeasuredLattice.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem rel_sup_right_le {M : MeasuredSystem.{0} ℤ} (X Y Z : M.toSubmoduleModel.Sub ι) : M.rel X (Y ⊔ Z) ≤ M.rel X Y := by
  simpa [M.rel_eq_zero_of_le (le_sup_left : Y ≤ Y ⊔ Z)] using M.rel_triangle X Y (Y ⊔ Z)

variable (N ι) in
structure LatticeTower where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shiftedBaseLattice N q ι ≤ a q

namespace LatticeTower
variable (A B : LatticeTower N ι) (C : LatticeTower N κ)

theorem isTower : IsTower (base_proof N) fun q => (A.a q).1 :=
  ⟨fun _ _ h => A.anti h, fun q => (baseSequence_pow q).le.trans (A.ge q)⟩

def ofAntitone (a : ℕ → N.L ι) (h : Antitone a) : LatticeTower N ι where
  a q := a q ⊔ shiftedBaseLattice N q ι
  anti _ _ hq := sup_le_sup (h hq) (shiftedBase_antitone (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def map_const_bot : LatticeTower N ι := ⟨fun q => shiftedBaseLattice N q ι, fun _ _ hq => shiftedBase_antitone (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def supConst (D : N.L ι) : LatticeTower N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def ofTower {s : ℕ → N.toSubmoduleModel.Sub ι} (hs : IsTower (base_proof N) s) (mem : ∀ q, s q ∈ N.L ι) : LatticeTower N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((baseSequence_pow q).ge.trans (hs.ge q))⟩

theorem isTower_map_sup (t : Matrix κ ι ℤ) : IsTower (base_proof N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ h => sup_le_sup (map_mono2 t (A.isTower.anti h)) (C.isTower.anti h), fun q => le_sup_of_le_right (C.isTower.ge q)⟩

def mapSup (t : Matrix κ ι ℤ) : LatticeTower N κ :=
  ofTower (A.isTower_map_sup C t) fun q => N.map3 t _ (A.a q).2 _ (C.a q).2

def infComap (t : Matrix κ ι ℤ) : LatticeTower N ι :=
  ofTower (A.isTower.inf2 (C.isTower.comap2 t)) fun q => N.inf_comap_int_mem t _ (A.a q).2 _ (C.a q).2

variable (r : DegreeCompatible N.toMeasuredSystem (base_proof N))

def ultralimitFiltration : r.N.toSubmoduleModel.Sub ι := r.lim fun q => (A.a q).1

theorem lim_ofAntitone (a : ℕ → N.L ι) (h : Antitone a) : (ofAntitone a h).ultralimitFiltration r = r.lim fun q => (a q).1 := by
  have e := DegreeCompatible.sup_pow_eq_self baseSequence_antitone r (A := fun q => (a q).1) fun _ _ hq => h hq
  simp only [baseSequence_pow] at e
  exact e

theorem lim_baseTower : (map_const_bot : LatticeTower N ι).ultralimitFiltration r = ⊥ := by
  have e := DegreeCompatible.sup_pow_eq_self baseSequence_antitone r (A := fun _ => (⊥ : N.toSubmoduleModel.Sub ι)) antitone_const
  simp only [bot_sup_eq, baseSequence_pow, r.bot] at e
  exact e

theorem lim_supConst (D : N.L ι) : (A.supConst D).ultralimitFiltration r = A.ultralimitFiltration r ⊔ copyIndex r D.1 :=
  r.sup A.isTower.anti antitone_const

theorem lim_mapSup (t : Matrix κ ι ℤ) : (A.mapSup C t).ultralimitFiltration r = (A.ultralimitFiltration r).map t ⊔ C.ultralimitFiltration r :=
  (r.sup (fun _ _ h => map_mono2 t (A.isTower.anti h)) C.isTower.anti).trans
    (congrArg (· ⊔ C.ultralimitFiltration r) (r.map t A.isTower.anti))

theorem lim_infComap (t : Matrix κ ι ℤ) : (A.infComap C t).ultralimitFiltration r = A.ultralimitFiltration r ⊓ (C.ultralimitFiltration r).comap2 t :=
  (r.inf A.isTower (C.isTower.comap2 t)).trans (congrArg (A.ultralimitFiltration r ⊓ ·) (r.comap t C.isTower))

theorem shift_antitone2 (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := (N.shift s ι).monotone.comp_antitone A.anti

def shiftedLimit (s : ℝ) : r.N.toSubmoduleModel.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem shiftedLimit_mono (s : ℝ) (h : A.ultralimitFiltration r ≤ B.ultralimitFiltration r) : A.shiftedLimit r s ≤ B.shiftedLimit r s := by
  refine r.normalized_volume_limit_le (A.shift_antitone2 s) (B.shift_antitone2 s) fun q => ?_
  have t := r.tendsto_rel_zero_of_lim_le A.isTower.anti B.isTower.anti h q
  rw [B.isTower.sup_pow_eq_self q] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun _ => ?_
  exact (rel_sup_right_le _ _ _).trans (N.shift5 s ι _ _).le

theorem nonempty_interval_dimension_model (D : N.L ι) : ∃ b ∈ N.L ι, copyIndex r b = A.ultralimitFiltration r ⊔ copyIndex r D.1 := by
  have anti := (A.supConst D).isTower.anti
  obtain ⟨b, hb, le, lim⟩ :=
    exists_bounded_inf (fun n => ((A.supConst D).a n).2) anti D fun _ => Subtype.coe_le_coe.2 le_sup_right
  refine ⟨b, hb, (le_antisymm (r.mono antitone_const anti le)
    (r.normalized_volume_limit_le anti antitone_const fun q => ?_)).trans (A.lim_supConst r D)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun _ => rel_sup_right_le _ _ _

theorem rel_limit_eq_iSup_sup_shiftedBase : r.N.rel (A.ultralimitFiltration r) (B.ultralimitFiltration r) = ⨆ φ : ℕ, r.N.rel (A.ultralimitFiltration r) (B.ultralimitFiltration r ⊔ copyIndex r (N.shiftedBase φ ι)) := by
  refine le_antisymm ((r.rel A.isTower.anti B.isTower.anti).trans_le (iSup_le fun q => le_iSup_of_le q ?_))
    (iSup_le fun _ => rel_sup_right_le _ _ _)
  have hB : Antitone fun q' => (B.a q').1 ⊔ N.shiftedBase q ι := fun _ _ h => sup_le_sup_right (B.isTower.anti h) _
  have e : B.ultralimitFiltration r ⊔ copyIndex r (N.shiftedBase q ι) = r.lim fun q' => (B.a q').1 ⊔ N.shiftedBase q ι :=
    (r.sup B.isTower.anti antitone_const).symm
  rw [e]
  refine le_of_le_of_eq (le_iSup_of_le q (le_of_eq ?_)) (r.rel A.isTower.anti hB).symm
  beta_reduce
  rw [baseSequence_pow, sup_assoc, sup_idem]
end LatticeTower

variable (r : DegreeCompatible N.toMeasuredSystem (base_proof N))

theorem supClosed_range_limit : SupClosed (Set.range fun A : LatticeTower N ι => A.ultralimitFiltration r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨LatticeTower.ofAntitone (fun q => A.a q ⊔ B.a q) fun _ _ h => sup_le_sup (A.anti h) (B.anti h),
    (LatticeTower.lim_ofAntitone r _ _).trans (r.sup A.isTower.anti B.isTower.anti)⟩

theorem infClosed_range_limit : InfClosed (Set.range fun A : LatticeTower N ι => A.ultralimitFiltration r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨⟨fun q => A.a q ⊓ B.a q, fun _ _ h => inf_le_inf (A.anti h) (B.anti h), fun q => le_inf (A.ge q) (B.ge q)⟩,
    r.inf A.isTower B.isTower⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toSubmoduleModel.Sub ι) :=
  ⟨Set.range fun A : LatticeTower N ι => A.ultralimitFiltration r, supClosed_range_limit r, infClosed_range_limit r⟩

private theorem copyIndex_mem_imC (D : N.L ι) : copyIndex r D.1 ∈ imC r ι :=
  ⟨_, LatticeTower.lim_ofAntitone r (fun _ => D) antitone_const⟩

theorem map_mem_imC (t : Matrix κ ι ℤ) {S : r.N.toSubmoduleModel.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.mapSup LatticeTower.map_const_bot t, (A.lim_mapSup _ r t).trans (by rw [LatticeTower.lim_baseTower, sup_bot_eq])⟩

open Classical in
def scale2 (t : ℝ) (S : r.N.toSubmoduleModel.Sub ι) : r.N.toSubmoduleModel.Sub ι :=
  if h : ∃ A : LatticeTower N ι, A.ultralimitFiltration r = S then h.choose.shiftedLimit r (-t) else S

theorem tensorPow_limit (t : ℝ) (A : LatticeTower N ι) : scale2 r t (A.ultralimitFiltration r) = A.shiftedLimit r (-t) := by
  have h : ∃ B : LatticeTower N ι, B.ultralimitFiltration r = A.ultralimitFiltration r := ⟨A, rfl⟩
  simp only [scale2, h, ↓reduceDIte]
  exact le_antisymm (LatticeTower.shiftedLimit_mono r _ h.choose_spec.le) (LatticeTower.shiftedLimit_mono r _ h.choose_spec.ge)

private theorem lim_shiftedBase_sub_eq_bot (c : ℝ) : r.lim (fun q : ℕ => N.shiftedBase (q - c) ι) = ⊥ := by
  refine le_bot_iff.1 ((r.lim_le_of_cofinal_mod_pow (fun _ _ h => shiftedBase_antitone (sub_le_sub_right (Nat.cast_le.2 h) c))
    antitone_const fun q => ⟨q + ⌈c⌉₊, ?_⟩).trans_eq (r.bot ι))
  rw [bot_sup_eq, baseSequence_pow]
  exact shiftedBase_antitone (show (q : ℝ) ≤ ((q + ⌈c⌉₊ : ℕ) : ℝ) - c by push_cast; linarith [Nat.le_ceil c])

theorem tensorPow_copyIndex (t : ℝ) (A : N.L ι) : scale2 r t (copyIndex r A.1) = copyIndex r (N.shift (-t) ι A).1 := by
  have e : copyIndex r A.1 = (LatticeTower.ofAntitone (fun _ => A) antitone_const).ultralimitFiltration r := (LatticeTower.lim_ofAntitone r _ _).symm
  rw [e, tensorPow_limit]
  refine (congrArg r.lim (funext fun q => coe_shift_sup_shiftedBase (-t) q A)).trans
    ((r.sup antitone_const fun _ _ h => shiftedBase_antitone (sub_le_sub_right (Nat.cast_le.2 h) _)).trans ?_)
  rw [lim_shiftedBase_sub_eq_bot, sup_bot_eq]
  rfl

theorem app_tensorPow_base (φ : ℝ) : scale2 r φ ((copyIndex r N.o).pow ι) = copyIndex r (N.shiftedBase φ ι) := by
  rw [← copyIndex_pow]
  exact tensorPow_copyIndex r φ ⟨_, N.base_mem_closed ι⟩

theorem tensorPow_limit_sup_shiftedBase (t φ : ℝ) (A : LatticeTower N ι) :
    scale2 r t (A.ultralimitFiltration r) ⊔ copyIndex r (N.shiftedBase φ ι) = scale2 r t (A.ultralimitFiltration r ⊔ copyIndex r (N.shiftedBase (φ - t) ι)) := by
  have e := A.lim_supConst r (shiftedBaseLattice N (φ - t) ι)
  rw [coe_shiftedBaseLattice] at e
  rw [← e, tensorPow_limit, tensorPow_limit]
  refine (r.sup (A.shift_antitone2 (-t)) antitone_const).symm.trans (congrArg r.lim (funext fun q => ?_))
  refine Eq.trans ?_ (coe_shift_sup_shiftedBase (-t) (φ - t) (A.a q)).symm
  rw [sub_neg_eq_add, sub_add_cancel]

variable (h : N.ShiftChainCondition)
include h

theorem exists_lift_of_compatible_sequence (S : ℕ → r.N.toSubmoduleModel.Sub ι) (hS : ∀ n, S n ∈ imageLattice r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ copyIndex r (N.shiftedBase n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ copyIndex r (N.shiftedBase n ι) = S n := by
  choose D hD e using hS
  have key : ∀ n, D n = D (n + 1) ⊔ N.shiftedBase n ι := fun n => by
    have m := (N.L ι).sup_mem (hD (n + 1)) (shiftedBase_mem (n : ℝ))
    have e' : copyIndex r (D n) = copyIndex r (D (n + 1) ⊔ N.shiftedBase n ι) := by rw [copyIndex_sup, e, e]; exact step n
    exact le_antisymm ((copyIndex_le_iff r (vanishingBaseTail_of_mem h m)).1 e'.le) ((copyIndex_le_iff r (vanishingBaseTail_of_mem h (hD n))).1 e'.ge)
  have ge : ∀ n : ℕ, N.shiftedBase n ι ≤ D n := fun n => by rw [key n]; exact le_sup_right
  have anti : Antitone D := antitone_nat_of_succ_le fun n => by rw [key n]; exact le_sup_left
  refine ⟨(LatticeTower.ofTower (s := D) ⟨anti, fun q => (baseSequence_pow q).trans_le (ge q)⟩ hD).ultralimitFiltration r, ⟨_, rfl⟩, fun n => ?_⟩
  have tail : ∀ q, n ≤ q → D q ⊔ N.shiftedBase n ι = D n := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => exact sup_eq_left.2 (ge n)
    | succ q hq ih =>
      rw [← ih, key q, sup_assoc, sup_eq_right.2 (shiftedBase_antitone (Nat.cast_le.2 hq) : N.shiftedBase q ι ≤ N.shiftedBase n ι)]
  rw [← e n]
  exact (r.sup anti antitone_const).symm.trans
    (r.lim_eq_of_eventually_eq (fun _ _ hab => sup_le_sup_right (anti hab) _) antitone_const n tail)

def closure_subset2 : Closed2 where
  toMeasuredLattice := norm r h
  C ι _ := imC r ι
  closure3 ι _ := by
    rintro _ ⟨D, hD, rfl⟩
    exact copyIndex_mem_imC r ⟨D, hD⟩
  bot_mem' ι _ := ⟨LatticeTower.map_const_bot, LatticeTower.lim_baseTower r⟩
  mapMem t _ := map_mem_imC r t
  inf_comap t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.infComap B t, A.lim_infComap B r t⟩
  sumMem S hS T hT := by
    classical
    rw [blockSum_eq_sup_map]
    exact (imC r _).sup_mem (map_mem_imC r _ hS) (map_mem_imC r _ hT)
  scale2 t _ _ := scale2 r t
  tensorPow_mem t ι _ := by
    rintro _ ⟨A, rfl⟩
    show scale2 r t (A.ultralimitFiltration r) ∈ imC r ι
    rw [tensorPow_limit]
    exact ⟨_, LatticeTower.lim_ofAntitone r _ (A.shift_antitone2 (-t))⟩
  tensorPowEqShift t ι _ S := by
    obtain ⟨D, rfl⟩ := (imageLatticeOrderIso r h ι).surjective S
    show scale2 r t (imageLatticeOrderIso r h ι D).1 = (shiftOrderIso r h (-t) ι (imageLatticeOrderIso r h ι D)).1
    rw [imageShift_orderIso, coe_imageLatticeOrderIso, coe_imageLatticeOrderIso]
    exact tensorPow_copyIndex r t D
  pow_le_pow_of_le t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    show scale2 r t (A.ultralimitFiltration r) ≤ A.ultralimitFiltration r
    rw [tensorPow_limit]
    exact r.mono (A.shift_antitone2 _) A.isTower.anti fun q =>
      (h.chain t ht ι _).trans_eq (by rw [← N.shift_add, add_neg_cancel, shift_zero2])
  tensorPow_limit_sup_shiftedBase t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    dsimp only [norm]
    rw [app_tensorPow_base, app_tensorPow_base]
    exact tensorPow_limit_sup_shiftedBase r t φ A
  supShiftedOriginMem φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.nonempty_interval_dimension_model r (shiftedBaseLattice N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (app_tensorPow_base r φ).symm)⟩
  rel_span_sup_level_pow := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    show r.N.rel (A.ultralimitFiltration r) (B.ultralimitFiltration r) = ⨆ φ : ℕ, r.N.rel (A.ultralimitFiltration r ⊔ B.ultralimitFiltration r ⊔ scale2 r φ ((copyIndex r N.o).pow ι))
      (B.ultralimitFiltration r ⊔ scale2 r φ ((copyIndex r N.o).pow ι))
    refine (A.rel_limit_eq_iSup_sup_shiftedBase B r).trans (iSup_congr fun φ => ?_)
    rw [app_tensorPow_base, sup_assoc, MeasuredSystem.rel_sup_left]
  limit S hS step := by
    dsimp only [norm] at hS step ⊢
    simp only [app_tensorPow_base] at step ⊢
    exact exists_lift_of_compatible_sequence r h S hS step
  tails := by
    rintro ι _ _ ⟨D, hD, rfl⟩
    dsimp only [norm]
    refine Tendsto.congr (fun φ => ?_) (h.tails D hD)
    rw [app_tensorPow_base, app_tensorPow_base, rel_copyIndex r _ (vanishingBaseTail_of_mem h (shiftedBase_mem _)), rel_copyIndex r _ (vanishingBaseTail_of_mem h hD)]

end AuxiliaryTheory.SubmoduleTheory
