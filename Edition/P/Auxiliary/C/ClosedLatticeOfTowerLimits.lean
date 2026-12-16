/- Reading edition
Given a TowerLimit r and N.ShiftChainCondition, builds the Closed2 structure on
LatticeTower limits imC with scale2 extending negated shifts.
-/

module

public import P.Auxiliary.C.ConstantTowerLatticeEmbedding

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.TowerCompletion
open SubmoduleModel SubmoduleModel.Sub
variable {N : MeasuredLattice.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure LatticeTower where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shiftedBaseLattice N q ι ≤ a q

namespace LatticeTower
variable (A B : LatticeTower N ι) (C : LatticeTower N κ)

theorem isTower : IsTower (baseSequence N) fun q => (A.a q).1 := ⟨A.anti, fun q => (baseSequence_pow q).trans_le (A.ge q)⟩

def ofAntitone (a : ℕ → N.L ι) (h : Antitone a) : LatticeTower N ι where
  a q := a q ⊔ shiftedBaseLattice N q ι
  anti _ _ hq := sup_le_sup (h hq) (shiftedBase_antitone (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def baseTower : LatticeTower N ι := ⟨fun q => shiftedBaseLattice N q ι, fun _ _ hq =>
    shiftedBase_antitone (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def supConst (D : N.L ι) : LatticeTower N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def ofTower {s : ℕ → N.toSubmoduleModel.Sub ι} (hs : IsTower (baseSequence N) s) (mem : ∀ q, s q ∈ N.L ι) : LatticeTower N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((baseSequence_pow q).ge.trans (hs.ge q))⟩

theorem isTower_map_sup (t : Matrix κ ι ℤ) : IsTower (baseSequence N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ hq => sup_le_sup (map_mono2 t (A.isTower.anti hq)) (C.isTower.anti hq),
    fun q => (C.isTower.ge q).trans le_sup_right⟩

def mapSup (t : Matrix κ ι ℤ) : LatticeTower N κ :=
  ofTower (A.isTower_map_sup C t) fun q => N.map_sup_mem t _ (A.a q).2 _ (C.a q).2

def infComap (t : Matrix κ ι ℤ) : LatticeTower N ι :=
  ofTower (A.isTower.inf2 (C.isTower.comap2 t)) fun q => N.inf_comap_mem t _ (A.a q).2 _ (C.a q).2

variable (r : TowerLimit N.toMeasuredSystem (baseSequence N))

def towerLimit : r.N.toSubmoduleModel.Sub ι := r.lim fun q => (A.a q).1

theorem lim_ofAntitone (a : ℕ → N.L ι) (h : Antitone a) : (ofAntitone a h).towerLimit r = r.lim fun q => (a q).1 := by
  rw [← r.sup_pow_eq_self baseSequence_antitone (A := fun q => (a q).1) h]
  simp only [baseSequence_pow]
  rfl

theorem lim_baseTower : (baseTower : LatticeTower N ι).towerLimit r = ⊥ := by
  rw [← r.bot, ← r.sup_pow_eq_self baseSequence_antitone antitone_const]
  simp only [baseSequence_pow, bot_sup_eq]
  rfl

theorem lim_supConst (D : N.L ι) : (A.supConst D).towerLimit r = A.towerLimit r ⊔ constLim r D.1 :=
    r.sup A.isTower.anti antitone_const

theorem lim_mapSup (t : Matrix κ ι ℤ) : (A.mapSup C t).towerLimit r = (A.towerLimit r).map t ⊔
    C.towerLimit r := by
  rw [towerLimit, towerLimit, towerLimit, ← r.map t A.isTower.anti]
  exact r.sup (fun _ _ hq => map_mono2 t (A.isTower.anti hq)) C.isTower.anti

theorem lim_infComap (t : Matrix κ ι ℤ) : (A.infComap C t).towerLimit r = A.towerLimit r ⊓
    (C.towerLimit r).comap2 t := by
  rw [towerLimit, towerLimit, towerLimit, ← r.comap t C.isTower]
  exact r.inf A.isTower (C.isTower.comap2 t)

theorem shift_antitone2 (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def shiftedLimit (s : ℝ) : r.N.toSubmoduleModel.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem shiftedLimit_mono (s : ℝ) (h : A.towerLimit r ≤ B.towerLimit r) : A.shiftedLimit r s ≤
    B.shiftedLimit r s := by
  refine r.lim_le_of_tendsto_rel_zero (A.shift_antitone2 s) (B.shift_antitone2 s) fun q => ?_
  refine MeasuredSystem.AsymptoticallyLe.of_eventually_le_tendsto_zero (r.tendsto_rel_zero_of_lim_le A.isTower.anti
      B.isTower.anti h q) (.of_forall fun q' => ?_)
  rw [B.isTower.sup_pow_eq_self, ← N.rel_shift s]
  exact N.rel_anti_right _ le_sup_left

theorem exists_constLim_eq_sup (D : N.L ι) : ∃ b ∈ N.L ι, constLim r b = A.towerLimit r ⊔ constLim r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := exists_bounded_inf (fun q => ((A.supConst D).a q).2) (A.supConst D).isTower.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← lim_supConst]
  exact le_antisymm (r.mono antitone_const (A.supConst D).isTower.anti le)
    (r.lim_le_of_tendsto_rel_zero (A.supConst D).isTower.anti antitone_const fun q =>
      MeasuredSystem.AsymptoticallyLe.of_eventually_le_tendsto_zero lim (.of_forall fun _ => N.rel_anti_right _ le_sup_left))

theorem rel_limit_eq_iSup_sup_shiftedBase : r.N.rel (A.towerLimit r) (B.towerLimit r) =
    ⨆ φ : ℕ, r.N.rel (A.towerLimit r) (B.towerLimit r ⊔ constLim r (N.shiftedBase φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.rel_anti_right _ le_sup_left)
  rw [towerLimit, towerLimit, r.rel A.isTower.anti B.isTower.anti]
  refine iSup_mono fun q => ?_
  rw [constLim, ← r.sup B.isTower.anti antitone_const,
    r.rel A.isTower.anti fun _ _ h => sup_le_sup_right (B.isTower.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.rel_anti_right _ ?_)
  simp only [baseSequence_pow, sup_assoc, sup_idem, le_refl]
end LatticeTower

variable (r : TowerLimit N.toMeasuredSystem (baseSequence N))

theorem supClosed_range_limit : SupClosed (Set.range fun A : LatticeTower N ι => A.towerLimit r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.mapSup B 1, by simp only [LatticeTower.lim_mapSup, Sub.map_one2]⟩

theorem infClosed_range_limit : InfClosed (Set.range fun A : LatticeTower N ι => A.towerLimit r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.infComap B 1, by simp only [LatticeTower.lim_infComap, comap_one]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toSubmoduleModel.Sub ι) :=
  ⟨Set.range fun A : LatticeTower N ι => A.towerLimit r, supClosed_range_limit r, infClosed_range_limit r⟩

theorem map_mem_imC (t : Matrix κ ι ℤ) {S : r.N.toSubmoduleModel.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.mapSup .baseTower t, by simp only [LatticeTower.lim_mapSup, LatticeTower.lim_baseTower, sup_bot_eq]⟩

open Classical in
def scale2 (t : ℝ) (S : r.N.toSubmoduleModel.Sub ι) : r.N.toSubmoduleModel.Sub ι :=
  if h : ∃ A : LatticeTower N ι, A.towerLimit r = S then h.choose.shiftedLimit r (-t) else S

theorem scale_limit (t : ℝ) (A : LatticeTower N ι) : scale2 r t (A.towerLimit r) = A.shiftedLimit r (-t) := by
  have h : ∃ B : LatticeTower N ι, B.towerLimit r = A.towerLimit r := ⟨A, rfl⟩
  rw [scale2, dite_eq_left h]
  exact le_antisymm (LatticeTower.shiftedLimit_mono r _ h.choose_spec.le) (LatticeTower.shiftedLimit_mono r _ h.choose_spec.ge)

theorem scale_constLim (t : ℝ) (A : N.L ι) : scale2 r t (constLim r A.1) = constLim r (N.shift (-t) ι A).1 := by
  let B : LatticeTower N ι := .ofAntitone (fun _ => A) antitone_const
  rw [show constLim r A.1 = B.towerLimit r from (LatticeTower.lim_ofAntitone r _ _).symm, scale_limit]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.shiftedBase (q - -t) ι :=
    fun q => coe_shift_sup_shiftedBase _ _ A
  refine le_antisymm (r.lim_le_of_cofinal_mod_pow (B.shift_antitone2 _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.shift_antitone2 _) fun q => le_sup_left.trans (e q).ge)
  rw [e, baseSequence_pow]
  refine sup_le_sup_left (shiftedBase_antitone ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem scale_base_pow (φ : ℝ) : scale2 r φ ((constLim r N.o).pow ι) = constLim r (N.shiftedBase φ ι) := by
  rw [← constLim_pow]
  exact scale_constLim r φ ⟨_, N.base_pow_mem ι⟩

theorem scale_limit_sup_shifted_origin (t φ : ℝ) (A : LatticeTower N ι) :
    scale2 r t (A.towerLimit r) ⊔ constLim r (N.shiftedBase φ ι) = scale2 r t (A.towerLimit r ⊔
        constLim r (N.shiftedBase (φ - t) ι)) := by
  rw [← coe_shiftedBaseLattice (φ - t), ← LatticeTower.lim_supConst, scale_limit, scale_limit,
      LatticeTower.shiftedLimit, LatticeTower.shiftedLimit, constLim,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.shift_antitone2 _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.supConst (shiftedBaseLattice N (φ - t) ι)).a q = A.a q ⊔ shiftedBaseLattice N (φ - t) ι from rfl, coe_shift_sup_shiftedBase,
    show φ - t - -t = φ by ring]

variable (h : N.ShiftChainCondition)
include h

theorem exists_lift_of_compatible_sequence (S : ℕ → r.N.toSubmoduleModel.Sub ι) (hS : ∀ n, S n ∈ imageLattice r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ constLim r (N.shiftedBase n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ,
        T ⊔ constLim r (N.shiftedBase n ι) = S n := by
  choose a ha e using hS
  have haStep : ∀ n, a n = a (n + 1) ⊔ N.shiftedBase n ι := fun n => by
    have e' : constLim r (a n) = constLim r (a (n + 1) ⊔ N.shiftedBase n ι) := by rw [constLim_sup, e, e, ← step]
    exact le_antisymm
      ((constLim_le_iff r (vanishingBaseTail_of_mem h ((N.L ι).supClosed (ha _) (shiftedBase_mem _)))).1 e'.le)
      ((constLim_le_iff r (vanishingBaseTail_of_mem h (ha n))).1 e'.ge)
  have tow : IsTower (baseSequence N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (haStep q).ge,
    fun q => (baseSequence_pow q).le.trans (le_sup_right.trans (haStep q).ge)⟩
  let A : LatticeTower N ι := .ofTower tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← coe_shiftedBaseLattice, ← LatticeTower.lim_supConst, ← e]
  refine r.lim_eq_of_eventually_eq (A.supConst _).isTower.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.shiftedBase n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((baseSequence_pow n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, haStep q, sup_assoc, sup_eq_right.2 (shiftedBase_antitone (Nat.cast_le.2 hq))]

def closedLattice : Closed2 where
  toMeasuredLattice := norm r h
  C ι _ := imC r ι
  lattice_le_closed ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.ofAntitone (fun _ => ⟨A, hA⟩) antitone_const, LatticeTower.lim_ofAntitone r _ _⟩
  bot_mem' ι _ := ⟨.baseTower, LatticeTower.lim_baseTower r⟩
  mapMem t _ := map_mem_imC r t
  inf_comap t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.infComap B t, A.lim_infComap B r t⟩
  sumMem S hS T hT := by
    classical
    rw [blockSum_eq_sup_map]
    exact (imC r _).supClosed (map_mem_imC r _ hS) (map_mem_imC r _ hT)
  scale2 t _ _ := scale2 r t
  scale_mem t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.ofAntitone _ (A.shift_antitone2 (-t)), (LatticeTower.lim_ofAntitone r _ _).trans (scale_limit r t A).symm⟩
  scale_eq_neg_shift t ι _ S := by
    obtain ⟨A, rfl⟩ := (imageLatticeOrderIso r h ι).surjective S
    exact (scale_constLim r t A).trans (coe_imageShift_of_eq_constLim r h (-t) A rfl).symm
  scale_le_self t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (scale_limit r t A).trans_le (r.mono (A.shift_antitone2 _) A.isTower.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, shift_zero2] at this
  scale_sup_shifted_origin t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (scale_base_pow r φ)).trans ((scale_limit_sup_shifted_origin r t φ A).trans (congrArg (fun X =>
        scale2 r t (_ ⊔ X)) (scale_base_pow r _).symm))
  supShiftedOriginMem φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.exists_constLim_eq_sup r (shiftedBaseLattice N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (scale_base_pow r φ).symm)⟩
  rel_span_sup_level_pow := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.rel_limit_eq_iSup_sup_shiftedBase B r).trans (iSup_congr fun φ => ?_)
    rw [← scale_base_pow, ← r.N.rel_sup_left, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := exists_lift_of_compatible_sequence r h S hS fun n => (step n).trans (congrArg _ (scale_base_pow r n))
    exact ⟨T, hT, fun n => (congrArg _ (scale_base_pow r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← rel_constLim r A (vanishingBaseTail_of_mem h (shiftedBase_mem _)),
        ← rel_constLim r _ (vanishingBaseTail_of_mem h hA), ← scale_base_pow, ← scale_base_pow]
    rfl

end AuxiliaryTheory.TowerCompletion
