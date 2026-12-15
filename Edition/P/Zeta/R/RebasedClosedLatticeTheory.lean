/- Reading edition
Shows a closed sub-unit object can replace the origin of the lattice theory, verifying
shift, sup, limit and tail axioms, and records how rebasing affects origin, relations and
volume.
-/

module
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
import P.Auxiliary.M.MeasuredSystemRelationCompletion
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems
import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory

variable (T : Closed2)

def IsBoundedLattice (Λ : T.Sub Unit) : Prop := Λ ∈ T.L Unit ∧ ∃ φ, T.Bounded2 Λ φ

namespace Closed2

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem origin_mem_C2 : T.o ∈ T.C Unit := by
  have h := T.closure3 Unit (T.base_mem_closed Unit)
  rwa [AuxiliaryTheory.Closed2.pow_unit] at h

theorem exists_nonneg_bound (h : IsBoundedLattice T Λ) : ∃ ψ, 0 ≤ ψ ∧ T.Bounded2 Λ ψ := by
  obtain ⟨φ, h1, h2⟩ := h.2
  refine ⟨max φ 0, le_max_right _ _, ?_, ?_⟩
  · exact (AuxiliaryTheory.Closed2.shift_antitone (le_max_left φ 0) origin_mem_C2).trans h1
  · exact h2.trans (AuxiliaryTheory.Closed2.shift_antitone (neg_le_neg (le_max_left φ 0)) origin_mem_C2)

theorem tensorPow_origin_le_pow (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.Bounded2 Λ ψ) (a : ℝ) :
    T.scale2 (a + ψ) (T.o.pow ι) ≤ T.scale2 a (Λ.pow ι) := by
  have hPowMem4 : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
  have hPowMem5 : Λ.pow ι ∈ T.C ι := T.closure3 ι (MeasuredLattice.pow_mem_scaled_span hΛ)
  rw [AuxiliaryTheory.Closed2.shift_add5 a ψ hPowMem4]
  refine (AuxiliaryTheory.Closed2.shift_le_shift_iff a (T.tensorPow_mem ψ _ hPowMem4) hPowMem5).mpr ?_
  rw [AuxiliaryTheory.Closed2.shift_pow ψ origin_mem_C2]
  exact AuxiliaryTheory.SubmoduleModel.Sub.pow_mono hb.1

theorem tensorPow_pow_le_origin (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.Bounded2 Λ ψ) (a : ℝ) :
    T.scale2 a (Λ.pow ι) ≤ T.scale2 (a - ψ) (T.o.pow ι) := by
  have hPowMem4 : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
  have hPowMem5 : Λ.pow ι ∈ T.C ι := T.closure3 ι (MeasuredLattice.pow_mem_scaled_span hΛ)
  rw [sub_eq_add_neg, AuxiliaryTheory.Closed2.shift_add5 a (-ψ) hPowMem4]
  refine (AuxiliaryTheory.Closed2.shift_le_shift_iff a hPowMem5 (T.tensorPow_mem (-ψ) _ hPowMem4)).mpr ?_
  rw [AuxiliaryTheory.Closed2.shift_pow (-ψ) origin_mem_C2]
  exact AuxiliaryTheory.SubmoduleModel.Sub.pow_mono hb.2

theorem pow_mem_lattice (h : IsBoundedLattice T Λ) (ι : Type) [Fintype ι] : Λ.pow ι ∈ T.L ι :=
  MeasuredLattice.pow_mem_scaled_span h.1

theorem rel_pow_ne_top (h : IsBoundedLattice T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    T.rel A (Λ.pow ι) ≠ ∞ ∧ T.rel (Λ.pow ι) A ≠ ∞ :=
  ⟨MeasuredLattice.rel_ne_top ⟨A, hA⟩ ⟨_, pow_mem_lattice h ι⟩, MeasuredLattice.rel_ne_top ⟨_, pow_mem_lattice h ι⟩ ⟨A, hA⟩⟩

theorem shift_eq_tensorPow_neg (s : ℝ) {A : T.Sub ι} (hA : A ∈ T.L ι) : (T.shift s ι ⟨A, hA⟩).1 = T.scale2 (-s) A := by
  rw [T.tensorPowEqShift (-s) ⟨A, hA⟩, neg_neg]

theorem pow_le_shift_rel_eq (h : IsBoundedLattice T Λ) (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    Λ.pow ι ≤ (T.shift s ι ⟨_, pow_mem_lattice h ι⟩).1 ∧
      T.rel (T.shift s ι ⟨_, pow_mem_lattice h ι⟩).1 (Λ.pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  have hP := pow_mem_lattice h ι
  have hPowMem17 : Λ.pow ι ∈ T.C ι := T.closure3 ι hP
  have hle : Λ.pow ι ≤ (T.shift s ι ⟨_, hP⟩).1 := by
    rw [shift_eq_tensorPow_neg s hP]
    have e : T.scale2 s (T.scale2 (-s) (Λ.pow ι)) = Λ.pow ι := by
      rw [← AuxiliaryTheory.Closed2.shift_add5 s (-s) hPowMem17, add_neg_cancel, AuxiliaryTheory.Closed2.shift_zero hPowMem17]
    calc Λ.pow ι = T.scale2 s (T.scale2 (-s) (Λ.pow ι)) := e.symm
      _ ≤ T.scale2 (-s) (Λ.pow ι) := T.pow_le_pow_of_le s hs _ (T.tensorPow_mem (-s) _ hPowMem17)
  refine ⟨hle, ?_⟩
  have h1 := MeasuredLattice.volume_sub_volume (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h2 := MeasuredLattice.volume_shift2 (N := T.toMeasuredLattice) (ι := ι) s ⟨_, hP⟩
  have h3 : T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1 = 0 := T.rel_eq_zero_of_le hle
  have hShiftLatticeAux := MeasuredLattice.rel_ne_top (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h4 : (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal = s * Fintype.card ι := by
    have hVolumeDiff3 : T.toMeasuredLattice.volume3 (T.shift s ι ⟨_, hP⟩).1 - T.toMeasuredLattice.volume3 (Λ.pow ι) =
        (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1).toReal :=
      h1
    rw [h2, h3, ENNReal.toReal_zero] at hVolumeDiff3
    linarith
  rw [← h4, ENNReal.ofReal_toReal hShiftLatticeAux]

theorem tensorPow_sup_pow_eq (h : IsBoundedLattice T Λ) (t φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    T.scale2 t S ⊔ T.scale2 φ (Λ.pow ι) = T.scale2 t (S ⊔ T.scale2 (φ - t) (Λ.pow ι)) := by
  have hPowMem17 : Λ.pow ι ∈ T.C ι := T.closure3 ι (pow_mem_lattice h ι)
  rw [AuxiliaryTheory.Closed2.shift_sup t hS (T.tensorPow_mem _ _ hPowMem17), ← AuxiliaryTheory.Closed2.shift_add5 t (φ - t) hPowMem17,
    show t + (φ - t) = φ by ring]

theorem sup_tensorPow_pow_mem (h : IsBoundedLattice T Λ) (φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    S ⊔ T.scale2 φ (Λ.pow ι) ∈ T.L ι := by
  obtain ⟨ψ, -, hb⟩ := exists_nonneg_bound h
  have hW := T.supShiftedOriginMem (φ + ψ) S hS
  have hTensorPowMem : T.scale2 φ (Λ.pow ι) ∈ T.L ι := AuxiliaryTheory.Closed2.shift_mem_lattice φ (pow_mem_lattice h ι)
  have heq : S ⊔ T.scale2 φ (Λ.pow ι) = (S ⊔ T.scale2 (φ + ψ) (T.o.pow ι)) ⊔ T.scale2 φ (Λ.pow ι) := by
    rw [sup_assoc, sup_eq_right.mpr (tensorPow_origin_le_pow h.1 hb φ)]
  rw [heq]
  exact Sublattice.sup_mem hW hTensorPowMem

theorem rel_sup_antitone (S S' : T.Sub ι) {A A' : T.Sub ι} (hA : A ≤ A') :
    T.rel (S ⊔ S' ⊔ A') (S' ⊔ A') ≤ T.rel (S ⊔ S' ⊔ A) (S' ⊔ A) := by
  have h := MeasuredSystem.rel_sup_le _ (S ⊔ S' ⊔ A) (S' ⊔ A) A'
  rwa [sup_assoc (S ⊔ S') A A', sup_assoc S' A A', sup_eq_right.mpr hA] at h

theorem rel_eq_iSup_truncated (h : IsBoundedLattice T Λ) {S : T.Sub ι} (hS : S ∈ T.C ι) {S' : T.Sub ι}
    (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℕ, T.rel (S ⊔ S' ⊔ T.scale2 φ (Λ.pow ι)) (S' ⊔ T.scale2 φ (Λ.pow ι)) := by
  obtain ⟨ψ, -, hb⟩ := exists_nonneg_bound h
  have hPowMem4 : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
  rw [T.rel_span_sup_level_pow S hS S' hS']
  refine le_antisymm (iSup_le fun m => ?_) (iSup_le fun n => ?_)
  · refine le_iSup_of_le (m + ⌈ψ⌉₊) (rel_sup_antitone S S' ?_)
    refine (tensorPow_pow_le_origin h.1 hb _).trans (AuxiliaryTheory.Closed2.shift_antitone ?_ hPowMem4)
    have := Nat.le_ceil ψ
    push_cast
    linarith
  · refine le_iSup_of_le ⌈(n : ℝ) + ψ⌉₊ (rel_sup_antitone S S' ?_)
    exact (AuxiliaryTheory.Closed2.shift_antitone (Nat.le_ceil _) hPowMem4).trans (tensorPow_origin_le_pow h.1 hb _)

theorem exists_limit_of_shift_chain (h : IsBoundedLattice T Λ) (S : ℕ → T.Sub ι) (hL : ∀ n, S n ∈ T.L ι)
    (hS : ∀ n, S n = S (n + 1) ⊔ T.scale2 n (Λ.pow ι)) :
    ∃ A ∈ T.C ι, ∀ n : ℕ, A ⊔ T.scale2 n (Λ.pow ι) = S n := by
  obtain ⟨ψ, -, hb⟩ := exists_nonneg_bound h
  have hPowMem4 : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
  have hPowMem17 : Λ.pow ι ∈ T.C ι := T.closure3 ι (pow_mem_lattice h ι)
  set k := ⌈ψ⌉₊ with hk
  have hPsiLeK : ψ ≤ k := Nat.le_ceil ψ
  have key : ∀ m : ℕ, T.scale2 ((m + k : ℕ) : ℝ) (Λ.pow ι) ≤ T.scale2 (m : ℝ) (T.o.pow ι) := fun m =>
    (tensorPow_pow_le_origin h.1 hb _).trans (AuxiliaryTheory.Closed2.shift_antitone (by push_cast; linarith) hPowMem4)
  have low : ∀ n : ℕ, T.scale2 ((n + k : ℕ) : ℝ) (T.o.pow ι) ≤ T.scale2 (n : ℝ) (Λ.pow ι) := fun n =>
    (AuxiliaryTheory.Closed2.shift_antitone (by push_cast; linarith) hPowMem4).trans (tensorPow_origin_le_pow h.1 hb _)
  have hmem : ∀ m : ℕ, S (m + k) ⊔ T.scale2 (m : ℝ) (T.o.pow ι) ∈ T.L ι := fun m =>
    Sublattice.sup_mem (hL _) (AuxiliaryTheory.Closed2.shift_mem_lattice _ (T.base_mem_closed ι))
  have hShiftedSupEq : ∀ m : ℕ, S (m + k) ⊔ T.scale2 (m : ℝ) (T.o.pow ι) =
      S (m + 1 + k) ⊔ T.scale2 ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ⊔ T.scale2 (m : ℝ) (T.o.pow ι) := by
    intro m
    have hm1 : T.scale2 ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ≤ T.scale2 (m : ℝ) (T.o.pow ι) :=
      AuxiliaryTheory.Closed2.shift_antitone (by push_cast; linarith) hPowMem4
    rw [show m + 1 + k = m + k + 1 by omega, hS (m + k),
      sup_assoc (S (m + k + 1)) (T.scale2 ((m + k : ℕ) : ℝ) (Λ.pow ι)), sup_eq_right.mpr (key m),
      sup_assoc (S (m + k + 1)) (T.scale2 ((m + 1 : ℕ) : ℝ) (T.o.pow ι)), sup_eq_right.mpr hm1]
  obtain ⟨A, hA, hLimitAux⟩ := T.limit (fun m => S (m + k) ⊔ T.scale2 (m : ℝ) (T.o.pow ι)) hmem hShiftedSupEq
  have hSEqShiftedSup : ∀ n j : ℕ, S n = S (n + j) ⊔ T.scale2 (n : ℝ) (Λ.pow ι) := by
    intro n j
    induction j with
    | zero =>
      rw [Nat.add_zero, eq_comm, sup_eq_left]
      rw [hS n]
      exact le_sup_right
    | succ j ih =>
      have hj : T.scale2 ((n + j : ℕ) : ℝ) (Λ.pow ι) ≤ T.scale2 (n : ℝ) (Λ.pow ι) :=
        AuxiliaryTheory.Closed2.shift_antitone (by push_cast; linarith) hPowMem17
      rw [ih, hS (n + j), sup_assoc, sup_eq_right.mpr hj, Nat.add_assoc]
  refine ⟨A, hA, fun n => ?_⟩
  have hlo := low n
  calc A ⊔ T.scale2 (n : ℝ) (Λ.pow ι)
      = A ⊔ (T.scale2 ((n + k : ℕ) : ℝ) (T.o.pow ι) ⊔ T.scale2 (n : ℝ) (Λ.pow ι)) := by
        rw [sup_eq_right.mpr hlo]
    _ = (A ⊔ T.scale2 ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.scale2 (n : ℝ) (Λ.pow ι) := (sup_assoc _ _ _).symm
    _ = (S (n + k + k) ⊔ T.scale2 ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.scale2 (n : ℝ) (Λ.pow ι) := by
        rw [hLimitAux (n + k)]
    _ = S (n + k + k) ⊔ T.scale2 (n : ℝ) (Λ.pow ι) := by
        rw [sup_assoc, sup_eq_right.mpr hlo]
    _ = S n := by
        rw [show n + k + k = n + (k + k) by omega]
        exact (hSEqShiftedSup n (k + k)).symm

theorem tendsto_rel_tails_zero (h : IsBoundedLattice T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.rel A (T.scale2 (-φ) (Λ.pow ι)) + T.rel (T.scale2 φ (Λ.pow ι)) A) atTop (𝓝 0) := by
  obtain ⟨ψ, -, hb⟩ := exists_nonneg_bound h
  have hg := (T.tails A hA).comp (tendsto_atTop_add_const_right atTop (-ψ) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) ?_
  intro φ
  simp only [Function.comp, id]
  refine add_le_add (MeasuredSystem2.rel_anti_right _ A ?_) (MeasuredSystem2.rel_mono_left _ ?_ A)
  · have e := tensorPow_origin_le_pow (ι := ι) h.1 hb (-φ)
    rwa [show -φ + ψ = -(φ + -ψ) by ring] at e
  · have e := tensorPow_pow_le_origin (ι := ι) h.1 hb φ
    rwa [sub_eq_add_neg] at e

end Closed2

def _root_.AuxiliaryTheory.Closed2.absorb_shift (T : Closed2) (Λ : T.Sub Unit) (h : IsBoundedLattice T Λ) : Closed2 :=
  { T with
    o := Λ
    base_mem_closed := fun ι _ => Closed2.pow_mem_lattice h ι
    fin := fun _ hA => Closed2.rel_pow_ne_top h hA
    shift_closed := fun s ι _ hs => Closed2.pow_le_shift_rel_eq h s ι hs
    tensorPow_limit_sup_shiftedBase := fun t φ _ _ _ hS => Closed2.tensorPow_sup_pow_eq h t φ hS
    supShiftedOriginMem := fun φ _ _ _ hS => Closed2.sup_tensorPow_pow_mem h φ hS
    rel_span_sup_level_pow := fun _ hS _ hS' => Closed2.rel_eq_iSup_truncated h hS hS'
    limit := fun S hL hS => Closed2.exists_limit_of_shift_chain h S hL hS
    tails := fun _ hA => Closed2.tendsto_rel_tails_zero h hA }

namespace Closed2

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

@[simp] theorem rebase_origin (h : IsBoundedLattice T Λ) : (T.absorb_shift Λ h).o = Λ := rfl

@[simp] theorem rebase_L (h : IsBoundedLattice T Λ) : (T.absorb_shift Λ h).L ι = T.L ι := rfl

@[simp] theorem rebase_C (h : IsBoundedLattice T Λ) : (T.absorb_shift Λ h).C ι = T.C ι := rfl

@[simp] theorem rebase_tensorPow (h : IsBoundedLattice T Λ) (t : ℝ) (S : T.Sub ι) : (T.absorb_shift Λ h).scale2 t S = T.scale2 t S := rfl

@[simp] theorem rebase_rel (h : IsBoundedLattice T Λ) (S S' : T.Sub ι) : (T.absorb_shift Λ h).rel S S' = T.rel S S' := rfl

theorem volume_pow (U : T.Sub Unit) :
    T.toMeasuredLattice.volume3 (U.pow ι) = Fintype.card ι * T.toMeasuredLattice.volume3 U := by
  simp only [MeasuredLattice.volume3, AuxiliaryTheory.Closed2.pow_unit]
  rw [MeasuredSystem.rel_pow_eq_card_mul, MeasuredSystem.rel_pow_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  ring

theorem rebase_volume (h : IsBoundedLattice T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    (T.absorb_shift Λ h).toMeasuredLattice.volume3 A = T.toMeasuredLattice.volume3 A - Fintype.card ι * T.toMeasuredLattice.volume3 Λ := by
  have h1 := MeasuredLattice.volume_sub_volume (N := T.toMeasuredLattice) ⟨A, hA⟩ ⟨_, pow_mem_lattice h ι⟩
  have h2 := volume_pow (T := T) (ι := ι) Λ
  show (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal = _
  have hVolumeDiff3 : T.toMeasuredLattice.volume3 A - T.toMeasuredLattice.volume3 (Λ.pow ι) =
      (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal := h1
  linarith

end Closed2

end ZetaTheory.ScalarExtensionEquiv
