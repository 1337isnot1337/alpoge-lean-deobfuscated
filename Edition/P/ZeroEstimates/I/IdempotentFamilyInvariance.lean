/- Reading edition
Shows that regular matrix maps preserve scaled origin joins and idempotent families, and
proves that group actions leave every component of an idempotent family invariant.
-/

module
public import P.ZeroEstimates.R.RegularRepresentationIdempotents
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.L.LatticeGrowthRateViaShifts

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem regMap_smul_sup_scale_le (t : Matrix κ' κ O) (c : O) (N : ℕ) :
    regMap T ω t (regSmul T ω c (T.o.pow (κ × D)) ⊔ T.scale2 N (T.o.pow (κ × D))) ≤
      regSmul T ω c (T.o.pow (κ' × D)) ⊔ T.scale2 N (T.o.pow (κ' × D)) := by
  classical
  have hBasePowMem2 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  have hPowMem : T.o.pow (κ' × D) ∈ T.C (κ' × D) := Closed2.base_pow_mem_closed
  have hmo : (T.o.pow (κ × D)).map (reg2 ω t) ≤ T.o.pow (κ' × D) := RelShift.map_le_pow_of_le _ le_rfl
  simp only [regSmul, regMap]
  rw [SubmoduleModel.Sub.map_sup2]
  refine sup_le_sup ?_ ?_
  · have e : reg2 ω t * reg2 ω (c • (1 : Matrix κ κ O)) = reg2 ω (c • (1 : Matrix κ' κ' O)) * reg2 ω t := by
      rw [← reg_mul, ← reg_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [SubmoduleModel.Sub.map_map2, e, ← SubmoduleModel.Sub.map_map2]
    exact SubmoduleModel.Sub.map_mono2 _ hmo
  · rw [← Closed2.shift_map _ _ hBasePowMem2]
    exact (Closed2.shift_le_shift_iff _ (T.mapMem _ _ hBasePowMem2) hPowMem).2 hmo

theorem isIdempotentFamily_regMap_le {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) (t : Matrix κ' κ O) :
    regMap T ω t (u κ) ≤ u κ' := by
  have huMem5 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine Closed2.le_of_le_joinShiftedUnit (T.mapMem _ _ huMem5) (hu κ').1 fun n => ?_
  simp only [Closed2.joinShiftedUnit]
  rw [(hu κ').2 n]
  calc regMap T ω t (u κ) ≤ regMap T ω t (u κ ⊔ T.scale2 n (T.o.pow (κ × D))) :=
        SubmoduleModel.Sub.map_mono2 _ le_sup_left
    _ = regMap T ω t (regSmul T ω (ε n) (T.o.pow (κ × D)) ⊔ T.scale2 n (T.o.pow (κ × D))) := by
        rw [(hu κ).2 n]
    _ ≤ _ := regMap_smul_sup_scale_le T ω t (ε n) n

theorem isIdempotentFamily_groupAction_eq {P : Nat.Primes} (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) {Γ : Type} [Group Γ]
    (a : T.GroupAction2 Γ) (g : Γ) : a.app g (u κ) = u κ := by
  have hBasePowMem2 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.base_pow_mem_closed
  have huMem5 : u κ ∈ T.C (κ × D) := (hu κ).1
  have hAppMem : a.app g (u κ) ∈ T.C (κ × D) := a.mem g _ huMem5
  have hIterInv : ∀ n : ℕ, T.joinShiftedUnit n (a.app g (u κ)) = T.joinShiftedUnit n (u κ) := by
    intro n
    have hIterMem : T.scale2 n (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.tensorPow_mem _ _ hBasePowMem2
    have hsC : regSmul T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.mapMem _ _ hBasePowMem2
    simp only [Closed2.joinShiftedUnit]
    calc a.app g (u κ) ⊔ T.scale2 n (T.o.pow (κ × D)) = a.app g (u κ ⊔ T.scale2 n (T.o.pow (κ × D))) := by
          rw [a.sup g _ huMem5 _ hIterMem, a.app_tensorPow_base]
      _ = a.app g (regSmul T ω (ε n) (T.o.pow (κ × D)) ⊔ T.scale2 n (T.o.pow (κ × D))) := by
          rw [(hu κ).2 n]
      _ = regSmul T ω (ε n) (T.o.pow (κ × D)) ⊔ T.scale2 n (T.o.pow (κ × D)) := by
          rw [a.sup g _ hsC _ hIterMem, a.app_tensorPow_base]
          congr 1
          simp only [regSmul, regMap]
          rw [a.map g _ _ hBasePowMem2, a.o g]
      _ = u κ ⊔ T.scale2 n (T.o.pow (κ × D)) := ((hu κ).2 n).symm
  exact le_antisymm (Closed2.le_of_le_joinShiftedUnit hAppMem huMem5 fun n => (hIterInv n).symm ▸ le_sup_left)
    (Closed2.le_of_le_joinShiftedUnit huMem5 hAppMem fun n => (hIterInv n) ▸ le_sup_left)

end ZeroEstimates.Field
