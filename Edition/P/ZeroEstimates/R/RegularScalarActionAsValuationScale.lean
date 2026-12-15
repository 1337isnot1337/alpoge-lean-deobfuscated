/- Reading edition
Proves that regular scalar multiplication by a nonzero Dedekind domain element equals
scaling by its prime valuation on closed scalar-invariant subobjects supported on an
idempotent direct splitting.
-/

module
public import P.ZeroEstimates.S.SplittingSublatticeScaling
public import P.ZeroEstimates.I.IdempotentFamilySplittingProperties

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem regSmul_eq_scale_val_of_supportedOn [IsDedekindDomain O] {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hValEq14 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal O), ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N)
    {f : ℕ} (B : DirectSplitting T ω f) (hu : IsIdempotentFamily2 T ω ε B.u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : T.Sub (κ × D)} (hX : X ∈ T.C (κ × D)) (hst : IsScalarInvariant T ω X) (hIn : B.Support2 X) (a : O) (ha : a ≠ 0) :
    regSmul T ω a X = T.scale2 (val a : ℝ) X := by
  have hC : ∀ φ : ℝ, X ⊓ T.scale2 (-φ) (B.u κ) ∈ T.C (κ × D) := fun φ =>
    (T.C _).inf_mem hX (T.tensorPow_mem _ _ B.u_mem_class)
  have hS : ∀ φ : ℝ, IsScalarInvariant T ω (X ⊓ T.scale2 (-φ) (B.u κ)) := fun φ =>
    isScalarInvariant_inf (h := hst) (h' := ring_invariant_shift B.u_mem_class (B.bounded_images_form_sublattice κ) _)
  have hMapInfEqShift : ∀ φ : ℝ, regSmul T ω a (X ⊓ T.scale2 (-φ) (B.u κ)) = T.scale2 (val a : ℝ) (X ⊓ T.scale2 (-φ) (B.u κ)) :=
    fun φ => regSmul_eq_tensorPow_val_on_factor T ω hT hε 𝔓 val hValEq14 hP hkAux4 hε0 hu _ (hC φ) (hS φ) φ inf_le_right a ha
  have hlim : Tendsto (fun φ : ℝ => T.rel X (X ⊓ T.scale2 (-φ) (B.u κ))) atTop (𝓝 0) :=
    hIn.congr (fun φ => (T.rel_refl _ _).symm)
  have hMapInfLeMap : ∀ φ : ℝ, regSmul T ω a (X ⊓ T.scale2 (-φ) (B.u κ)) ≤ regSmul T ω a X := fun φ =>
    SubmoduleModel.Sub.map_mono2 _ inf_le_left
  have hMapInfLeShift : ∀ φ : ℝ, regSmul T ω a (X ⊓ T.scale2 (-φ) (B.u κ)) ≤ T.scale2 (val a : ℝ) X := fun φ => by
    rw [hMapInfEqShift φ]
    exact (Closed2.shift_le_shift_iff _ (hC φ) hX).2 inf_le_left
  have hRelMapShiftLe : ∀ φ : ℝ, T.rel (regSmul T ω a X) (T.scale2 (val a : ℝ) X) ≤ T.rel X (X ⊓ T.scale2 (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (regSmul T ω a X) (T.scale2 (val a : ℝ) X)
          ≤ T.rel (regSmul T ω a X) (regSmul T ω a (X ⊓ T.scale2 (-φ) (B.u κ)))
            + T.rel (regSmul T ω a (X ⊓ T.scale2 (-φ) (B.u κ))) (T.scale2 (val a : ℝ) X) :=
            MeasuredSystem.rel_triangle _ _ _ _
        _ = T.rel (regSmul T ω a X) (regSmul T ω a (X ⊓ T.scale2 (-φ) (B.u κ))) := by
            rw [T.rel_eq_zero_of_le (hMapInfLeShift φ), add_zero]
        _ ≤ T.rel X (X ⊓ T.scale2 (-φ) (B.u κ)) := MeasuredSystem.rel_map_le _ _ _ _
  have hRelShiftMapLe : ∀ φ : ℝ, T.rel (T.scale2 (val a : ℝ) X) (regSmul T ω a X) ≤ T.rel X (X ⊓ T.scale2 (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (T.scale2 (val a : ℝ) X) (regSmul T ω a X)
          ≤ T.rel (T.scale2 (val a : ℝ) X) (regSmul T ω a (X ⊓ T.scale2 (-φ) (B.u κ)))
            + T.rel (regSmul T ω a (X ⊓ T.scale2 (-φ) (B.u κ))) (regSmul T ω a X) :=
            MeasuredSystem.rel_triangle _ _ _ _
        _ = T.rel (T.scale2 (val a : ℝ) X) (T.scale2 (val a : ℝ) (X ⊓ T.scale2 (-φ) (B.u κ))) := by
            rw [T.rel_eq_zero_of_le (hMapInfLeMap φ), add_zero, hMapInfEqShift φ]
        _ = T.rel X (X ⊓ T.scale2 (-φ) (B.u κ)) := Closed2.rel_tensor_self _ hX (hC φ)
  have h1 : T.rel (regSmul T ω a X) (T.scale2 (val a : ℝ) X) ≤ 0 := ge_of_tendsto' hlim hRelMapShiftLe
  have h2 : T.rel (T.scale2 (val a : ℝ) X) (regSmul T ω a X) ≤ 0 := ge_of_tendsto' hlim hRelShiftMapLe
  exact le_antisymm (T.strict (le_antisymm h1 bot_le)) (T.strict (le_antisymm h2 bot_le))

end ZeroEstimates.Field
