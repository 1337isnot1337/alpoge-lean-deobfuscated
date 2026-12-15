/- Reading edition
Proves that an iterated derivation linear combination of constant-independent elements
cannot vanish identically against a nonzero vector, then combines Wronskian and
commutation packages to construct first integrals.
-/

module
public import P.Vojta.F.FirstIntegralsFromBoundedRowsAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Main9

namespace Main9

theorem derivation_eq_zero_of_mem_span2 {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

theorem exists_iterated_deriv_combo_ne_zero {K L : Type} [Field K] [CharZero K] [Field L] (ι : K →+* L) (wronskian : WronskianCriterion2)
    {r : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (hx : IndependentOverConstants v x) (y : τ → L) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), ∑ b, y b * ι (generated_app (v ∘ a) (x b)) ≠ 0 := by
  obtain ⟨m, a, hWronskian⟩ := wronskian K r τ v x hx
  set M : Matrix τ τ K := Matrix.of fun b l => generated_app (v ∘ a b) (x l) with hMDef
  have hM : (ι.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero ι).mpr hWronskian
  have hMulVecNeZero : Matrix.mulVec (ι.mapMatrix M) y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hMulVecNeZero
  refine ⟨m b, a b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, hMDef, Matrix.of_apply,
    Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end Main9

theorem first_integrals_from_row_transforms_step : FirstIntegralsFromRowTransformsStep := by
  intro commuting span wronskian independent small order 𝒮 X Φ r v lam hLamBound hΦ hV hLatticeNorm
  by_contra hno
  obtain ⟨v', hVanish, hVNeZero, hcomm⟩ := commuting 𝒮 X r v hV
  have hNegLam : ∀ Φ', X.RepresentsWithOpposite Φ' → Φ ⊆ Φ' → X.HasBoundedRowTransform Φ' v' (-lam) :=
    fun Φ' h₁ h₂ => span 𝒮 X Φ' r v v' (-lam) hV.1 hVNeZero (hLatticeNorm Φ' h₁ h₂)
  have hNotProp : ¬ X.HasIndependentFirstIntegrals v' := by
    rintro ⟨b, t, hb, ht, hEq⟩
    refine hno ⟨b, t, hb, ht, fun a k => ?_⟩
    refine Main9.derivation_eq_zero_of_mem_span2 (s := Set.range v') ?_ ?_
    · rintro d ⟨c, rfl⟩
      exact hEq c k
    · rw [hVNeZero]
      exact Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨t, htSpec, hind⟩ := independent 𝒮 X r v' hVanish hNotProp
  obtain ⟨H, hH⟩ := order 𝒮 X (r + 1) t htSpec
  obtain ⟨k, y, hy0, hySmall, hYSmall⟩ := small 𝒮 X r v' t (⌈H / lam⌉₊ + 1) hVanish hcomm
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hy0 (funext fun b => (b 0).elim0))
  classical
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.ι (generated_app (v' ∘ a) (power2 t b)) ≠ 0 :=
    Main9.exists_iterated_deriv_combo_ne_zero X.ι wronskian v' (power2 t) (hind k) y hy0
  have hm : (Nat.find hex : ℝ) * lam ≤ k * H := hH Φ r k (Nat.find hex) v' lam y hΦ hVanish hNegLam hySmall
    (fun j hj a => by
      by_contra h
      exact Nat.find_min hex hj ⟨a, h⟩)
    (Nat.find_spec hex)
  have hKLeFind : (⌈H / lam⌉₊ + 1) * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (hYSmall _ (not_le.mp h) a)
  have hKLeFindReal : ((⌈H / lam⌉₊ : ℝ) + 1) * k ≤ Nat.find hex := by exact_mod_cast hKLeFind
  have hA : H < ((⌈H / lam⌉₊ : ℝ) + 1) * lam := by
    have h := Nat.le_ceil (H / lam)
    rw [div_le_iff₀ hLamBound] at h
    nlinarith
  have hKPos : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hKLeFindReal hLamBound.le, mul_lt_mul_of_pos_left hA hKPos]

end ArithmeticCore.V.AbcCriteria.Main9
