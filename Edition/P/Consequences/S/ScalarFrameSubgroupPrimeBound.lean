/- Reading edition
Identifies the Galois action on analytic torsion points up to sign and uses a scalar frame
subgroup to bound p in terms of its fixed field degree.
-/

module
public import P.Consequences.G.GaloisTransportOfFrickeTorsionFrames
public import P.Consequences.D.DescentOfStableComplexTorsion
public import P.Consequences.S.ScaledLatticeTorsionParametrization

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem exists_galois_aut_of_complex_aut (hL : IsGalois ℚ L) (ι : L →+* ℂ) (τ : ℂ ≃+* ℂ) :
    ∃ s : L ≃ₐ[ℚ] L, ∀ x, τ (ι x) = ι (s x) := by
  let : Algebra L ℂ := ι.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  let τ' : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := τ) fun x => by simp
  exact ⟨τ'.restrictNormal L, fun x => (τ'.restrictNormal_commutes L x).symm⟩

omit [NumberField F] in
private theorem galois_torsion_action_up_to_sign (f : Frame W p L) (hj : jInv2 W ≠ 0) (hj' : jInv2 W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x, τ (f.ι x) = f.ι (s x)) {Λ : PeriodPair} {c : ℂ}
    (hΛ : IsCompatiblePeriodPair (W.map (f.ι.comp a)) Λ) (hc : c ≠ 0)
    (hCardLe18 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPairOf (f.τ a)).lattice, z = c * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      mapAffinePointTo (τ : ℂ →+* ℂ) h (weierstrassPoint (W.map (f.ι.comp a)) Λ (c * torsionPoint p v (f.τ a))) =
        weierstrassPoint (W.map (f.ι.comp a)) Λ (c * torsionPoint p ((ε • f.S s a) *ᵥ v) (f.τ a)) := by
  have key : ∀ b, (s : L →+* L).comp a = b → ∀ (hBetaPowLeLambda : IsCompatiblePeriodPair (W.map (f.ι.comp b)) Λ)
      (hLatticeTwo : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPairOf (f.τ b)).lattice, z = c * ω)
      (h₂ : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b)),
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
        mapAffinePointTo (τ : ℂ →+* ℂ) h₂
            (weierstrassPoint (W.map (f.ι.comp a)) Λ (c * torsionPoint p v (f.τ a))) =
          weierstrassPoint (W.map (f.ι.comp b)) Λ (c * torsionPoint p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    rintro b rfl hBetaPowLeLambda hLatticeTwo h₂
    exact frame_torsion_map_eq_signed_action f hj hj' hp s a τ hτ hΛ hc hCardLe18 hBetaPowLeLambda hc hLatticeTwo h₂
  exact key a hsa hΛ hCardLe18 h

theorem prime_le_bound_of_scalar_subgroup {B : ℕ → ℕ} (hB : stableCyclicTorsionBound B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv2 W ≠ 0) (hj' : jInv2 W ≠ 1728) (hExpFactor : NoComplexMultiplication W) (hp : 1000 ≤ p) (a : F →+* L)
    (H : Subgroup (L ≃ₐ[ℚ] L)) (hH : ∀ s ∈ H, (s : L →+* L).comp a = a ∧ IsScalarMatrix (f.S s a)) {m : ℕ}
    (hm : finrank ℚ (IntermediateField.fixedField H) ≤ m) : p ≤ B m := by
  have := f.twoVarietyResultProof
  set K := IntermediateField.fixedField H
  have haK : ∀ x, a x ∈ K := fun x => (IntermediateField.mem_fixedField_iff H _).2 fun s hs =>
    RingHom.congr_fun (hH s hs).1 x
  let a' : F →+* K := a.codRestrict K.toSubfield haK
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hκ : κ.comp a' = f.ι.comp a := rfl
  obtain ⟨Λ, c, hΛ, hc, hCardLe18⟩ := exists_compatible_scaled_period_pair f hΔ a
  obtain ⟨e, ⟨he, -⟩, hRealization⟩ := exists_scaled_torsion_parametrization (f.τ a) p hΛ hc hCardLe18
  have hP : addOrderOf (e (Pi.single 0 1)) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
    · rw [Ne, ← map_zero e, he.eq_iff]
      exact fun h0 => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_fun h0 0)
  rw [← hP]
  refine stable_complex_torsion_order_le hB hΔ hExpFactor (f.ι.comp a) a' κ hκ hm _ (by rw [hP]; exact
    (Fact.out : p.Prime).pos) ?_
  intro τ h hAlgIndep8
  obtain ⟨s, hs⟩ := exists_galois_aut_of_complex_aut f.twoVarietyResultProof f.ι τ
  have hSqrtLe3 : s ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    rintro ⟨x, hx⟩
    exact f.ι.injective ((hs x).symm.trans (hAlgIndep8 ⟨x, hx⟩))
  obtain ⟨hsa, d, hd⟩ := hH s hSqrtLe3
  obtain ⟨ε, -, hε⟩ := galois_torsion_action_up_to_sign f hj hj' hp s a hsa τ hs hΛ hc hCardLe18 h
  have h1 := hε (Pi.single 0 1)
  rw [← hRealization, ← hRealization] at h1
  rw [h1, hd, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← ZMod.natCast_zmod_val (ε * d), Nat.cast_smul_eq_nsmul, map_nsmul]
  exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _

end ArithmeticResults.DegreeTheory
