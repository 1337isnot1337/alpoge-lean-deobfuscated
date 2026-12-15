/- Reading edition
Uses complex uniformization to represent the shifted x-coordinate of a nonzero point
killed by p as ℘(z), where z lies outside the lattice and pz lies inside.
-/

module

public import P.Consequences.C.CyclicQuotientTorsionHeightInputs

@[expose] public section

namespace ArithmeticResults

open NumberField WeierstrassCurve

open Classical in
theorem exists_wp_lift_of_nonzero_torsion {L : Type} [Field L] [NumberField L] (hU : CompatiblePeriodPairExists)
    (hA : ComplexUniformization3) (W : WeierstrassCurve L) (hΔ : W.Δ ≠ 0) (v : InfinitePlace L) (p : ℕ)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hpP : p • P = 0) :
    ∃ (Lp : PeriodPair) (z : ℂ), IsCompatiblePeriodPair (W.map v.embedding) Lp ∧ z ∉ Lp.lattice ∧
      (p : ℂ) * z ∈ Lp.lattice ∧ v.embedding (P.xRep 0 + W.b₂ / 12) = Lp.weierstrassP z := by
  let _ : Algebra L ℂ := v.embedding.toAlgebra
  have hDeltaAux : (W.map v.embedding).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  obtain ⟨Lp, hLp⟩ := hU _ hDeltaAux
  obtain ⟨φ, hPhiSpec, hMapEq41, hPhi3⟩ := hA _ Lp hLp
  let ι : W.toAffine.Point →+ (W.map v.embedding).toAffine.Point :=
    Affine.Point.map (W' := W) (Algebra.ofId L ℂ)
  have hι : Function.Injective ι := Affine.Point.map_injective (W' := W) (Algebra.ofId L ℂ)
  obtain ⟨z, hz⟩ := hPhiSpec (ι P)
  have hZero : z ∉ Lp.lattice := by
    intro h
    apply hP
    apply hι
    rw [map_zero, ← hz]
    exact (hMapEq41 z).mpr h
  refine ⟨Lp, z, hLp, hZero, ?_, ?_⟩
  · apply (hMapEq41 _).mp
    rw [← nsmul_eq_mul, map_nsmul, hz, ← map_nsmul, hpP, map_zero]
  · have hx := hPhi3 z hZero
    rw [hz] at hx
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP
    · have hXRep : (ι (Affine.Point.some x y h)).xRep 0 = v.embedding x := rfl
      rw [hXRep, WeierstrassCurve.map_b₂] at hx
      rw [map_add, map_div₀, map_ofNat]
      change v.embedding x + _ = _
      rw [hx]
      ring

end ArithmeticResults
