/- Reading edition
Derives regularity of a rational function multiplied by local canonical, ideal and
hyperplane divisor equations from the corresponding differential form condition.
-/

module
public import P.Arithmetic.P.ProjectiveModelDivisorStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.Complete2.CanonicalSectionRegularity
open AlgebraicGeometry ArithmeticCore.V.SchemeSetting2

variable {k : Type} [Field k] {V : SmoothProjModel k}

private theorem regular_form_at_to_variety {x : V.X} {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (h : V.IsRegularFormAt2 x ω) : Variety2.IsRegularFormAt2 (V := toVariety3 V) x ω := by
  obtain ⟨T, c, z, rfl⟩ := h
  exact ⟨T, fun τ => algebraMap _ V.K (c τ), fun τ i => algebraMap _ V.K (z τ i),
    fun τ => ⟨c τ, rfl⟩, fun τ i => ⟨z τ i, rfl⟩, rfl⟩

private theorem mul_eq_mul_inv_ratio_pow {F : Type} [Field F] {g t f κ d e : F} (n : ℕ) (hg : g ≠ 0)
    (ht : t ≠ 0) : f * (κ * d * e ^ n) = g * t ^ n * f * κ * (g / d)⁻¹ * ((t / e)⁻¹) ^ n := by
  rw [inv_div, inv_div, div_pow]
  field_simp

end ArithmeticCore.Complete2.CanonicalSectionRegularity

namespace ArithmeticCore.Complete2
open AlgebraicGeometry ArithmeticCore.V.SchemeSetting2 CanonicalSectionRegularity

theorem canonical_section_regularity : CanonicalSectionRegularity := by
  intro k _ V D K D' A ω a f hK hD hA hω x
  obtain ⟨b, hxb, U, hxU, h, hMuLeHi, hreg⟩ := hω x
  have hu := hD U h x hxU hMuLeHi
  have hWitness := hA b x hxb
  set g := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU h)
  set t := V.coord 0 / V.coord b
  have hEqn4 : IsRegularAt2 x (g * t ^ a * f * K.eqn x) := by
    refine (hK.2 x _).1 ?_
    have := regular_form_at_to_variety hreg
    rwa [smul_smul] at this
  have hg0 : g ≠ 0 := fun h0 => hu.1 (by rw [h0, zero_div])
  have hPos12 : t ≠ 0 := fun h0 => hWitness.1 (by rw [h0, zero_div])
  rw [mul_eq_mul_inv_ratio_pow a hg0 hPos12]
  exact (localRing2 x).mul_mem ((localRing2 x).mul_mem hEqn4 hu.2.2) ((localRing2 x).pow_mem hWitness.2.2 a)

end ArithmeticCore.Complete2
