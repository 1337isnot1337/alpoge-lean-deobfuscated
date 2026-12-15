/- Reading edition
Uses scaling identities for lattice sums and the Weierstrass ℘-function to identify
algebraic torsion-coordinate expressions with analytic Fricke function values.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma second_period_ne_zero3 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma mem_normalized_lattice_iff {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) {z : ℂ} :
    z ∈ (periodPairOf τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := second_period_ne_zero3 Λ
  simp only [PeriodPair.mem_lattice, periodPairOf, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private noncomputable def normalizedLatticeEquiv {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.lattice ≃ (periodPairOf τ).lattice where
  toFun l := ⟨l / Λ.ω₂, (mem_normalized_lattice_iff hτ).2 <| by
    rw [mul_div_cancel₀ _ (second_period_ne_zero3 Λ)]; exact l.2⟩
  invFun l := ⟨Λ.ω₂ * l, (mem_normalized_lattice_iff hτ).1 l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ (second_period_ne_zero3 Λ)
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ (second_period_ne_zero3 Λ)

private lemma normalized_lattice_G {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (n : ℕ) :
    (periodPairOf τ).G n = Λ.ω₂ ^ n * Λ.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (normalizedLatticeEquiv hτ).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / Λ.ω₂ : ℂ) ^ n)⁻¹ = Λ.ω₂ ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

private lemma normalized_weierstrassP {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    (periodPairOf τ).weierstrassP z = Λ.ω₂ ^ 2 * Λ.weierstrassP (Λ.ω₂ * z) := by
  have hc := second_period_ne_zero3 Λ
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (normalizedLatticeEquiv hτ).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (z - (l : ℂ) / Λ.ω₂) ^ 2 - 1 / ((l : ℂ) / Λ.ω₂) ^ 2 =
    Λ.ω₂ ^ 2 * (1 / (Λ.ω₂ * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [show z - (l : ℂ) / Λ.ω₂ = (Λ.ω₂ * z - l) / Λ.ω₂ by
    rw [sub_div, mul_div_cancel_left₀ _ hc]]
  simp only [div_pow, one_div_div]
  ring

noncomputable def algebraicFrickeValue2 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (k : Fin 3) (a : Fin 2 → ZMod p) : L :=
  match k with
  | 0 => algebraMap F L W.c₄ * algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) /
      algebraMap F L W.Δ
  | 1 => algebraMap F L W.c₄ ^ 2 * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 / algebraMap F L W.Δ
  | 2 => algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 / algebraMap F L W.Δ

theorem map_algebraic_fricke_value {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : CompatibleTorsionBasis F L W p ι ζ) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ι (algebraicFrickeValue2 P.e k a) = frickeFunction k p a P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := second_period_ne_zero3 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.g₂, WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [PeriodPair.g₃, WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have hC4Eq : latticeC4 P.τ = Λ.ω₂ ^ 4 * ι (algebraMap F L W.c₄) := by
    rw [latticeC4, PeriodPair.g₂, normalized_lattice_G hτ]
    linear_combination (12 * Λ.ω₂ ^ 4) * hg₂
  have hC6Eq : latticeC6 P.τ = Λ.ω₂ ^ 6 * ι (algebraMap F L W.c₆) := by
    rw [latticeC6, PeriodPair.g₃, normalized_lattice_G hτ]
    linear_combination (216 * Λ.ω₂ ^ 6) * hg₃
  have hDiscriminantScale : latticeDiscriminant P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [latticeDiscriminant, hC4Eq, hC6Eq]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : torsionWeierstrassP p a P.τ =
      Λ.ω₂ ^ 2 * (ι ((P.e a).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    rw [torsionWeierstrassP, normalized_weierstrassP hτ, hx a ha, torsionPoint]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  fin_cases k <;>
    simp only [algebraicFrickeValue2, frickeFunction, map_div₀, map_mul, map_add, map_pow, map_ofNat, hC4Eq,
      hC6Eq, hDiscriminantScale, hX] <;>
    field_simp

end ArithmeticResults
