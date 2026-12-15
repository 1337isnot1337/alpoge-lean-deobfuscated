/- Reading edition
Descends torsion relations through complex field embeddings and shows that multiplying the
sum of a half-period and a p-torsion parameter by 2p gives a lattice element.
-/

module
public import P.Consequences.E.EllipticTorsionHeightStatements

public section

namespace ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds

open StatementData Module NumberField

namespace TranslatedTorsionDescent

lemma map_short_curve {K : Type} [Field K] (f : K →+* ℂ) (c₄ c₆ : K) :
    (shortWeierstrassModel c₄ c₆).map f = shortWeierstrassModel (f c₄) (f c₆) := by
  simp [shortWeierstrassModel, WeierstrassCurve.map, map_ofNat f 27, map_ofNat f 54]

lemma torsion_of_map_torsion {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (W : WeierstrassCurve K)
    (W' : WeierstrassCurve ℂ) (hW : W.map f = W') {x y : K} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (f x) (f y)) (n : ℕ)
    (hn : n • (.some _ _ h' : W'.toAffine.Point) = 0) :
    n • (.some x y h : W.toAffine.Point) = 0 := by
  subst hW
  let := f.toAlgebra
  have e :=
    map_nsmul (WeierstrassCurve.Affine.Point.map (W' := W) (F := K) (Algebra.ofId K ℂ)) n
      (WeierstrassCurve.Affine.Point.some x y h : (W.baseChange K).toAffine.Point)
  exact WeierstrassCurve.Affine.Point.map_injective (W' := W) (F := K) (Algebra.ofId K ℂ)
    (e.trans hn)

lemma short_curve_torsion_descent {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (c₄ c₆ x y : K)
    (C₄ C₆ X Y : ℂ) (h₄ : f c₄ = C₄) (h₆ : f c₆ = C₆) (hx : f x = X) (hy : f y = Y) (n : ℕ)
    (hC : ∃ h, n • (.some X Y h : (shortWeierstrassModel C₄ C₆).toAffine.Point) = 0) :
    ∃ h : (shortWeierstrassModel c₄ c₆).toAffine.Nonsingular x y,
      n • (.some x y h : (shortWeierstrassModel c₄ c₆).toAffine.Point) = 0 := by
  subst h₄ h₆ hx hy
  obtain ⟨h', hn⟩ := hC
  have h : (shortWeierstrassModel c₄ c₆).toAffine.Nonsingular x y := by
    rw [← WeierstrassCurve.Affine.map_nonsingular (W := (shortWeierstrassModel c₄ c₆).toAffine) f.injective]
    rwa [WeierstrassCurve.Affine.map, map_short_curve]
  exact ⟨h, torsion_of_map_torsion f _ _ (map_short_curve f c₄ c₆) h h' n hn⟩

lemma two_mul_p_smul_translate_mem_lattice {p : ℕ} [NeZero p] (Λ : PeriodPair) (h : Fin 2 → ZMod 2)
    (a : Fin 2 → ZMod p) : ((2 * p : ℕ) : ℂ) * halfPeriodAddTorsionLift Λ h a ∈ Λ.lattice := by
  rw [PeriodPair.mem_lattice]
  refine ⟨p * (h 0).val + 2 * (a 0).val, p * (h 1).val + 2 * (a 1).val, ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [halfPeriodAddTorsionLift, torsionLift]
  push_cast
  field_simp
  ring

end TranslatedTorsionDescent

open TranslatedTorsionDescent in
theorem translated_torsion_of_wp_torsion : TranslatedTorsionDescent := by
  intro hW p _ L _ j Λ A _ hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hdisc, -, ⟨u, v, hu, hWitness⟩, x, y, hxy, -⟩ := hL
  let S : Set AlgebraicNumbers2 :=
    Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => x q.1 q.2) ∪
      Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => y q.1 q.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let M : IntermediateField ℚ AlgebraicNumbers2 := L ⊔ IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  have : NumberField M := ⟨⟩
  have hLocAux : L ≤ M := le_sup_left
  have hSM : ∀ z ∈ S, z ∈ M := fun z hz => le_sup_right (a := L) (IntermediateField.subset_adjoin ℚ S hz)
  let f : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hf : ∀ z : M, f z = ((z : AlgebraicNumbers2) : ℂ) := fun _ => rfl
  let c₄ : M := IntermediateField.inclusion hLocAux u / 108
  let c₆ : M := IntermediateField.inclusion hLocAux v / 216
  have h₄ : f c₄ = Λ.g₂ / 108 := by
    simp only [c₄, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 108) hu
  have h₆ : f c₆ = Λ.g₃ / 216 := by
    simp only [c₆, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 216) hWitness
  refine ⟨M, inferInstance, c₄, c₆, hLocAux, h₄, h₆, fun h a hz => ?_⟩
  let xM : M := ⟨x h a, hSM _ (Or.inl ⟨(h, a), rfl⟩)⟩
  let chainModule : M := ⟨y h a, hSM _ (Or.inr ⟨(h, a), rfl⟩)⟩ / 2
  have hx : f xM = Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a) := (hxy h a).1
  have hy : f chainModule = Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a) / 2 := by
    simp only [chainModule, map_div₀, map_ofNat]
    exact congrArg (· / 2) (hxy h a).2
  have hDiscStep : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 := by rw [hdisc]; norm_num
  obtain ⟨hP, hn⟩ := short_curve_torsion_descent f c₄ c₆ xM chainModule _ _ _ _ h₄ h₆ hx hy (2 * p)
    (hW Λ _ (2 * p) hDiscStep hz (two_mul_p_smul_translate_mem_lattice Λ h a))
  exact ⟨xM, chainModule, hP, hx, hy, hn⟩

end ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds
