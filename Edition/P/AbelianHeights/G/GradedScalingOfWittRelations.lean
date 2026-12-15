/- Reading edition
Shows that the graded scaling automorphism by a unit t multiplies the relation polynomials
by an explicit power of t, which yields the grading statement from the Witt morphism
transfer.
-/

module
public import P.AbelianHeights.W.WittRelationExistence
public import P.AbelianHeights.C.ChartNormBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open SlotRelation Matrix

namespace transferImpliesGrading

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : ProductCompatibility k} {𝒜 : LiftingAtlas 𝒮}
  {Λ : FrameRelations 𝒮.Base E Θ 𝒮.dim}

private theorem sum_mul_linear_combination {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, X i * (a * Y i + b * Z i) = a * ∑ i, X i * Y i + b * ∑ i, X i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_sub_mul_linear_combination {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, (a * X i - b * Y i) * Z i = a * ∑ i, X i * Z i - b * ∑ i, Y i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gradedScaling_act_relation_polys (hWitness : wittMorphismTransfer) (p : ℕ) [Fact p.Prime] [CharP k p] (η : AtlasDerivationData 𝒜 Λ)
    {P₀ : FunctionDualIndex 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : FunctionDualIndex 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}
    (hD : isAtlasPolynomialFamily η p P₀ P) (b : ℕ) (hb : 𝒮.rank * 𝒮.offset6 + (𝒮.rank + 1) * 𝒮.orderBound4 = b)
    (t : kˣ) (z : k) (l : FunctionDualIndex 𝒮) (f : 𝒮.Frame) (e : E) :
    (𝒜.pick4 t).act3 (P₀ l f e) + z • ∑ i, (𝒜.pick4 t).act3 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p =
        (t : k) ^ (p * (𝒮.degree6 + 1) + b) • P₀ l f e ∧
      ∀ i, (t : k) ^ p • (𝒜.pick4 t).act3 (P l f e i) =
        (t : k) ^ (p * (𝒮.degree6 + 1) + b) • P l f e i := by
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.dualNumberDatum.injective p
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  have hfac : ((t : k) ^ 𝒮.offset6) ^ 𝒮.rank * ((t : k) ^ 𝒮.orderBound4) ^ (𝒮.rank + 1) =
      (t : k) ^ b := by
    have h : (t ^ 𝒮.offset6) ^ 𝒮.rank * (t ^ 𝒮.orderBound4) ^ (𝒮.rank + 1) = t ^ b := by
      rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add,
        ← _root_.zpow_natCast t b, ← hb]
      congr 1
      push_cast
      ring
    simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val h
  have hc := transferImpliesExistence.coeffs_eq_zero_of_vanishing_on_derivations p 𝒜.gen f (𝒜.hJacobianUnit f)
    (𝒜.gen.coord ((𝒜.pick4 t).act3 (P₀ l f e) + z • ∑ i, (𝒜.pick4 t).act3 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p) -
      𝒜.gen.coord ((t : k) ^ (p * (𝒮.degree6 + 1) + b) • P₀ l f e))
    (fun i => 𝒜.gen.coord ((t : k) ^ p • (𝒜.pick4 t).act3 (P l f e i)) - 𝒜.gen.coord ((t : k) ^ (p * (𝒮.degree6 + 1) + b) • P l f e i))
    fun δ ϖ hδ hϖ => by
      obtain ⟨δ', hDeltaPos, hDeltaApply, hForms⟩ := exists_twisted_derivation_lift universal_root_algebra derivation_carry_formula p _ _ _ _ _ _ _ _
        𝒜.gen.dualNumberDatum 𝒜.dualNumberGrading (𝒜.pick4 t).toMorphism2 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
        (algebraMap k 𝒜.Gen z) δ ϖ (fun d v hWitness => by rw [(𝒜.pick4 t).onFun_degree d v hWitness, hunit]) hϖ
      have h₁ := hWitness p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (𝒜.pick4 t).toMorphism2 η.gen.η η.gen.η
        (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.offset6)) (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.orderBound4))
        (algebraMap k 𝒜.Gen (t : k)) (fun l f e => 𝒜.gen.coord (P₀ l f e))
        (fun l f e i => 𝒜.gen.coord (P l f e i)) δ' ϖ hD.1 (𝒜.pick4 t).compatible
        (fun e => by rw [η.pick4 t e]; funext i; rw [Algebra.smul_def]) hDeltaPos hForms l f e
      have h₂ := hWitness p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (DifferentialReductionData.Morphism2.refl2 _) η.gen.η η.gen.η 1 1 1
        (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) δ ϖ hD.1
        ⟨fun j => by simp [DifferentialReductionData.Morphism2.refl2], fun l ω => by
          rw [DifferentialReductionData.Morphism2.push_refl]; simp [DifferentialReductionData.Morphism2.refl2]⟩
        (fun e => by simp [DifferentialReductionData.Morphism2.refl2]) hδ hϖ.refl2 l f e
      simp only [DifferentialReductionData.Morphism2.refl2, RingHom.id_apply, one_pow, one_mul] at h₂
      have hCoeffEval := fun i => hDeltaApply _ (𝒜.grading f i)
      simp only [(𝒜.pick4 t).coord_act, hCoeffEval, 𝒜.gen.hBaseCoord,
        (𝒜.pick4 t).act_grade _ _ (𝒮.jacobian_mem_grade f)] at h₁
      have hcoe : ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t : 𝒜.Genˣ) : 𝒜.Gen) = algebraMap k 𝒜.Gen t := rfl
      simp only [hcoe, map_add, map_sub, map_smul, map_sum, map_mul, map_pow, Algebra.smul_def,
        AlgHom.commutes] at h₁ ⊢
      have hf' := congrArg (algebraMap k 𝒜.Gen) hfac
      simp only [map_mul, map_pow] at hf'
      rw [sum_mul_linear_combination] at h₁
      rw [sum_sub_mul_linear_combination]
      linear_combination h₁ - algebraMap k 𝒜.Gen (t : k) ^ (p * (𝒮.degree6 + 1) + b) * h₂ + (algebraMap k 𝒜.Gen (t : k) ^ p *
        (algebraMap k 𝒜.Gen (t : k) ^ 𝒮.degree6) ^ p * 𝒜.gen.coord (𝒮.red (𝒮.jacobian f)) ^ p *
        frameCombination 𝒜.gen p l (η.gen.η e) ϖ) * hf'
  refine ⟨𝒜.inj_map (sub_eq_zero.1 hc.1), fun i => 𝒜.inj_map (sub_eq_zero.1 (hc.2 i))⟩

end transferImpliesGrading

open transferImpliesGrading in
public theorem transferImpliesGrading_holds : transferImpliesGrading := by
  intro hWitness p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD b hb l f e
  have hLift := fun t z => gradedScaling_act_relation_polys hWitness p η hD b hb t z l f e
  have hinf : (Set.univ : Set kˣ).Infinite := by
    have : Infinite (({0}ᶜ : Set k)) := Set.infinite_coe_iff.2 (Set.finite_singleton (0 : k)).infinite_compl
    refine Set.infinite_of_injective_forall_mem (f := fun x : ({0}ᶜ : Set k) => Units.mk0 x.1 x.2) ?_ ?_
    · intro x y h; exact Subtype.ext (congrArg Units.val h)
    · intro x; trivial
  have hPi : ∀ (t : kˣ) i, (𝒜.pick4 t).act3 (P l f e i) = (t : k) ^ (p * 𝒮.degree6 + b) • P l f e i := by
    intro t i
    have h := (hLift t 0).2 i
    refine smul_right_injective 𝒮.Red (pow_ne_zero p t.ne_zero) ?_
    simp only [h, smul_smul, ← pow_add]
    ring_nf
  have hP₀ : ∀ t : kˣ, (𝒜.pick4 t).act3 (P₀ l f e) = (t : k) ^ (p * (𝒮.degree6 + 1) + b) • P₀ l f e := by
    intro t; simpa using (hLift t 0).1
  have hom : ∀ (c : 𝒮.Red) (w : ℕ), (∀ t : kˣ, (𝒜.pick4 t).act3 c = (t : k) ^ w • c) → c ∈ 𝒮.grade w := by
    intro c w h
    rcases homogeneous_of_scaling_eigenvector k 𝒮.Red 𝒮.grade Set.univ c w hinf fun t _ =>
      ⟨(𝒜.pick4 t).act3, (𝒜.pick4 t).act_grade, by rw [h t, _root_.zpow_natCast]⟩ with h0 | ⟨d, hd, hc⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rwa [← Nat.cast_inj.1 hd]
  refine ⟨hom _ _ hP₀, fun i => hom _ _ (hPi · i), ?_⟩
  have h1 := (hLift 1 1).1
  simp only [hP₀ 1, hPi 1, Units.val_one, one_pow, one_smul] at h1
  simpa using h1

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
