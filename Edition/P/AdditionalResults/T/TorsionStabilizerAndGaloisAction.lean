/- Reading edition
Proves that the stabilizer of finite N-torsion of size at most c is a normal subgroup of
index at most c factorial, and deduces a Galois-action predicate on geometric points from
a condition above bound m.
-/

import P.AdditionalResults.F.FinitePlaceEmbeddingsAndNormProducts
import P.AdditionalResults.U.UnderlyingAbelianVariety
import P.AdditionalResults.G.GaloisLiftingForUniformizationFamilies

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M L : ComplexSubfield} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ}
  {ε : ℚ → AlgNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)}

theorem exists_normal_torsion_stabilizer {G C : Type} [Group G] [AddCommGroup C] (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne', k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q => Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

theorem galois_action_property_of_places {A : AbelianVarietyGalois.AbelianVariety3 K} {m : ℕ}
    (h : ∀ (w : AbelianVarietyGalois.FinitePlace6 K) (E : AbelianVarietyGalois.CoordinateRankEmbedding w), m < E.p → AbelianVarietyGalois.GoodReduction3 A w) :
    FixesPrimeToTorsion (fun (γ : absoluteGaloisGroup K) (P : Hypotheses.GeometricPoint2 (model5 A)) => γ • P) m := by
  intro p _ i γ lt f N y n z
  let E : CoordinateRankEmbedding (ArithmeticAuxiliaries.embeddingPrime (i.comp (algebraMap K AlgNumbers))) := ⟨p, i, fun _ => Iff.rfl⟩
  exact h _ ⟨p, i, E.above⟩ lt γ ⟨⟨p, i, E.above⟩, f⟩ N y
    (fun c => n (Int.natCast_dvd_natCast.1 ((E.place_divides_iff_prime_dvd N).1 c))) z

end diagonalEqualizer.stepFiber

end
