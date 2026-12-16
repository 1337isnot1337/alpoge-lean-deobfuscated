/- Reading edition
Uses the correspondence between morphisms and integral matrices on torsion to bound homomorphisms
and control the height tail. The resulting estimates concern Galois maps and endomorphisms.
-/

import P.AdditionalResults.T.TorsionParametrizationReductions
import P.AdditionalResults.T.TorsionHomomorphismsAsMatrices

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.DualityBounds
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj TorsionPoints2 Matrix

variable {K : Ground2} {A B : AbelianVariety2 K} {g g' : ℕ}

theorem hom_bound_of_dual_torsion (Φ : LevelStructure3 A g) (Φ' : LevelStructure3 B g') (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)) (hT : HomLiftBound Φ.L Φ'.L X) :
    GaloisMapsLiftToHom X A B := by
  obtain ⟨N, hNPos26, hNX, hN⟩ := hT
  refine ⟨N, hNPos26, hNX, fun n hn φ hφ hPhiProp => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hPowOne4 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.tEmbedding m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := exists_matrix_of_torsion_map (Φ.t m) (Φ'.t m) (Φ.tEmbedding m).2 (Φ'.tEmbedding m).1 (Φ'.tEmbedding m).2 hφ
  have hc : ∀ s, M * reduceMod4 m (Φ.L.ρ s) = reduceMod4 m (Φ'.L.ρ s) * M := by
    intro s
    refine matrix_eq_of_injective_torsion (Φ'.t m) (Φ'.tEmbedding m).1 fun p => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← Φ'.law, ← hM, ← Φ.law]
    exact hPhiProp s _ (hPowOne4 p)
  obtain ⟨a, haU, ha⟩ := hN m M hc
  obtain ⟨f, hf⟩ := hD.mor a haU
  refine ⟨f, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.tEmbedding m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  refine (hf m p).trans ?_
  rw [ha, smul_mulVec, ofAdd_nsmul, map_pow, ← hM]

theorem height_tail_of_dual_torsion (Φ : LevelStructure3 A g) (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤)) (hI : CommutantGeneratedBound Φ.L X) :
    GaloisSpansEndomorphisms X A := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  obtain ⟨N, hNPos26, hNX, hN⟩ := hI m
  refine ⟨N, hNPos26, hNX, fun φ hφ hPhiProp2 => ?_⟩
  have hPowOne4 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.tEmbedding m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := exists_matrix_of_torsion_map (Φ.t m) (Φ.t m) (Φ.tEmbedding m).2 (Φ.tEmbedding m).1 (Φ.tEmbedding m).2 hφ
  have hc : ∀ u ∈ Hom Φ.L Φ.L ⊤, M * intMatrixCast4 (ZMod m) u = intMatrixCast4 (ZMod m) u * M := by
    intro u hu
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine matrix_eq_of_injective_torsion (Φ.t m) (Φ.tEmbedding m).1 fun p => ?_
    have h1 := hf m (M *ᵥ p)
    have h2 := hf m p
    have h3 := hPhiProp2 f (Φ.t m (Multiplicative.ofAdd p)) (hPowOne4 p)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← h1, ← hM, ← h2]
    exact h3
  obtain ⟨l, hl⟩ := hN M hc
  refine ⟨l, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.tEmbedding m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  rw [hM, ← map_pow, ← ofAdd_nsmul, ← smul_mulVec, hl]
  clear hl
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_mulVec, ofAdd_add, map_mul]
    rw [ih, Φ.law]

end TorsionPoints2.P.DualityBounds

theorem TorsionPoints2.P.third_supplement_proof : TorsionPoints2.HomAndGaloisLiftReduction := fun _ _ _ _ _ _ Φ Φ' X =>
  ⟨TorsionPoints2.P.DualityBounds.hom_bound_of_dual_torsion Φ Φ' X, TorsionPoints2.P.DualityBounds.height_tail_of_dual_torsion Φ X⟩
