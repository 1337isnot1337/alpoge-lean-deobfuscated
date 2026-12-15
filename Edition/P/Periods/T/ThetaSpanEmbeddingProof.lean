/- Reading edition
Pulls the lattice back to integer pairs, builds an embedding into a quotient system, and
relates its theta functions to scaled lattice sections to prove the theta span embedding.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.T.TorsionSamplingForPeriodModels
import P.Periods.T.ThetaSpanningProof

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix

namespace ThetaSpanEmbedding

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ArithmeticThetaSystem g k Γ)

def intPairHom (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ RatCharSpace (Fin g) :=
  .mk' ofIntPair2 fun a b => by ext <;> simp [ofIntPair2]

def intLattice2 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := X.lattice.comap (intPairHom g)

theorem smul_mem_intLattice (l : (Fin g → ℤ) × (Fin g → ℤ)) : k • l ∈ intLattice2 X := by
  show ofIntPair2 (k • l) ∈ X.lattice
  have e : ofIntPair2 (k • l) = k • ofIntPair2 l := by ext <;> simp [ofIntPair2]
  rw [e]
  exact X.exponent _ (ofIntPair_mem_intLattice l)

noncomputable def rescaledSystem : ThetaCoverData g k (V (Fin g) ⧸ (intLattice2 X).map (latticeHom g)) ⊥ :=
  periodRepresentationOfLattice X.siegelProof X.ne_zero (smul_mem_intLattice X)

theorem map_eq_zero_iff3 {a : V (Fin g)} : (rescaledSystem X).map a = 0 ↔ a ∈ X.periodLattice3 := by
  show (QuotientAddGroup.mk' _ a : V (Fin g) ⧸ (intLattice2 X).map (latticeHom g)) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, ArithmeticThetaSystem.mem_periodLattice_iff5]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, hl, withTensor_ofIntPair l⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨l, rfl⟩ := mem_intLattice_iff.1 (X.le hb)
    exact ⟨l, hb, (withTensor_ofIntPair l).symm⟩

theorem comp_nsmul_eq_cast_smul (G : V (Fin g) → ℂ) : (fun x : V (Fin g) => G (16 • x)) = fun x => G (((16 : ℕ) : ℝ) • x) :=
  funext fun x => by rw [Nat.cast_smul_eq_nsmul]

theorem lattice_theta_scaled_section {G : V (Fin g) → ℂ} (h : (rescaledSystem X).IsThetaForm2 G) :
    IsLatticeSection X.Ω X.lattice (16 ^ 2) fun x => G (16 • x) := by
  rw [comp_nsmul_eq_cast_smul]
  refine ⟨?_, fun l hl => ?_⟩
  · have e := holomorphic_of_scaled_argument h.1 ((16 : ℕ) : ℝ)
    rwa [mul_one, ← Nat.cast_pow] at e
  · rw [translate_nat_scaled_argument, withTensor_nsmul2, Nat.cast_smul_eq_nsmul, h.2 (withTensor l) ((map_eq_zero_iff3 X).2 (ArithmeticThetaSystem.mem_periodLattice_iff5.2 ⟨l, hl, rfl⟩))]

theorem exists_rescaled_section {F : V (Fin g) → ℂ} (hF : F ∈ latticeSectionSpace X.Ω X.lattice (16 ^ 2)) :
    ∃ G, (rescaledSystem X).IsThetaForm2 G ∧ F = fun x => G (16 • x) := by
  have hF' : IsLatticeSection X.Ω X.lattice (16 ^ 2) F := hF
  obtain ⟨G, hG, rfl⟩ := exists_level_one_rescaling (r := 16) (by norm_num) hF'.1
  refine ⟨G, ⟨hG, fun l hl => ?_⟩, (comp_nsmul_eq_cast_smul G).symm⟩
  obtain ⟨b, hb, rfl⟩ := (map_eq_zero_iff3 X).1 hl
  have e := hF'.2 b hb
  rw [translate_nat_scaled_argument] at e
  have e' := eq_of_scaled_arguments_eq (by norm_num) e
  rwa [withTensor_nsmul2, Nat.cast_smul_eq_nsmul] at e'

end ThetaSpanEmbedding

theorem theta_span_embedding : ThetaSpanEmbedding := by
  intro g k Γ X
  classical
  let Y := ThetaSpanEmbedding.rescaledSystem X
  let e := Fintype.equivFin (LayeredIndex (Fin g) (16 * k))
  let rowFunctions : Fin (Fintype.card (LayeredIndex (Fin g) (16 * k))) → V (Fin g) → ℂ := fun i => Y.val_translate (e.symm i)
  have sub : Set.range Y.val_translate ⊆ Set.range rowFunctions := by
    rintro _ ⟨b, rfl⟩
    exact ⟨e b, by simp [rowFunctions]⟩
  have sys : Y.IsAdapted5 rowFunctions := ⟨fun i => ThetaCoverData.is_lattice_theta_translate_value (X := Y) _,
    fun σ i => (ThetaCoverData.is_lattice_theta_translate_value (X := Y) _).galois_one σ, fun b => Submodule.subset_span (sub ⟨b, rfl⟩)⟩
  obtain ⟨f, Λ, M⟩ := sys.exists_importedModel
  refine ⟨_, fun i a => rowFunctions i (16 • a), f, Λ, le_antisymm ?_ fun F hF => ?_, M.embeds,
    fun a => (M.mem_iff a).trans (ThetaSpanEmbedding.map_eq_zero_iff3 X), fun a => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ThetaSpanEmbedding.lattice_theta_scaled_section X (ThetaCoverData.is_lattice_theta_translate_value (X := Y) _)
  · obtain ⟨G, hG, rfl⟩ := ThetaSpanEmbedding.exists_rescaled_section X hF
    have m := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun x : V (Fin g) => 16 • x)
      (Submodule.span_mono sub (lattice_theta_spanning _ _ _ _ Y G hG))
    rwa [Submodule.map_span, ← Set.range_comp] at m
  · obtain ⟨c, c₀, hc⟩ := M.value a
    exact ⟨c⁻¹, inv_ne_zero c₀, by rw [show f (remaining_condition X.Ω a) = _ from hc, inv_smul_smul₀ c₀]⟩

end PeriodLatticeRealization.ConcreteEstimates
