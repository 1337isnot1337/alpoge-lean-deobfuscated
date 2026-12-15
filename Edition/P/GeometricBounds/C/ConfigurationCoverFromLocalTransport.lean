/- Reading edition
Builds twisted product covering spaces over injective configurations from a local
transport cocycle, with quotient covers by residual subgroups, assembling a configuration
cover system from periodic boundary sections.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec)

section TameRamification

variable {B G : Type} [TopologicalSpace B] [Group G]

private def TransportCoverSpace (_ : LocalTransportCoverExistence) (K : B → B → G) (_ : HasWeightedTransitions K) (F : Type) [MulAction G F] [Nonempty F] :
    Type := B × F

variable (hC : LocalTransportCoverExistence) (K : B → B → G) (hK : HasWeightedTransitions K)

private def TransportCoverSpace.mk {F : Type} [MulAction G F] [Nonempty F] (x : B) (f : F) : TransportCoverSpace hC K hK F := (x, f)

@[instance_reducible]
private def modelTopology (F : Type) [MulAction G F] [Nonempty F] : TopologicalSpace (TransportCoverSpace hC K hK F) :=
  Classical.choose (hC B G F K hK)

attribute [local instance] modelTopology

private lemma model_is_covering_map (F : Type) [MulAction G F] [Nonempty F] :
    IsCoveringMap (fun p : TransportCoverSpace hC K hK F => p.1) :=
  (Classical.choose_spec (hC B G F K hK)).1

private lemma model_nhds_eq {F : Type} [MulAction G F] [Nonempty F] (p : TransportCoverSpace hC K hK F) :
    𝓝 p = map (fun x => TransportCoverSpace.mk hC K hK x (K p.1 x • p.2)) (𝓝 p.1) :=
  (Classical.choose_spec (hC B G F K hK)).2 p.1 p.2

private lemma continuous_map_fiber {F F' : Type} [MulAction G F] [Nonempty F] [MulAction G F'] [Nonempty F']
    (h : F → F') (hh : ∀ (g : G) f, h (g • f) = g • h f) :
    Continuous fun p : TransportCoverSpace hC K hK F => TransportCoverSpace.mk hC K hK p.1 (h p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  unfold ContinuousAt
  rw [model_nhds_eq, model_nhds_eq, tendsto_map'_iff]
  exact tendsto_map.congr fun x => (congrArg (Prod.mk x) (hh _ _)).symm

@[instance_reducible]
private def rightMulAction : MulAction G (TransportCoverSpace hC K hK G) where
  smul g p := (p.1, p.2 * g⁻¹)
  one_smul p := by
    show (p.1, p.2 * 1⁻¹) = p
    simp only [inv_one, mul_one]
    rfl
  mul_smul g g' p := by
    show (p.1, p.2 * (g * g')⁻¹) = (p.1, p.2 * g'⁻¹ * g⁻¹)
    simp [mul_inv_rev, mul_assoc]

attribute [local instance] rightMulAction

end TameRamification

private abbrev InjectiveConfigs (n : ℕ) : Type := {y : ComplexVec n // Function.Injective y}

private lemma is_open_injective (n : ℕ) : IsOpen {y : ComplexVec n | Function.Injective y} := by
  have h : {y : ComplexVec n | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
    ext y
    simp [Function.Injective]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

attribute [local instance] modelTopology rightMulAction

variable {n : ℕ} (hC : LocalTransportCoverExistence) (B : PermutationLiftSystem n) (K : InjectiveConfigs n → InjectiveConfigs n → B.G)
  (hK : HasWeightedTransitions K)

private def quotientCover (j : ℕ) : ConfigurationCover n where
  E := TransportCoverSpace hC K hK (B.G ⧸ B.N j)
  q p := p.1.1
  deg := (B.N j).index
  deg_pos := Nat.pos_of_ne_zero (B.residual.1 j).2.index_ne_zero
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (is_open_injective n) (fun p => p.1.2)
    (model_is_covering_map hC K hK _)
  card y hy := by
    have := (B.residual.1 j).2
    have h : (fun p : TransportCoverSpace hC K hK (B.G ⧸ B.N j) => p.1.1) ⁻¹' {y} =
        range (fun f : B.G ⧸ B.N j => TransportCoverSpace.mk hC K hK ⟨y, hy⟩ f) := by
      ext p
      constructor
      · intro hp
        exact ⟨p.2, Prod.ext (Subtype.ext hp.symm) rfl⟩
      · rintro ⟨f, rfl⟩
        rfl
    have hinj : Function.Injective fun f : B.G ⧸ B.N j => TransportCoverSpace.mk hC K hK ⟨y, hy⟩ f :=
      fun f f' h => congrArg Prod.snd h
    rw [h, hinj.encard_range, ENat.card_eq_coe_natCard]
    rfl

private lemma principal_cover_injective :
    IsPrincipalCoverOn B.G (fun p : TransportCoverSpace hC K hK B.G => p.1.1) {y : ComplexVec n | Function.Injective y} where
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (is_open_injective n) (fun p => p.1.2)
    (model_is_covering_map hC K hK _)
  cont g := continuous_map_fiber hC K hK (fun f => f * g⁻¹) fun k f => mul_assoc k f g⁻¹
  inv _ _ := rfl
  surj x hx := ⟨TransportCoverSpace.mk hC K hK ⟨x, hx⟩ 1, rfl⟩
  trans z z' _ hFstEq3 := by
    have h1 : z'.1 = z.1 := Subtype.ext hFstEq3
    refine ⟨z'.2⁻¹ * z.2, Prod.ext h1.symm ?_, fun g hg => ?_⟩
    · show z.2 * (z'.2⁻¹ * z.2)⁻¹ = z'.2
      group
    · have h2 : z.2 * g⁻¹ = z'.2 := congrArg Prod.snd hg
      rw [← h2]
      group

private def coverSystemOfBoundary (hb : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ b : InjectiveConfigs n × ℝ → B.T, (∀ x, IsSeparatedByAngle S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧
      ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))) : ConfigurationCoverSystem n where
  G := B.G
  E := TransportCoverSpace hC K hK B.G
  q p := p.1.1
  principal := principal_cover_injective hC B K hK
  N := B.N
  residual := B.residual
  F := quotientCover hC B K hK
  r j p := TransportCoverSpace.mk hC K hK p.1 (p.2 : B.G ⧸ B.N j)
  quotient j := by
    refine ⟨continuous_map_fiber hC K hK (QuotientGroup.mk : B.G → B.G ⧸ B.N j) fun _ _ => rfl,
      fun p => ?_, fun _ => rfl, fun g e he => ?_⟩
    · obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective p.2
      exact ⟨TransportCoverSpace.mk hC K hK p.1 f, Prod.ext rfl hf⟩
    · have h : ((e.2 * g⁻¹ : B.G) : B.G ⧸ B.N j) = (e.2 : B.G ⧸ B.N j) := congrArg Prod.snd he
      rw [QuotientGroup.eq] at h
      simpa [mul_assoc] using h
  T := B.T
  t₀ := B.low ∅
  c := B.c
  orderLaws := B.orderLaws
  compose2 := B.compose2
  fix S hS hS' := by
    obtain ⟨b, hloc, hper⟩ := hb S hS hS'
    refine ⟨fun p => p.1.2⁻¹ • b (p.1.1, p.2), fun x _ hsep => ?_, fun g e φ => ?_, fun e φ t => ?_⟩
    · have hMapNhds : map (fun y => TransportCoverSpace.mk hC K hK y (K x.1.1 y • x.1.2)) (𝓝 x.1.1) ×ˢ 𝓝 x.2 =
          map (Prod.map (fun y => TransportCoverSpace.mk hC K hK y (K x.1.1 y • x.1.2)) id) (𝓝 x.1.1 ×ˢ 𝓝 x.2) := by
        rw [← Filter.prod_map_map_eq', Filter.map_id]
      rw [nhds_prod_eq, model_nhds_eq, hMapNhds, eventually_map, ← nhds_prod_eq]
      filter_upwards [hloc (x.1.1, x.2) hsep] with p hp
      show (K x.1.1 p.1 * x.1.2)⁻¹ • b (p.1, p.2) = x.1.2⁻¹ • b (x.1.1, x.2)
      rw [hp, mul_inv_rev, mul_smul, inv_smul_smul]
    · show (e.2 * g⁻¹)⁻¹ • b (e.1, φ) = g • e.2⁻¹ • b (e.1, φ)
      rw [mul_inv_rev, inv_inv, mul_smul]
    · show B.c t (e.2⁻¹ • b (e.1, φ + 2 * Real.pi)) = B.c t (e.2⁻¹ • b (e.1, φ)) + 1
      rw [hper, ← B.equivariant2, B.shiftLaw]

theorem configuration_cover_system_of_inputs : ConfigurationCoverSystemFromInputs := by
  intro hB hC hK d
  obtain ⟨B⟩ := hB d
  obtain ⟨K, hKc, hKSpec⟩ := hK (d + 2) B
  exact ⟨coverSystemOfBoundary hC B K hKc hKSpec⟩

end ArithmeticCore.MilnorWood2.Order
