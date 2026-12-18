/- Reading edition
For infinite perfect char 2 K, odd q ≥ 3, and jointly uniform U, V mod q, bounds the
triple norm squared for U, U + V, V by 9l² log(q)/2 via a four-vertex inequality.
-/

module

public import P.Auxiliary.T.TripleFiltrationIdentities
public import P.PrimeCoordinates.P.PartitionElementsAndEntropy

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.TripleFiltration
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem component2_eq_smul_partition {Γ : Type} (Z : SampleDomain → Γ) : scaledRvFiltration W l Z = l • partitionValue W Z := rfl

omit [Field K] in
theorem nondegenerate_surjective_add_map {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : SampleDomain → Γ} (h : Uniform2 E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (hfSurj : Function.Surjective f) : Uniform2 fun ω => f (E ω) :=
  h.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.mk' f add) hfSurj)

section UniformPairModQ
variable {U V : SampleDomain → ZMod q}

theorem norm_component2_sq (h : Uniform2 U) : MetricCone.norm2 (scaledRvFiltration W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [norm_sq_rvFiltration W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem nondegenerate_pair_add_left (h : Uniform2 (pair2 U V)) : Uniform2 (U + V) :=
  nondegenerate_surjective_add_map h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem component2_box_eq_pair (h : Uniform2 (pair2 U V)) : scaledRvFiltration W l U ⊞₂ scaledRvFiltration W l V = scaledRvFiltration W l (pair2 U V) := by
  rw [component2_eq_smul_partition, component2_eq_smul_partition, component2_eq_smul_partition, (partitionElement_pair_of_indep (uniform_pair_iff.1 h).2.2).1, smul_box]

theorem component2_sub_box_add_eq (ho : Odd q) (h : Uniform2 (pair2 U V)) :
    scaledRvFiltration W l (U - V) ⊞₂ scaledRvFiltration W l (U + V) = scaledRvFiltration W l U ⊞₂ scaledRvFiltration W l V := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have hUniformSubAdd : Uniform2 (pair2 (U - V) (U + V)) := nondegenerate_surjective_add_map h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [component2_box_eq_pair W l hUniformSubAdd, component2_box_eq_pair W l h, component2_eq_smul_partition, component2_eq_smul_partition]
  exact congrArg _ (partitionElement_eq_of_refines (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem triple_norm_eq_of_nondegenerate {U' V' : SampleDomain → ZMod q} (h : Uniform2 (pair2 U V)) (h' : Uniform2 (pair2 U' V')) :
    MetricCone.norm2 (tripleFiberLimit p (scaledRvFiltration W l U') (scaledRvFiltration W l (U' + V')) (scaledRvFiltration W l V')) =
      MetricCone.norm2 (tripleFiberLimit p (scaledRvFiltration W l U) (scaledRvFiltration W l (U + V)) (scaledRvFiltration W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : rename2 g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : rename2 g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := uniform_pair_iff.1 h
  rw [← smul_rvFiltration W g l hU.1, ← smul_rvFiltration W g l hV.1, show rename2 g U + rename2 g V = rename2 g (U + V) from rfl,
    ← smul_rvFiltration W g l (nondegenerate_pair_add_left h).1, ← smul_triple_eq, MetricCone.norm2, MetricCone.norm2, ← _root_.dist_smul g (tripleFiberLimit p _ _ _), action_zero]
end UniformPairModQ

section CoordinateComponents
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem partition_coord_eq_agree_on (a : ℕ) : partitionValue W (coord2 q a) = W.F (PartitionPath.F (agreeOn {digitIndex q a})) :=
  congrArg (fun Y => W.F (PartitionPath.F Y)) (singleton_copySupport_is_coord hq a)

theorem component2_coord_isOpposite (a : ℕ) : Filtration2.IsOpposite (scaledRvFiltration W l (coord2 q a)) (l • indexElement W {digitIndex q a}) := by
  rw [component2_eq_smul_partition, partition_coord_eq_agree_on hq]
  exact (W.embed_negPair _).smul l

theorem component2_coord_cancelsOnSteps {a b : ℕ} (h : a ≠ b) :
    Filtration2.CancelsOnSteps (scaledRvFiltration W l (coord2 q a)) (l • indexElement W {digitIndex q a}) (scaledRvFiltration W l (coord2 q b)) := by
  have hd : Disjoint ({digitIndex q a} : Finset CoordSlot) {digitIndex q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have hPartitionPath := W.embed_add_relation PartitionPath.supported_zero (PartitionPath.supported_F (Y := agreeOn {digitIndex q b}) le_rfl) hd
  rw [PartitionPath.add_comm', PartitionPath.add_zero2] at hPartitionPath
  rw [component2_eq_smul_partition, component2_eq_smul_partition, partition_coord_eq_agree_on hq, partition_coord_eq_agree_on hq]
  exact (W.embed_negPair _).compatible_smul_pair ((W.embed_negPair _).compatible_smul hPartitionPath l) l
end CoordinateComponents

def tripleForm (X Y Z : SampleDomain → ZMod q) : Fin 4 → Fin 4 → SampleDomain → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem triple_form_symm (X Y Z : SampleDomain → ZMod q) (i j : Fin 4) : tripleForm X Y Z i j = tripleForm X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem triple_norm_sq_le_nine_halves (hq : 2 ≤ q) (ho : Odd q) {U V : SampleDomain → ZMod q} (h : Uniform2 (pair2 U V)) :
    MetricCone.norm2 (tripleFiberLimit 2 (scaledRvFiltration W l U) (scaledRvFiltration W l (U + V)) (scaledRvFiltration W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have hUniformCoords : Uniform2 fun ω (α : Fin 3) => coord2 q α ω := uniform_coord_family hq Fin.valEmbedding
  set X := coord2 q 0
  set Y := coord2 q 1
  set Z := coord2 q 2
  have p₀ : Uniform2 (pair2 (X - Z) (Y - X)) := nondegenerate_surjective_add_map hUniformCoords (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : Uniform2 (pair2 (X - Z) (Y + Z)) := nondegenerate_surjective_add_map hUniformCoords (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : Uniform2 (pair2 (Y - Z) (X + Z)) := nondegenerate_surjective_add_map hUniformCoords (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : Uniform2 (pair2 (Y - X) (X + Z)) := nondegenerate_surjective_add_map hUniformCoords (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have hNondegXZ : Uniform2 (pair2 X Z) := nondegenerate_surjective_add_map hUniformCoords (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have hNondegYZ : Uniform2 (pair2 Y Z) := nondegenerate_surjective_add_map hUniformCoords (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have hNondegYX : Uniform2 (pair2 Y X) := nondegenerate_surjective_add_map hUniformCoords (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := triple_norm_eq_of_nondegenerate W l 2 h p₀
  have t₁ := triple_norm_eq_of_nondegenerate W l 2 h p₁
  have t₂ := triple_norm_eq_of_nondegenerate W l 2 h p₂
  have t₃ := triple_norm_eq_of_nondegenerate W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : SampleDomain → ZMod q}, Uniform2 (pair2 A B) → MetricCone.norm2 (scaledRvFiltration W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => norm_component2_sq W l (uniform_pair_iff.1 h).1
  have snd : ∀ {A B : SampleDomain → ZMod q}, Uniform2 (pair2 A B) → MetricCone.norm2 (scaledRvFiltration W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => norm_component2_sq W l (uniform_pair_iff.1 h).2.1
  have hPairingZero : ∀ {A B : SampleDomain → ZMod q}, Uniform2 (pair2 A B) → MetricCone.pairing2 (scaledRvFiltration W l A) (scaledRvFiltration W l B) = 0 := fun h => by
    rw [component2_eq_smul_partition, component2_eq_smul_partition, inner_smul_smul, (partitionElement_pair_of_indep (uniform_pair_iff.1 h).2.2).2, mul_zero]
  have h₀ := norm_triple_pair_sums_sq 2 (component2_coord_isOpposite (W := W) l hq 0) (component2_coord_isOpposite l hq 1) (component2_coord_isOpposite l hq 2)
    (component2_coord_cancelsOnSteps l hq (by decide)) (component2_coord_cancelsOnSteps l hq (by decide)) (component2_coord_cancelsOnSteps l hq (by decide))
    ((MetricCone.inner_comm _ _).trans (hPairingZero hNondegYX)) ((MetricCone.inner_comm _ _).trans (hPairingZero hNondegXZ))
    ((MetricCone.inner_comm _ _).trans (hPairingZero hNondegYZ))
  have count := four_vertex_triple_norm_inequality W.mass (fun i j => scaledRvFiltration W l (tripleForm X Y Z i j)) fun i j => by rw [triple_form_symm]
  simp only [tripleForm, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, component2_sub_box_add_eq W l ho hNondegXZ, component2_sub_box_add_eq W l ho hNondegYZ, component2_sub_box_add_eq W l ho hNondegYX,
    box_comm (scaledRvFiltration W l Y) (scaledRvFiltration W l X), h₀, normOf_box_sq, normOf_box_sq, normOf_box_sq, hPairingZero hNondegXZ, hPairingZero hNondegYZ,
    MetricCone.inner_comm, hPairingZero hNondegYX, fst hNondegXZ, fst hNondegYZ, snd hNondegXZ, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    norm_component2_sq W l (nondegenerate_pair_add_left hNondegYX)] at count
  linarith

end AuxiliaryTheory.GrowthScaleModels.TripleFiltration
