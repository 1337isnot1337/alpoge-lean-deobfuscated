/- Reading edition
Proves shifted steps equal scaled partition elements, preserves nondegeneracy under
surjective additive maps, and computes norms, orthogonality and three-point degree bounds
for shifted steps of coordinates.
-/

module

public import P.AuxiliaryBounds.T.ThreePointDegreeBlockSum
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
export _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm (four_vertex_triple_norm_inequality)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.TripleFiltration
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem shiftedStep_eq_smul {Γ : Type} (Z : SampleDomain → Γ) : component2 W l Z = l • partitionValue W Z := rfl
omit [Field K] in
theorem nondegenerate_map_surjective {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]
    {E : SampleDomain → Γ} (h : Uniform2 E) (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b)
    (jet_block_map_eq_top : Function.Surjective f) : Uniform2 fun ω => f (E ω) :=
  h.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.mk' f add) jet_block_map_eq_top)
section AdmissiblePathPair
variable {U V : SampleDomain → ZMod q}

theorem norm_sq_shiftedStep_uniform (h : Uniform2 U) : MetricCone.norm2 (component2 W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [norm_sq_shiftedStep W l h.1, h.H, ZMod.card]
omit [Field K] in
theorem nondegenerate_add (h : Uniform2 (pair2 U V)) : Uniform2 (U + V) :=
  nondegenerate_map_surjective h (fun x => x.1 + x.2) (fun a b => add_add_add_comm a.1 b.1 a.2 b.2)
    fun c => ⟨(c, 0), add_zero c⟩
theorem box_shiftedStep_pair (h : Uniform2 (pair2 U V)) : component2 W l U ⊞₂ component2 W l V = component2 W l (pair2 U V) := by
  rw [shiftedStep_eq_smul, shiftedStep_eq_smul, shiftedStep_eq_smul, (partitionElement_pair_of_indep (nondegenerate_pair_iff.1 h).2.2).1, smul_box]
theorem box_sub_add_shiftedStep (ho : Odd q) (h : Uniform2 (pair2 U V)) :
    component2 W l (U - V) ⊞₂ component2 W l (U + V) = component2 W l U ⊞₂ component2 W l V := by
  have two : IsUnit (2 : ZMod q) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 q).2 ho.coprime_two_left
  have inj : Function.Injective fun x : ZMod q × ZMod q => (x.1 - x.2, x.1 + x.2) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (two.mul_left_cancel (by linear_combination e.1 + e.2))
      (two.mul_left_cancel (by linear_combination e.2 - e.1))
  have h' : Uniform2 (pair2 (U - V) (U + V)) := nondegenerate_map_surjective h _ (fun _ _ => by ext <;> simp <;> abel)
    (Finite.injective_iff_surjective.1 inj)
  rw [box_shiftedStep_pair W l h, box_shiftedStep_pair W l h', component2, component2]
  congr 3
  exact Setoid.ext fun x y => inj.eq_iff (a := pair2 U V x) (b := pair2 U V y)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem norm_blockSum_shiftedStep_invariant {U' V' : SampleDomain → ZMod q} (h : Uniform2 (pair2 U V)) (h' : Uniform2 (pair2 U' V')) :
    MetricCone.norm2 (degree_blockSum_ge p (component2 W l U') (component2 W l (U' + V')) (component2 W l V')) =
      MetricCone.norm2 (degree_blockSum_ge p (component2 W l U) (component2 W l (U + V)) (component2 W l V)) := by
  obtain ⟨g, rfl, rfl⟩ :=
    Locality.conj_pair h.1 h'.1 (Locality.same_law_of_nondegenerate h h')
  rw [show rename2 g U + rename2 g V = rename2 g (U + V) from rfl, ← smul_rvFiltration W g l (nondegenerate_add h).1,
    ← smul_rvFiltration W g l (Locality.nondegenerate_fst_of_pair h).1,
    ← smul_rvFiltration W g l (Locality.nondegenerate_snd_of_pair h).1, ← smul_blockSum2, MetricCone.norm2, MetricCone.norm2]
  exact (congrArg (dist _) (action_zero g).symm).trans (dist_smul g _ 0)
end AdmissiblePathPair

section EncodesPermutation
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem partitionElement_coord (a : ℕ) : partitionValue W (coord2 q a) = W.F (PartitionPath.F (agreeOn {digitIndex q a})) := by
  rw [partitionValue, Locality.copySupport_is_iff_ker_eq_agreeOn.1 (singleton_copySupport_is_coord hq a)]
theorem isOpposite_shiftedStep_coord (a : ℕ) : Filtration2.IsOpposite (component2 W l (coord2 q a)) (l • indexElement W {digitIndex q a}) := by
  rw [shiftedStep_eq_smul, partitionElement_coord hq]
  exact (W.embed_negPair _).smul l
private theorem gram_shiftedStep_coord_ne {a b : ℕ} (h : a ≠ b) :
    MetricCone.pairing2 (component2 W l (coord2 q a)) (component2 W l (coord2 q b)) = 0 := by
  rw [shiftedStep_eq_smul, shiftedStep_eq_smul, partitionElement_coord hq, partitionElement_coord hq, inner_smul_smul, W.inner_embed_of_disjoint (PartitionPath.supported_F le_rfl)
    (PartitionPath.supported_F le_rfl) (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)), mul_zero]
theorem cancelsOnSteps_shiftedStep_coord {a b : ℕ} (h : a ≠ b) :
    Filtration2.CancelsOnSteps (component2 W l (coord2 q a)) (l • indexElement W {digitIndex q a}) (component2 W l (coord2 q b)) := by
  rw [(isOpposite_shiftedStep_coord l hq a).compatible_iff_inner_add_eq_zero, gram_shiftedStep_coord_ne l hq h.symm, shiftedStep_eq_smul, partitionElement_coord hq, inner_smul_smul, indexElement,
    W.inner_embed_of_disjoint (PartitionPath.supported_F le_rfl) (PartitionPath.supported_negative_step le_top)
      (Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e).symm), mul_zero, zero_add]
end EncodesPermutation

def tripleForm (X Y Z : SampleDomain → ZMod q) : Fin 4 → Fin 4 → SampleDomain → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z],
    ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem tripleForm_symm (X Y Z : SampleDomain → ZMod q) (i j : Fin 4) : tripleForm X Y Z i j = tripleForm X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem norm_sq_blockSum_le (hq : 2 ≤ q) (ho : Odd q) {U V : SampleDomain → ZMod q} (h : Uniform2 (pair2 U V)) :
    MetricCone.norm2 (degree_blockSum_ge 2 (component2 W l U) (component2 W l (U + V)) (component2 W l V)) ^ 2 ≤
      9 / 2 * (l ^ 2 * Real.log q) := by
  have hT : Uniform2 fun ω (α : Fin 3) => ![coord2 q 0, coord2 q 1, coord2 q 2] α ω := by
    convert nondegenerate_coord_family hq (Fin.valEmbedding (n := 3)) using 1
    funext ω α
    fin_cases α <;> rfl
  have R := norm_sq_blockSum_pairwise 2 (isOpposite_shiftedStep_coord (W := W) l hq 0) (isOpposite_shiftedStep_coord l hq 1) (isOpposite_shiftedStep_coord l hq 2)
    (cancelsOnSteps_shiftedStep_coord l hq (by decide : 1 ≠ 0)) (cancelsOnSteps_shiftedStep_coord l hq (by decide : 2 ≠ 0))
    (cancelsOnSteps_shiftedStep_coord l hq (by decide : 2 ≠ 1)) (gram_shiftedStep_coord_ne l hq (by decide : 0 ≠ 1))
    (gram_shiftedStep_coord_ne l hq (by decide : 2 ≠ 0)) (gram_shiftedStep_coord_ne l hq (by decide : 2 ≠ 1))
  have hZeroOne := gram_shiftedStep_coord_ne (W := W) l hq (by decide : 0 ≠ 1)
  have hZeroTwo := gram_shiftedStep_coord_ne (W := W) l hq (by decide : 0 ≠ 2)
  have i₁₂ := gram_shiftedStep_coord_ne (W := W) l hq (by decide : 1 ≠ 2)
  generalize coord2 q 0 = X at *
  generalize coord2 q 1 = Y at *
  generalize coord2 q 2 = Z at *
  have P₀ : Uniform2 (pair2 (X - Z) (Y - X)) := nondegenerate_map_surjective hT (fun v => (v 0 - v 2, v 1 - v 0))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.2, -c.1], by ext <;> simp⟩
  have P₁ : Uniform2 (pair2 (X - Z) (Y + Z)) := nondegenerate_map_surjective hT (fun v => (v 0 - v 2, v 1 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.1, c.2, 0], by ext <;> simp⟩
  have P₂ : Uniform2 (pair2 (Y - Z) (X + Z)) := nondegenerate_map_surjective hT (fun v => (v 1 - v 2, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![c.2, c.1, 0], by ext <;> simp⟩
  have P₃ : Uniform2 (pair2 (Y - X) (X + Z)) := nondegenerate_map_surjective hT (fun v => (v 1 - v 0, v 0 + v 2))
    (fun _ _ => by ext <;> simp <;> abel) fun c => ⟨![0, c.1, c.2], by ext <;> simp⟩
  have A : Uniform2 (pair2 X Z) := nondegenerate_map_surjective hT (fun v => (v 0, v 2)) (fun _ _ => rfl)
    fun c => ⟨![c.1, 0, c.2], rfl⟩
  have B : Uniform2 (pair2 Y Z) := nondegenerate_map_surjective hT (fun v => (v 1, v 2)) (fun _ _ => rfl)
    fun c => ⟨![0, c.1, c.2], rfl⟩
  have C : Uniform2 (pair2 Y X) := nondegenerate_map_surjective hT (fun v => (v 1, v 0)) (fun _ _ => rfl)
    fun c => ⟨![c.2, c.1, 0], rfl⟩
  have e₀ := norm_blockSum_shiftedStep_invariant W l 2 h P₀
  have e₁ := norm_blockSum_shiftedStep_invariant W l 2 h P₁
  have e₂ := norm_blockSum_shiftedStep_invariant W l 2 h P₂
  have e₃ := norm_blockSum_shiftedStep_invariant W l 2 h P₃
  rw [show X - Z + (Y - X) = Y - Z by abel] at e₀
  rw [show X - Z + (Y + Z) = Y + X by abel] at e₁
  rw [show Y - Z + (X + Z) = Y + X by abel] at e₂
  rw [show Y - X + (X + Z) = Y + Z by abel] at e₃
  have c := four_vertex_triple_norm_inequality W.mass (fun i j => component2 W l (tripleForm X Y Z i j))
    fun i j => congrArg (component2 W l) (tripleForm_symm X Y Z i j)
  simp only [tripleForm, Matrix.cons_val] at c
  rw [box_sub_add_shiftedStep W l ho A, box_sub_add_shiftedStep W l ho B, box_sub_add_shiftedStep W l ho C,
    box_comm (component2 W l Y) (component2 W l X), R, e₀, e₁, e₂, e₃] at c
  have n := fun {E : SampleDomain → ZMod q} (hE : Uniform2 E) => norm_sq_shiftedStep_uniform W l hE
  linarith [normOf_box_sq (component2 W l X) (component2 W l Z), normOf_box_sq (component2 W l Y) (component2 W l Z),
    normOf_box_sq (component2 W l X) (component2 W l Y), n (Locality.nondegenerate_fst_of_pair A),
    n (Locality.nondegenerate_snd_of_pair A), n (Locality.nondegenerate_fst_of_pair B),
    n (Locality.nondegenerate_fst_of_pair P₀), n (Locality.nondegenerate_snd_of_pair P₀),
    n (Locality.nondegenerate_snd_of_pair P₁), n (Locality.nondegenerate_fst_of_pair P₂),
    n (Locality.nondegenerate_snd_of_pair P₂), n (nondegenerate_add C)]
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.TripleFiltration
