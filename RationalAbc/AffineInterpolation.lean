import RationalAbc.ExchangeUniformity
import RationalAbc.ProjectiveInterpolation
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Restricting projective interpolation to residues

There are two ways to view a residue as a projective point over the algebraic
closure. One may include it directly as a finite point, or first include it
in the projective line over the prime field and extend scalars. Both routes
give the same nodes. The two extensions of the data may differ away from
the nodes, where their values have no effect on interpolation.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

section Nodes

variable {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M67832 · lines 44–48
def projectiveEmbedding (p : ℕ) [Fact p.Prime] :
    OnePoint (ZMod p) ↪ OnePoint (AlgebraicClosure (ZMod p)) :=
  ⟨OnePoint.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))),
    Option.map_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective⟩

-- Project 11 · P.M46990 · line 31
def affineNode (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) :=
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)

-- Project 11 · P.M78494 · lines 17–19
theorem affineNode_injective : Injective (affineNode (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

-- Project 11 · P.M78494 · lines 21–23
def affineNodes (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) :=
  T.map ⟨affineNode, affineNode_injective⟩

def extendAffine {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X :=
  z (invFun affineNode v)

-- Project 11 · P.M78494 · lines 25–27
@[simp] theorem extendAffine_node {X : Type*} (z : ZMod p → X) (s : ZMod p) :
    extendAffine z (affineNode s) = z s :=
  congrArg z (leftInverse_invFun affineNode_injective s)

-- Project 11 · P.M78494 · lines 29–33
theorem sum_affineNodes {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X)
    (f : OnePoint (AlgebraicClosure (ZMod p)) → X → ℝ) :
    ∑ v ∈ affineNodes T, f v (extendAffine z v) = ∑ t ∈ T, f (affineNode t) (z t) := by
  rw [affineNodes, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (extendAffine_node z t)

end Nodes

namespace ProjectiveInterpolation

variable {p : ℕ} [Fact p.Prime] {X Y : Type}
  [MetricSpace X] [MetricCone X] [HadamardSpace X] [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation (AlgebraicClosure (ZMod p)) X Y)

-- Project 11 · P.M78494 · line 37
def affine (T : Finset (ZMod p)) (z : ZMod p → X) (s : ZMod p) : X :=
  J.interpolate (affineNodes T) (extendAffine z) (affineNode s)

-- Project 11 · P.M78494 · lines 39–42
theorem affine_norm_le (T : Finset (ZMod p)) (z : ZMod p → X) (s : ZMod p) :
    coneNorm (J.affine T z s) ≤ ∑ t ∈ T, coneNorm (z t) :=
  (J.norm_le _ _ _).trans_eq (sum_affineNodes T z fun _ => coneNorm)

-- Project 11 · P.M78494 · lines 44–47
theorem affine_inner_le (T : Finset (ZMod p)) (z : ZMod p → X) (s : ZMod p) (u : X) :
    ∑ t ∈ T, coneInner (z t) u ≤ coneInner (J.affine T z s) u :=
  (sum_affineNodes T z fun _ x => coneInner x u).ge.trans (J.inner_le _ _ _ u)

-- Project 11 · P.M46990 · lines 21–24 · specialize to nodes affineNode ∘ N.
open Classical in
def indexedAffine {k : ℕ} (N : Fin k → ZMod p) (z : Fin k → X) (s : ZMod p) : X :=
  J.interpolate (Finset.univ.image fun i => affineNode (N i))
    (Function.extend (fun i => affineNode (N i)) z 0) (affineNode s)

-- Project 11 · P.M78494 · lines 49–61
theorem indexedAffine_eq {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N)
    (z : ZMod p → X) (s : ZMod p) :
    J.indexedAffine N (fun i => z (N i)) s = J.affine (Finset.univ.map ⟨N, hN⟩) z s := by
  have nodes : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun i => affineNode (N i)) = affineNodes (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [affineNodes]
  rw [indexedAffine, nodes _, affine]
  refine J.interpolate_congr _ _ _ _ fun v hv => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp ht
  exact ((affineNode_injective.comp hN).extend_apply _ _ t).trans (extendAffine_node z _).symm

-- Project 11 · P.M78494 · lines 63–74
theorem affine_disjoint_test {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card)
    (a r q : ZMod p → X) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ) (s : ZMod p) :
    ∑ v ∈ T, (coneNorm (J.affine T' q s) ^ 2 / ξ -
        dist (a v) (ξ⁻¹ • J.affine T' q v) * coneNorm (J.affine T' q s) +
        ∑ t ∈ T', coneInner (q t) (r v)) -
      coneNorm (J.affine T' q s) * (∑ t ∈ T', coneNorm (q t) - coneNorm (J.affine T' q s)) ≤
    coneInner (J.affine T (fun v => a v ⊞₂ r v) s) (J.affine T' q s) := by
  have h := J.disjoint_test (N := affineNodes T) (N' := affineNodes T')
    ((Finset.disjoint_map _).2 hd) (by rwa [affineNodes, Finset.card_map])
    (extendAffine a) (extendAffine r) (extendAffine q) ξ (by rwa [affineNodes, Finset.card_map])
    (affineNode s)
  simp only [affineNodes, Finset.sum_map, Embedding.coeFn_mk, extendAffine_node] at h
  exact h

-- Project 11 · P.M78494 · lines 116–123
/-- Restriction commutes with extension of scalars. The two functions
need agree only at finite nodes. The value of `z` at infinity is ignored. -/
theorem affine_of_projective (T : Finset (ZMod p)) (z : OnePoint (ZMod p) → X) (s : ZMod p) :
    J.interpolate ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (projectiveEmbedding p))
      (fun v => z (invFun (projectiveEmbedding p) v)) (projectiveEmbedding p s) =
    J.affine T (fun t => z t) s := by
  rw [Finset.map_map, affine]
  refine J.interpolate_congr _ _ _ _ fun v hv => ?_
  obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hv
  refine Eq.trans ?_ (extendAffine_node (fun t : ZMod p => z t) t).symm
  rw [Embedding.trans_apply, leftInverse_invFun (projectiveEmbedding p).injective]
  rfl

end ProjectiveInterpolation

end RationalAbcReading.Preliminary.Exchange
