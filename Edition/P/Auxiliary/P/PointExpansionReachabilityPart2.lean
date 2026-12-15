/- Reading edition
Defines when a weighted tensor is a rational combination of point indicators, and proves
two expansions with compatible fibres and weights give a reachability relation, with
instances for colour tensors and matrix pairs.
-/

module

public import P.Auxiliary.M.MatrixPairEvaluationLawsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Interp

variable {P : Type} [Fintype P]

def HasPointExpansion2 (a : WeightedTensor) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, ratIndicator (x = n p) * c p

theorem HasPointExpansion2.commutant_bound_of_pow_sub {a b : WeightedTensor} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ}
    (ha : HasPointExpansion2 a n c) (hb : HasPointExpansion2 b n' c)
    (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.UpperStack (n p) ≤ b.UpperStack (n' p)) : a.Reaches b := by
  unfold HasPointExpansion2 at ha hb
  let R : a.V → (∀ v, a.X v) → (∀ v, b.X v) → Prop := fun v x x' =>
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have key : ∀ x p, (∀ v, R v x (n' p)) ↔ x = n p := fun x p =>
    ⟨fun hx => funext fun v => by
      obtain ⟨q, hq, hq'⟩ := hx v
      exact hq.trans (h v q p fun v' hv' => (hq' v' hv').symm),
     fun hx v => ⟨p, by rw [hx], fun _ _ => rfl⟩⟩
  refine Relation.ReflTransGen.single (WeightedTensor.forward_step_of_local_kernel
    (indicator_mem_of_local_forall a.y R (fun v x₁ x₂ x₁' x₂' hx hx' => propext (exists_congr fun p =>
      and_congr (by rw [hx v rfl]) (forall₂_congr fun v' hv' => by rw [hx' v' hv'])))
      (P := fun x x' => ∀ v, R v x x') fun _ _ => Iff.rfl) (fun x => ?_) fun x x' hT hK => ?_)
  · simp_rw [ha x, hb, mul_sum, mul_left_comm (ratIndicator (∀ v, R v x _))]
    rw [sum_comm]
    simp_rw [sum_indicator_eq_mul2, key]
  · rw [hb] at hT
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hT
    obtain rfl : x' = n' p := rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    obtain rfl := (key x p).1 (rat_indicator_ne_zero_iff.1 hK)
    exact hw p

theorem HasPointExpansion2.diagonalColorTensor {a : WeightedTensor} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : HasPointExpansion2 a n c) {M Q : Type}
    [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → EuclideanPlane) :
    HasPointExpansion2 (a.diagonalColorTensor v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := by
  intro z
  dsimp only [WeightedTensor.diagonalColorTensor]
  rw [ite_eq_rat_indicator_mul]
  refine (congrArg (ratIndicator _ * ·) (ha _)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← rat_indicator_and]
  exact congrArg (fun S => ratIndicator S * c p) (propext ⟨fun ⟨hq, hz⟩ => funext fun t =>
    t.rec (congrFun hz) fun k => (hq k).trans (congrArg r (congrFun hz v₀)),
    by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩)

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem matrix_block_eq_point_indicator {a : ι → Compatibility A} {ψ : ∀ i, A → ∀ l, (a i).X l}
    (h : ∀ i ω x, (a i).T ω x = ratIndicator (x = ψ i ω)) (α : ι × A) (z) :
    (Compatibility.matrixBlock a).T α z = ratIndicator (z = Compatibility.copyIndex a α.1 (ψ α.1 α.2)) := by
  simp only [Compatibility.matrix_block_tensor_expansion, h, mul_comm (ratIndicator (z = _)), sum_indicator_eq_mul2]

theorem matrix_tensor_has_point_expansion (s : ℝ) {b : κ → Compatibility A} {a : ι → Compatibility A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = ratIndicator (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = ratIndicator (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    HasPointExpansion2 (matrixPair s b a m)
      (fun p : κ × ι × A =>
        Sum.rec (Compatibility.copyIndex b p.1 (φ p.1 p.2.2)) (Compatibility.copyIndex a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := by
  classical
  intro x
  have hx : ∀ (E : ∀ l, (Compatibility.matrixBlock b).X l) (F : ∀ l, (Compatibility.matrixBlock a).X l),
      ratIndicator (x = Sum.rec E F) = ratIndicator ((fun l => x (Sum.inl l)) = E) *
        ratIndicator ((fun l => x (Sum.inr l)) = F) := fun E F => by
    rw [← rat_indicator_and]
    exact congrArg ratIndicator (propext ⟨by rintro rfl; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ => funext fun t => t.rec (congrFun h1) (congrFun h2)⟩)
  simp_rw [hx]
  simp only [matrixPair, WeightedTensor.up, contract2, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (congrArg₂ (fun u v => m k i * u * v) (matrix_block_eq_point_indicator hb (k, ω) fun l => x (Sum.inl l))
      (matrix_block_eq_point_indicator ha (i, ω) fun l => x (Sum.inr l))).trans (by ring)

end AuxiliaryTheory.PlanarValuation.Interp
