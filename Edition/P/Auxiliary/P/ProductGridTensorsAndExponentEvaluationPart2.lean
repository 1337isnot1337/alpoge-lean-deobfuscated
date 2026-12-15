/- Reading edition
Introduces product index grids and diagonal grid tensors, evaluates their exponential
quantities as products of scaled exponentials, and proves a log-convexity interpolation
bound for matrix-pair configurations.
-/

module

public import P.Auxiliary.D.DeterministicEncodingsAndRepresentationsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit
open Flat (halfSupportIntegral)

variable (F : Flat) {q : ℕ}

abbrev CoordinateIndex (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_tuple_eq_sum {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (CoordinateIndex n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  exact Real.log_prod fun r _ => by exact_mod_cast (hn r).ne'

open Classical in
def tupleCompatibility (n : Fin q → ℕ) (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : Compatibility (CoordinateIndex n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  coordinateInstance := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  w0 := c

variable {n : Fin q → ℕ}

def tupleEncoding (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (ω : CoordinateIndex n) : ∀ l, (tupleCompatibility n p₀ p c).X l :=
  Option.rec ω ω

theorem deterministic_tuple_compatibility (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : IsDeterministic2 (tupleCompatibility n p₀ p c) (tupleEncoding p₀ p c) := by
  refine deterministic_of_one_and_support (fun ω => by simp [tupleCompatibility, tupleEncoding]) fun ω z h => ?_
  simp only [tupleCompatibility] at h
  split_ifs at h with hz
  · funext o
    cases o with
    | none => exact hz.1
    | some i => exact hz.2 i
  · exact absurd rfl h

theorem upper_stack_tuple_compatibility (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (x) : (tupleCompatibility n p₀ p c).UpperStack x = c := by
  simp [Compatibility.UpperStack, tupleCompatibility]

private theorem ex_eq_of_mutual_representation {S : Type} [Fintype S] {μ : S → ℚ} {a b : WeightedTensor} {φ : S → ∀ v, a.X v}
    {ψ : S → ∀ v, b.X v} (ha : HasWeightedRepresentation a μ φ) (hb : HasWeightedRepresentation b μ ψ)
    (hab : ∀ v, DeterminesAt b ψ (a.y v) fun s => φ s v) (hba : ∀ v, DeterminesAt a φ (b.y v) fun s => ψ s v)
    (hw : ∀ s, a.UpperStack (φ s) = b.UpperStack (ψ s)) {G : ℝ} (hG : 0 < G) : a.ex F G = b.ex F G :=
  le_antisymm (by simpa using ha.ex_le hb hab (c := 0) (fun s => by simp [hw]) F hG)
    (by simpa using hb.ex_le ha hba (c := 0) (fun s => by simp [hw]) F hG)

private theorem upperStack_eq_zero {a : WeightedTensor} (hw : ∀ v x, a.wt v x = 0) (h0 : a.w0 = 0) (x) : a.UpperStack x = 0 := by
  simp [WeightedTensor.UpperStack, hw, h0]

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def energy_bound_with_five_level_tower (n : Fin q → ℕ) (y : Fin q → U → EuclideanPlane) : WeightedTensor where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : CoordinateIndex n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  w0 := 0

theorem coordinate_product_representation (y : Fin q → U → EuclideanPlane) :
    HasWeightedRepresentation (energy_bound_with_five_level_tower n y) (fun _ : CoordinateIndex n => 1) fun ω (v : Fin q × U) => ω v.1 :=
  fun _ => rfl

theorem upper_stack_coordinate_product (y : Fin q → U → EuclideanPlane) (x) : (energy_bound_with_five_level_tower n y).UpperStack x = 0 := by
  simp [WeightedTensor.UpperStack, energy_bound_with_five_level_tower]

theorem ex_scale_parameter [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → EuclideanPlane) (G : ℝ) :
    (WeightedTensor.scaleParameter M y).ex F G = Real.exp (halfSupportIntegral y * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have hT : (WeightedTensor.scaleParameter M y).T ≠ 0 := fun h => by
    have := congrFun h fun _ => m
    simp [WeightedTensor.scaleParameter] at this
    exact one_ne_zero this
  rw [WeightedTensor.ex_eq_exp_of_ne_zero F G hT, WeightedTensor.value_diagonal]

theorem ex_coordinate_product_empty (n : Fin 0 → ℕ) (y : Fin 0 → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (energy_bound_with_five_level_tower n y).ex F G = 1 := by
  have hb := (constant_configuration_representation Unit fun _ : Unit => (0 : EuclideanPlane)).reindex3 (Equiv.ofUnique (CoordinateIndex n) Unit)
  rw [ex_eq_of_mutual_representation F (coordinate_product_representation y) hb (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ => (upperStack_eq_zero (fun _ _ => rfl) rfl _).trans (upperStack_eq_zero (fun _ _ => rfl) rfl _).symm) hG,
    ex_scale_parameter]
  simp

theorem ex_coordinate_product_succ [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → EuclideanPlane) {G : ℝ}
    (hG : 0 < G) : (energy_bound_with_five_level_tower n y).ex F G =
      (WeightedTensor.scaleParameter (Fin (n 0)) (y 0)).ex F G * (energy_bound_with_five_level_tower (Fin.tail n) (Fin.tail y)).ex F G := by
  have hb := (constant_configuration_representation (Fin (n 0)) (y 0)).mul (coordinate_product_representation (n := Fin.tail n) (Fin.tail y))
  simp only [mul_one] at hb
  have ha := (coordinate_product_representation (n := n) y).reindex3 (Fin.consEquiv fun r => Fin (n r))
  rw [← WeightedTensor.ex_mul, ex_eq_of_mutual_representation F ha hb ?_ ?_ (fun _ => (upperStack_eq_zero (fun _ _ => rfl) rfl _).trans
    (upperStack_eq_zero (by rintro (v | v) x <;> rfl) (by simp [WeightedTensor.mul, WeightedTensor.scaleParameter, energy_bound_with_five_level_tower]) _).symm) hG]
  · rintro ⟨r, u⟩
    cases r using Fin.cases with
    | zero => exact fun s s' hs => hs (.inl u) rfl
    | succ r => exact fun s s' hs => hs (.inr (r, u)) rfl
  · rintro (u | ⟨r, u⟩) s s' hs
    · exact hs (0, u) rfl
    · exact hs (r.succ, u) rfl

theorem ex_coordinate_product [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (energy_bound_with_five_level_tower n y).ex F G = Real.exp ((∑ r, halfSupportIntegral (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [ex_coordinate_product_empty F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [ex_coordinate_product_succ F n y hG, ex_scale_parameter, ih (n := Fin.tail n) (fun r => hn r.succ),
      Fin.sum_univ_succ, add_div, Real.exp_add, Fintype.card_fin]
    rfl
end units

theorem ex_pair_tuple_compatibility (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : EuclideanPlane) (p p' : Fin q → EuclideanPlane) (c c' : ℝ)
    {G : ℝ} (hG : 0 < G) :
    (pair2 s (tupleCompatibility n p₀' p' c') (tupleCompatibility n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (halfSupportIntegral ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  have ha := pair_representation s (deterministic_tuple_compatibility (n := n) p₀' p' c') (deterministic_tuple_compatibility p₀ p c)
  have hb := (coordinate_product_representation (n := n) fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]).up
    (c' + c - s * Real.log (Fintype.card (CoordinateIndex n)))
  rw [ex_eq_of_mutual_representation F ha hb ?_ ?_ ?_ hG, WeightedTensor.ex_up, ex_coordinate_product F hn _ hG, log_card_tuple_eq_sum hn,
    ← Real.exp_add, ← add_div]
  · congr 2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · rintro ((_ | r) | (_ | r)) ω ω' hs
    · exact funext fun r => hs (r, 2) rfl
    · exact hs (r, 3) rfl
    · exact funext fun r => hs (r, 0) rfl
    · exact hs (r, 1) rfl
  · rintro ⟨r, j⟩ ω ω' hs
    fin_cases j
    · exact congrFun (hs (.inr none) rfl) r
    · exact hs (.inr (some r)) rfl
    · exact congrFun (hs (.inl none) rfl) r
    · exact hs (.inl (some r)) rfl
  · intro ω
    rw [upper_stack_pair_encoding, upper_stack_tuple_compatibility, upper_stack_tuple_compatibility]
    simp [WeightedTensor.UpperStack, WeightedTensor.up, energy_bound_with_five_level_tower]

theorem ex_matrix_pair_log_convex {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ)
    (p₀ : EuclideanPlane) (p p' : ι → Fin q → EuclideanPlane) (c c' : ι → ℝ) (t t' : κ → Fin q → EuclideanPlane) (d d' : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (matrixPair s (fun k => tupleCompatibility n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => tupleCompatibility n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (matrixPair s (fun k => tupleCompatibility n p₀ (t k) (d k)) (fun i => tupleCompatibility n p₀ (p i) (c i)) m).ex F G
          ^ (1 - θ) *
        (matrixPair s (fun k => tupleCompatibility n p₀ (t' k) (d' k)) (fun i => tupleCompatibility n p₀ (p' i) (c' i)) m).ex F G
          ^ θ := by
  let P := matrixPair s (fun k => tupleCompatibility n p₀ (t k) (d k)) (fun i => tupleCompatibility n p₀ (p i) (c i)) m
  let P' := matrixPair s (fun k => tupleCompatibility n p₀ (t' k) (d' k)) (fun i => tupleCompatibility n p₀ (p' i) (c' i)) m
  convert WeightedTensor.ex_log_convex F P P.y P'.y P.wt P'.wt P.w0 P'.w0 hθ hG using 3
  · simp only [P, P', matrixPair, contract2, WeightedTensor.up, WeightedTensor.withGeometry]
    congr 1
    · funext v
      erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Compatibility.matrixBlock, tupleCompatibility, Option.elim_none, Option.elim_some,
          Pi.add_apply, Pi.smul_apply] <;> module
    · funext v x
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;> first
        | rfl | cases x <;> exact (by ring : (0 : ℝ) = (1 - θ) * 0 + θ * 0)
    · simp [Compatibility.matrixBlock]
      ring
  · rfl
  · rfl

end AuxiliaryTheory.PlanarValuation.GaussianLimit
