/- Reading edition
Proves the form-degree bound reduction, using that a Witt coordinate of zero loss weight
must be the level-zero lift of a weight-zero cone variable.
-/

module
public import P.AbelianHeights.C.ConeFormStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem eq_lift_of_loss_weight_zero {𝒞 : Cone} {p : ℕ} (hp : 0 < p)
    {v : CoordIndex 𝒞.depth} (hWitness : 𝒞.lossWeight v.1.1 * p ^ v.1.2 = 0) :
    ∃ y, 𝒞.wt y = 0 ∧ v = zeroCoord3 𝒞 (.inr y) := by
  rcases depthIndex_cases v with ⟨l | y, rfl⟩ | ⟨m, rfl⟩
  · simp [zeroCoord3, Cone.lossWeight] at hWitness
  · exact ⟨y, by simpa [zeroCoord3, Cone.lossWeight] using hWitness, rfl⟩
  · simp [thetaFirstCoord, Cone.lossWeight, hp.ne'] at hWitness

theorem form_degree_reduction_proof : formDegreeBoundReduction := by
  classical
  intro hAssump hCond 𝒞 c ⟨q, hq, hc⟩ p _ k D _ x g w P hx hP
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let depthPoly : CoordIndex 𝒞.depth → Polynomial ℤ :=
    fun v => Sum.elim (fun _ => 1) (fun y => (q y).map constantCoeff) v.1.1
  let s := (Finset.univ.filter (𝒞.wt · = 0)).image fun y => zeroCoord3 𝒞 (.inr y)
  have hs : ∀ v : CoordIndex 𝒞.depth, 𝒞.lossWeight v.1.1 * p ^ v.1.2 = 0 →
      v ∈ s ∧ (depthPoly v).Monic ∧ v.1.2 = 0 := by
    intro v hWitness
    obtain ⟨y, hy, rfl⟩ := eq_lift_of_loss_weight_zero hp hWitness
    exact ⟨Finset.mem_image_of_mem _ (by simpa using hy), (hq y hy).1.map _, rfl⟩
  choose P' hhom hIndexWeightEq hEquiv7 hValEq14 using fun f =>
    hAssump _ k _ (fun v => v.1.2) depthPoly s hs w (P f) (hP.homogeneous f)
  have hsum : ∑ v ∈ s, (depthPoly v).natDegree ≤ c := by
    simp only [s]
    rw [Finset.sum_image fun _ _ _ _ h => Sum.inr_injective (zero_coord_injective2 𝒞 h)]
    exact (Finset.sum_le_sum fun y _ => Polynomial.natDegree_map_le).trans hc
  have hWittAlg : ∀ (S : Type) [CommRing S] [Algebra k S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S),
      (∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0) →
        ∀ f, ev k _ y (P' f) = ev k _ y (P f) := by
    intro S _ _ y hy f
    rw [ev]
    refine hValEq14 f S _ fun v hWitness => ?_
    obtain ⟨z, hz, rfl⟩ := eq_lift_of_loss_weight_zero hp hWitness
    exact hCond 𝒞 z (q z) hz (hq z hz).2 S _ hy
  have hWittSpec : ∀ (S : Type) [CommRing S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsPoint2 y →
      ∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0 :=
    fun _ _ _ hy G hG => aeval_coeff_zero_eq_zero (hy.1 G hG)
  refine ⟨P', ⟨hhom, fun f => (hEquiv7 f).trans (hP.weightedDeg_le f), fun j => ?_, ?_, ?_⟩,
    fun f => (hIndexWeightEq f).trans (Nat.add_le_add_left hsum w)⟩
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rwa [hWittAlg k (x j) (hWittSpec k _ (hx j))]⟩
  · intro S _ _ y hy f f'
    rw [hWittAlg S y (hWittSpec S y hy), hWittAlg S y (hWittSpec S y hy)]
    exact hP.cross S y hy f f'
  · intro S _ _ y hy f t ht
    rw [hWittAlg S _ (by simpa only [coeff_zero_pow_mul_of_coeff_zero_eq_one ht] using hWittSpec S y hy), hWittAlg S y (hWittSpec S y hy)]
    exact hP.scale S y hy f t ht

end ArithmeticCore.AbelianHeights2.WittVectors2
