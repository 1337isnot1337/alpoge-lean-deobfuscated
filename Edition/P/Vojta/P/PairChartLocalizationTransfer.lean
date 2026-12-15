/- Reading edition
Transports prime ideals and localization membership between chart algebras with equal
underlying sets to reduce the pair chart statement to the supplied chart hypotheses.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open SmoothProjModel

private def ringEquivOfCarrierEq {K F G : Type} [Field K] [Field F] [Field G] [Algebra F K] [Algebra G K]
    (A : Subalgebra F K) (S : Subalgebra G K) (h : (A : Set K) = S) : A ≃+* S where
  toFun a := ⟨a, by rw [← SetLike.mem_coe, ← h]; exact a.2⟩
  invFun s := ⟨s, by rw [← SetLike.mem_coe, h]; exact s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem exists_prime_localRing_eq_of_carrier_eq {K F G : Type} [Field K] [Field F] [Field G]
    [Algebra F K] [Algebra G K] (A : Subalgebra F K) (S : Subalgebra G K)
    (h : (A : Set K) = S) (q : PrimeSpectrum A) :
    ∃ q' : PrimeSpectrum S, ∀ y : K,
      (∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A) ↔
        (∃ s : S, s ∉ q'.asIdeal ∧ (s : K) * y ∈ S) := by
  let e := ringEquivOfCarrierEq A S h
  refine ⟨⟨q.asIdeal.comap e.symm, Ideal.comap_isPrime _ _⟩, fun y => ?_⟩
  have hm : ∀ z : K, z ∈ A ↔ z ∈ S := fun z => by
    rw [← SetLike.mem_coe, h, SetLike.mem_coe]
  constructor
  · rintro ⟨s, hs, hy⟩
    exact ⟨e s, by simpa [Ideal.mem_comap] using hs, (hm _).1 hy⟩
  · rintro ⟨s, hs, hy⟩
    exact ⟨e.symm s, by simpa [Ideal.mem_comap] using hs, (hm _).2 hy⟩

theorem pair_chart_reduction : PairChartReduction := by
  intro hAlg8 hCover3 k _ _ V D d j q
  obtain ⟨q', hq'⟩ := exists_prime_localRing_eq_of_carrier_eq (K := V.K) (d.toPair2.chart2 j) _
    (hAlg8 k V d.θ d.hThetaNe3 d.hThetaGenerates j) q
  obtain ⟨x, hx, hreg⟩ := hCover3 k V ⟨j / 2, by have := j.isLt; omega⟩ q'
  exact ⟨x, hx, fun y => (hq' y).trans (hreg y)⟩

end ArithmeticCore.V.SchemeSetting2
