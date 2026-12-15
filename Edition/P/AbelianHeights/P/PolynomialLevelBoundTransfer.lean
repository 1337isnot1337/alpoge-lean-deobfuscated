/- Reading edition
Transfers a uniform polynomial level bound to shifted bounds involving doubled arguments,
using that coefficient maps do not increase total degree.
-/

module
public import P.AbelianHeights.E.EffectiveNullstellensatzAndHeightPipeline

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem total_degree_map_le2 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

theorem level_bound_doubling_transfer : effectiveNullstellensatzFromElim := by
  intro hBound G hG ι _ _ V s hV K _ f hf
  obtain ⟨hcard, hDegree, hΔ, -⟩ := hV
  obtain ⟨a₀, ha₀⟩ := hBound ι V K f hf
  have hCardLe : Fintype.card V.dependent ≤ s :=
    (Fintype.card_coe V.dependent).trans_le ((Finset.card_le_univ _).trans hcard)
  have hDegLe : (map (Int.castRingHom K) V.Δ).totalDegree ≤ s :=
    (total_degree_map_le2 _ _).trans hΔ
  obtain ⟨a, ha, c, hc, hGSpec⟩ := hG (2 * s) K ι V.dependent
    (fun i => map (Int.castRingHom K) (V.eqn i)) (map (Int.castRingHom K) V.Δ) f
    (by omega) (fun j => (total_degree_map_le2 _ _).trans ((hDegree j).1.trans (by omega)))
    (hDegLe.trans (by omega)) ⟨a₀, ha₀⟩
  set d := f.totalDegree
  set g := G (2 * s)
  have hab : a ≤ (g + 1) * (d + 1) := by nlinarith
  set b := (g + 1) * (d + 1) - a
  refine ⟨fun i => map (Int.castRingHom K) V.Δ ^ b * c i, fun i => ?_, ?_⟩
  · have hb : b ≤ (g + 1) * (d + 1) := Nat.sub_le _ _
    calc (map (Int.castRingHom K) V.Δ ^ b * c i).totalDegree
        ≤ b * s + g * (d + 1) :=
          (totalDegree_mul _ _).trans (add_le_add
            ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hDegLe)) (hGSpec i))
      _ ≤ (g + 1) * (d + 1) * s + g * (d + 1) := by gcongr
      _ = (g + (g + 1) * s) * (d + 1) := by ring
  · have hDimEq : (g + 1) * (d + 1) = b + a := by omega
    rw [hDimEq, pow_add, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end ArithmeticCore.AbelianHeights2
