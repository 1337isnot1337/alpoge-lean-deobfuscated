/- Reading edition
P.M05516 · Why is a Kummer-generated extension abelian of exponent dividing n?

In project-zeros, let K and L be number fields with [Algebra K L] and [IsGalois K L], let n : ℕ
with 0 < n (hn), let ζ : K satisfy IsPrimitiveRoot ζ n (hζ), and let G : Set Kˣ satisfy
IsKummerGenerated K n L G (h; P.M63431, lines 35–37). The sole theorem
kummer_abelian_exponent_dvd (w338026, source lines 16–57) proves that Gal(L/K) is abelian
(a · b = b · a for all a, b) and has exponent dividing n (σ^n = 1 for all σ). The hypothesis
0 < n is needed for NeZero n and to ensure that α^n = algebraMap K L u forces α ≠ 0 (since
0^0 = 1 would otherwise allow α = 0 when u = 1). Note that G is an arbitrary set (not necessarily
finite or a subgroup), and the second clause h.2 of IsKummerGenerated is what reduces equality in
Gal(L/K) to equality on n-th roots of elements of G.

1. Push ζ into L (source lines 19–21). Record NeZero n from 0 < n, and set ζ_L := algebraMap K L ζ;
   by injectivity of algebraMap K L, ζ_L is a primitive n-th root of unity in L
   (hMappedPrimitiveRoot).
2. Galois action on Kummer roots (source lines 22–35). Given σ ∈ Gal(L/K) and α ∈ L with
   α^n = algebraMap K L u for some u ∈ G, deduce α ≠ 0 from 0 < n and u.ne_zero (lines 25–28).
   Then (σ α / α)^n = σ(α^n) / α^n = 1 because σ fixes algebraMap K L u, so eq_pow_of_pow_eq_one
   gives i : ℕ with σ α = ζ_L^i · α (lines 29–33). Also record that every σ ∈ Gal(L/K) fixes every
   power ζ_L^i (hGalFixesZetaPow, lines 34–35).
3. Commutativity (source lines 37–46). For a, b ∈ Gal(L/K), apply h.2 to (a · b)⁻¹ · (b · a). If
   a α = ζ_L^i · α and b α = ζ_L^j · α, then both (a · b) α and (b · a) α equal ζ_L^i · ζ_L^j · α
   because a and b fix powers of ζ_L. Hence (a · b)⁻¹ · (b · a) fixes every such α, so it equals 1
   and a · b = b · a.
4. Exponent dividing n (source lines 47–57). For σ ∈ Gal(L/K), apply h.2 to σ^n. Given α with
   σ α = ζ_L^i · α, induction on k gives (σ^k) α = ζ_L^(i · k) · α (lines 50–56). At k = n,
   ζ_L^(i · n) = (ζ_L^n)^i = 1^i = 1, so (σ^n) α = α and σ^n = 1.

Sanity check: take K = ℚ(i), n = 4, ζ = i, G = {2}, and L = ℚ(i, 2^(1/4)) (of degree 4 over K,
since X⁴ − 2 is Eisenstein at 2 and i ∉ ℝ). Any σ ∈ Gal(L/K) sends α = 2^(1/4) to i^r α for some
r, giving σ^k(α) = i^(r k) α and σ^4(α) = α; with a(α) = i α and b(α) = −α, both a(b(α)) and
b(a(α)) equal −i α. At the boundary n = 1 (ζ = 1), any α with α^1 = algebraMap K L u already lies
in the image of K, so h.2 forces Gal(L/K) = {1}.

Used by P.M64380 and P.M16968.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem kummer_abelian_exponent_dvd {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    [IsGalois K L] {G : Set Kˣ} (h : IsKummerGenerated K n L G) :
    (∀ a b : Gal(L/K), a * b = b * a) ∧ ∀ σ : Gal(L/K), σ ^ n = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hMappedPrimitiveRoot : IsPrimitiveRoot (algebraMap K L ζ) n :=
    hζ.map_of_injective (algebraMap K L).injective
  have key : ∀ (σ : Gal(L/K)) (α : L), (∃ u ∈ G, α ^ n = algebraMap K L u) →
      ∃ i : ℕ, σ α = algebraMap K L ζ ^ i * α := by
    intro σ α ⟨u, _, hu⟩
    have hα : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne'] at hu
      exact u.ne_zero ((map_eq_zero_iff _ (algebraMap K L).injective).mp hu.symm)
    have h1 : (σ α / α) ^ n = 1 := by
      rw [div_pow, ← map_pow, hu, AlgEquiv.commutes, div_self]
      rw [← hu]; exact pow_ne_zero _ hα
    obtain ⟨i, _, hi⟩ := hMappedPrimitiveRoot.eq_pow_of_pow_eq_one h1
    exact ⟨i, by rw [hi, div_mul_cancel₀ _ hα]⟩
  have hGalFixesZetaPow : ∀ (σ : Gal(L/K)) (i : ℕ), σ (algebraMap K L ζ ^ i) = algebraMap K L ζ ^ i := by
    intro σ i; rw [map_pow, AlgEquiv.commutes]
  refine ⟨fun a b => ?_, fun σ => ?_⟩
  · have hfix : (a * b)⁻¹ * (b * a) = 1 := by
      apply h.2
      intro α hα
      obtain ⟨i, hi⟩ := key a α hα
      obtain ⟨j, hj⟩ := key b α hα
      have hab : (a * b) α = (b * a) α := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hj, hi, map_mul, map_mul, hGalFixesZetaPow, hGalFixesZetaPow, hi, hj]
        ring
      rw [AlgEquiv.mul_apply, ← hab, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    exact (inv_mul_eq_one.mp hfix)
  · apply h.2
    intro α hα
    obtain ⟨i, hi⟩ := key σ α hα
    have hk : ∀ k : ℕ, (σ ^ k) α = algebraMap K L ζ ^ (i * k) * α := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, AlgEquiv.mul_apply, hi, map_mul, hGalFixesZetaPow, ih, Nat.mul_succ, pow_add]
        ring
    rw [hk, mul_comm i n, pow_mul, hMappedPrimitiveRoot.pow_eq_one, one_pow, one_mul]

end

end Deduction2.ZetaDivisibility.CoverStatement
