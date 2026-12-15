/- Reading edition
Bounds the value of h uniformly on bounded affine coordinates when g and gᵉh are regular
and the norm of g has a prescribed lower bound.
-/

module
public import P.Arithmetic.P.PlaceBoundsForPartitionsOfUnity

@[expose] public section
namespace ArithmeticCore.Complete2.LocalWeilBoundReduction
open Variety2 ArithmeticCore.V.SchemeSetting2

private theorem norm_pow5 (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, norm_one2 hL]
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

theorem bound_of_regular_pow_mul (hL : ProductFormulaProperties) (hB : AdjoinBoundedValues) {k : Type} [Field k] [NumberField k]
    {V : Variety2 k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : AffineCoordinates U t) {g h : V.K} {e : ℕ}
    (hg : ∀ y ∈ U.1, IsRegularAt2 y g) (hgh : ∀ y ∈ U.1, IsRegularAt2 y (g ^ e * h)) (N M : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F), P.pt ∈ U.1 →
      IsRegularAt2 P.pt h → (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value2 g) →
        w.norm (P.value2 h) ≤ w.bound N' := by
  have hghAux : g ^ e * h ∈ Algebra.adjoin k (Set.range t) := (ht _).1 hgh
  obtain ⟨N₁, hN₁⟩ := hB k V (Fin s) t (g ^ e * h) hghAux N
  refine ⟨N₁ * M ^ e, fun F _ _ _ P w hP hh htReal2 hMemSpan => ?_⟩
  have hreg : ∀ j, IsRegularAt2 P.pt (t j) := fun j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hle := (hN₁ F P w hreg htReal2).2
  have hgAux2 : IsRegularAt2 P.pt g := hg _ hP
  rw [P.value_mul7 ((localRing2 P.pt).pow_mem hgAux2 e) hh, value_pow P hgAux2] at hle
  have hnorm := (hL F).1 w
  have hbound := (hL F).2.1 w
  rw [(hnorm _ _).1, norm_pow5 hL] at hle
  rw [(hbound N₁ (M ^ e)).2.1, bound_pow hL]
  have hM : 0 ≤ w.bound M := zero_le_one.trans (hbound M 1).1
  have hBase4 : 1 ≤ w.bound M ^ e * w.norm (P.value2 g) ^ e := by
    rw [← mul_pow]
    exact one_le_pow₀ hMemSpan
  calc w.norm (P.value2 h) ≤ w.bound M ^ e * w.norm (P.value2 g) ^ e * w.norm (P.value2 h) :=
        le_mul_of_one_le_left (hnorm _ 0).2.2.1 hBase4
    _ = w.bound M ^ e * (w.norm (P.value2 g) ^ e * w.norm (P.value2 h)) := mul_assoc _ _ _
    _ ≤ w.bound M ^ e * w.bound N₁ := mul_le_mul_of_nonneg_left hle (pow_nonneg hM e)
    _ = w.bound N₁ * w.bound M ^ e := mul_comm _ _

end ArithmeticCore.Complete2.LocalWeilBoundReduction
