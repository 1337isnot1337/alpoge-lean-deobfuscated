/- Reading edition
Proves that finite sums of products of regular series and polynomial evaluations at
selected coordinate series are regular at the given point.
-/

module
public import P.Consequences.F.FormalCoordinateFractionFields

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

theorem isRegularAt_sum_mul {ι T F α : Type} [Field F] [Fintype α] {x : ι → F}
    {w : ι → MvPowerSeries T F} {c g : α → MvPowerSeries T F}
    (hc : ∀ a, IsRegularFraction x w (c a)) (hg : ∀ a, IsRegularFraction x w (g a)) :
    IsRegularFraction x w (∑ a, c a * g a) :=
  mem_regular_subalgebra_iff.1 <| Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.mul_mem _ (mem_regular_subalgebra_iff.2 (hc a)) (mem_regular_subalgebra_iff.2 (hg a))

theorem regular_fraction_aeval {ι T F k σ : Type} [Field F] [Field k] [Algebra k F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (v : σ → ι) (p : MvPolynomial σ k) :
    IsRegularFraction x w (aeval (fun s => w (v s)) p) := by
  have h : aeval (fun s => w (v s)) p =
      aeval w (MvPolynomial.map (algebraMap k F) (rename v p)) := by
    rw [aeval_map_algebraMap, aeval_rename]
    rfl
  rw [h]
  exact ⟨MvPolynomial.map (algebraMap k F) (rename v p), 1, by simp, by simp⟩

end ArithmeticResults.GeneratedCotangent2
