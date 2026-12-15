import RationalAbc.LocalEstimate.ResolutionFiltrations
import RationalAbc.LocalEstimate.TraceInterval
import RationalAbc.LocalEstimate.TraceModel

/-!
# Descending the integer resolution

If a subspace O is stable under every weight projection, these
idempotents act on the quotient. Their images there are the traces
of their old images. Taking traces commutes with arbitrary joins in
this quotient and cannot increase length. These two facts ensure that
the quotient projections still cover the whole space and their
weighted second moments are summable.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open SubmoduleModel ValuedSpace InducedOperators

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {O : M.Sub Unit}

namespace InducedOperators

-- Project 11 · P.M17296 · lines 61–70
theorem trace_top_iSup {J : Sort*} (F : J → M.Sub Unit) :
    traceTo (le_top : O ≤ ⊤) Unit (⨆ i, F i) = ⨆ i, traceTo (le_top : O ≤ ⊤) Unit (F i) := by
  let q := traceTo (le_top : O ≤ ⊤) Unit
  refine le_antisymm ?_ (iSup_le fun i => q.mono (le_iSup F i))
  let T := ⨆ i, q (F i)
  let S := Subquotients.liftFromQuotient T
  have eq : q S = T := Subquotients.trace_lift T
  change q (⨆ i, F i) ≤ T
  rw [← eq]
  simp only [q, trace_le_iff, inf_top_eq]
  refine iSup_le fun i => ?_
  have h : q (F i) ≤ q S := (le_iSup (fun j => q (F j)) i).trans_eq eq.symm
  simpa only [q, trace_le_iff, inf_top_eq] using h

theorem trace_top_length (S : M.Sub Unit) :
    subspaceLength (traceTo (le_top : O ≤ ⊤) Unit S) ≤ subspaceLength S := by
  rw [length_traceTo, Sub.pow_unit, Sub.pow_unit, inf_top_eq]
  exact sub_le_self _ (length_nonneg _)

-- Project 11 · P.M17296 · lines 111–127
theorem quotient_image (f : stabilizerPair O ⊤) (S : M.Sub Unit) :
    (traceTo (le_top : O ≤ ⊤) Unit S).mapEnd (quotientAction le_top f) =
      traceTo (le_top : O ≤ ⊤) Unit (S.mapEnd f.1) :=
  (exists_action_on_quotient (le_top : O ≤ ⊤)).choose_spec.1 f S le_top

theorem quotient_range (f : stabilizerPair O ⊤) :
    operatorImage (quotientAction le_top f) = traceTo (le_top : O ≤ ⊤) Unit (operatorImage f.1) := by
  have im := quotient_image f ⊤
  rw [traceTo_top] at im
  exact im

theorem quotient_zero {f : stabilizerPair O ⊤} (h : operatorImage f.1 ≤ O) :
    quotientAction le_top f = 0 :=
  ((exists_action_on_quotient (le_top : O ≤ ⊤)).choose_spec.2 f).2 h

theorem quotient_stable {f : stabilizerPair O ⊤} {T : M.Sub Unit} (h : Stabilizes f.1 T) :
    Stabilizes (quotientAction le_top f) (traceTo (le_top : O ≤ ⊤) Unit T) :=
  (quotient_image f T).trans_le ((traceTo (le_top : O ≤ ⊤) Unit).mono h)

end InducedOperators

namespace IntegerResolution
variable (P : IntegerResolution M) (h : ∀ i, Stabilizes (P.π i) O)

-- Project 11 · P.M01694 · lines 16–24
def quotient : IntegerResolution (M.subquotient O ⊤ le_top) where
  π i := quotientAction (le_top : O ≤ ⊤) ⟨P.π i, le_top, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (P.idem i))
  orthogonal i j hij := by
    rw [← map_mul, ← map_zero (quotientAction (le_top : O ≤ ⊤))]
    exact congrArg _ (Subtype.ext (P.orthogonal i j hij))
  total := by simp only [quotient_range, ← trace_top_iSup, P.total, traceTo_top]
  sq := P.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (length_nonneg _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [quotient_range]; exact trace_top_length _) (sq_nonneg _)

theorem quotient_projection (i : ℤ) :
    (P.quotient h).π i = quotientAction (le_top : O ≤ ⊤) ⟨P.π i, le_top, h i⟩ := rfl

-- Project 11 · P.M01694 · lines 26–35
theorem quotient_atLeast (i : ℤ) :
    (P.quotient h).atLeast i = traceTo (le_top : O ≤ ⊤) Unit (P.atLeast i) := by
  simp only [atLeast, quotient_projection, quotient_range, trace_top_iSup]

theorem quotient_below (i : ℤ) :
    (P.quotient h).below i = traceTo (le_top : O ≤ ⊤) Unit (P.below i) := by
  simp only [below, quotient_projection, quotient_range, trace_top_iSup]

theorem quotient_diagonal (f : ℤ → K) (hf : Stabilizes (P.diagonal f) O) :
    quotientAction (le_top : O ≤ ⊤) ⟨P.diagonal f, le_top, hf⟩ = (P.quotient h).diagonal f := by
  refine (P.quotient h).ext_columns fun i => ?_
  rw [diagonal_mul, quotient_projection, ← map_mul, ← map_smul]
  exact congrArg _ (Subtype.ext (P.diagonal_mul f i))

-- Project 11 · P.M01694 · lines 37–40
theorem quotient_supported {n : ℕ} (high : P.atLeast n ≤ O) (low : P.below (-n) ≤ O) :
    (P.quotient h).SupportedIn n := by
  rintro i (hi | hi) <;> rw [quotient_projection]
  · exact quotient_zero ((P.image_le_below hi).trans low)
  exact quotient_zero ((P.image_le_atLeast hi).trans high)

end IntegerResolution
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
