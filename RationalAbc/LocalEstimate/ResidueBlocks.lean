import RationalAbc.LocalEstimate.PullbackProbe
import RationalAbc.LocalEstimate.JetRepresentatives
import RationalAbc.LocalEstimate.StepComparison

/-!
# Reading the finite tests on blocks of jet coefficients

The test at length m cuts a subspace by m coordinate conditions and
takes its length. If the pulled-back jet subspace is the product of
the old jet subspaces read in each residue class, the intersection
is again a product. The coordinate conditions are now sampled at
indices q j + r. Length is additive on this product.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel ValuedSpace

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Pullback

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {q m : ℕ}

-- Project 11 · P.M98531 · lines 40–41, for a fixed point
def tests (B : ∀ m : ℕ, M.Sub (Fin m)) : Tests M := fun m X =>
  subspaceLength (M := M) (B m ⊓ JetSteps.productSpace (M := M) fun j : Fin m => X j)

def columns (q m : ℕ) : Fin m × Fin q ≃ Fin (q * m) :=
  finProdFinEquiv.trans (finCongr (mul_comm _ _))

theorem columns_val (j : Fin m) (r : Fin q) :
    (columns q m (j, r)).val = q * j.val + r.val := by
  simp [columns, add_comm]

def interleave (B : Fin q → M.Sub (Fin m)) : M.Sub (Fin (q * m)) :=
  (Sub.stack B).comap2 (selectionMatrix K (columns q m))

theorem mem_interleave {B : Fin q → M.Sub (Fin m)} {x : Fin (q * m) → M.W} :
    x ∈ (interleave B).1 ↔ ∀ r, (fun j => x (columns q m (j, r))) ∈ (B r).1 :=
  Sub.mem_comap_reindex.trans Sub.mem_pi

theorem length_interleave (B : Fin q → M.Sub (Fin m)) :
    subspaceLength (M := M) (interleave B) = ∑ r, subspaceLength (M := M) (B r) := by
  rw [interleave, length_comap_selection_equiv, length_stack]

-- Project 11 · P.M05482 · lines 129–143
theorem tests_split {A B : ∀ m : ℕ, M.Sub (Fin m)}
    (block : ∀ m, A (q * m) = interleave (fun _ : Fin q => B m))
    (m : ℕ) (X : ℕ → M.Sub Unit) :
    tests A (q * m) X = ∑ r : Fin q, tests B m (fun j => X (q * j + r)) := by
  unfold tests
  rw [← length_interleave, block]
  congr 1
  refine Sub.ext2 fun x => ?_
  simp only [Sub.mem_inf2, mem_interleave, GapFrame.product_test, columns_val, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => ?_, fun h i => ?_⟩
  · simpa only [columns_val] using h (columns q m (j, r))
  · obtain ⟨⟨j, r⟩, rfl⟩ := (columns q m).surjective i
    simpa only [columns_val] using h r j

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Pullback
