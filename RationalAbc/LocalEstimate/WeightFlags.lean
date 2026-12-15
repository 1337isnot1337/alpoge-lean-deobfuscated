import RationalAbc.LocalEstimate.ResolutionChanges

/-!
# A flag swap determines conjugation on diagonal units

Each weight is singled out by two cuts. If an automorphism interchanges
the two flags, its only possible block in column b is in row −b−1.
The shift by one comes from pairing a closed cut with a strict cut.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel ValuedSpace
noncomputable section

namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M40034 · lines 12–22
def WeightFlag (M : ValuedSpace.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toSubmoduleModel.endomorphismAlgebraˣ (WeightFlag M) where
  smul g w i := (w i).mapEnd g.1
  one_smul w := funext fun i => Sub.mapEnd_one (w i)
  mul_smul g g' w := funext fun i => Sub.mapEnd_mul g.1 g'.1 (w i)

theorem WeightFlag.smul_apply (g : M.toSubmoduleModel.endomorphismAlgebraˣ) (w : WeightFlag M) (i : ℤ) : (g • w) i = (w i).mapEnd g.1 := rfl

theorem WeightFlag.fixed {g : M.toSubmoduleModel.endomorphismAlgebraˣ} {w : WeightFlag M} (h : ∀ i, Stabilizes g.1 (w i)) : g • w = w :=
  funext fun i => ValuedSpace.eq_of_le_of_length_ge (h i) (length_mapEnd_unit g _).ge

-- Project 11 · P.M40034 · lines 24–82
namespace IntegerResolution
variable (G : IntegerResolution M)

def highFlag : WeightFlag M := G.atLeast
def lowFlag : WeightFlag M := fun i => G.below (-i)

def weightUnit (c : ℤ → ℤ) (t : Kˣ) : M.toSubmoduleModel.endomorphismAlgebraˣ where
  val := G.diagonal fun i => (t : K) ^ c i
  inv := G.diagonal fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.diagonal_map_mul, ← G.diagonal_one]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.diagonal_map_mul, ← G.diagonal_one]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem weightUnit_val (c : ℤ → ℤ) (t : Kˣ) : (G.weightUnit c t).1 = G.diagonal fun i => (t : K) ^ c i := rfl

theorem weightUnit_mul (c : ℤ → ℤ) (s t : Kˣ) : G.weightUnit c (s * t) = G.weightUnit c s * G.weightUnit c t := by
  refine Units.ext ?_
  rw [Units.val_mul, weightUnit_val, weightUnit_val, weightUnit_val, ← G.diagonal_map_mul]
  congr 1
  funext i
  simp [mul_zpow]

theorem weightUnit_add (c d : ℤ → ℤ) (t : Kˣ) : G.weightUnit (c + d) t = G.weightUnit c t * G.weightUnit d t := by
  refine Units.ext ?_
  rw [Units.val_mul, weightUnit_val, weightUnit_val, weightUnit_val, ← G.diagonal_map_mul]
  congr 1
  funext i
  simp [zpow_add₀]

theorem diagonal_stabilizes_below (φ : ℤ → K) (j : ℤ) :
    Stabilizes (G.diagonal φ) (G.below j) :=
  (G.mapEnd_below _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.diagonal_mul]
    exact (Sub.mapEnd_smul_le _ _ _).trans (G.image_le_below hl))

theorem fixes_highFlag (c : ℤ → ℤ) (t : Kˣ) : G.weightUnit c t • G.highFlag = G.highFlag := WeightFlag.fixed fun _ => G.diagonal_stabilizes_atLeast _ _

theorem fixes_lowFlag (c : ℤ → ℤ) (t : Kˣ) : G.weightUnit c t • G.lowFlag = G.lowFlag := WeightFlag.fixed fun _ => G.diagonal_stabilizes_below _ _

variable {G} {n : M.toSubmoduleModel.endomorphismAlgebraˣ}

theorem swaps_projection (h₀ : n • G.highFlag = G.lowFlag) (h₁ : n • G.lowFlag = G.highFlag) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  have off (a j : ℤ) (ne : a ≠ -j - 1) : G.π a * n.1 * G.π j = 0 := by
    rw [mul_assoc]
    rcases lt_or_gt_of_ne ne with h | h
    · refine G.proj_mul_eq_zero_of_image_le_atLeast ?_ h
      rw [operatorImage_mul]
      exact (Sub.mapEnd_mono _ (G.image_le_below (show j < -(-j - 1) by omega))).trans
        (congrFun h₁ (-j - 1)).le
    · refine G.proj_mul_eq_zero_of_image_le_below (c := -j) ?_ (by omega)
      rw [operatorImage_mul]
      exact (Sub.mapEnd_mono _ (G.image_le_atLeast (le_refl j))).trans (congrFun h₀ j).le
  have col : G.π (-b - 1) * n.1 * G.π b = n.1 * G.π b := by
    refine G.ext_rows fun i => ?_
    rw [← mul_assoc, ← mul_assoc, G.proj_mul, ← mul_assoc]
    split_ifs with h
    · rfl
    rw [zero_mul, zero_mul, off i b h]
  refine G.ext_columns fun i => ?_
  rw [mul_assoc, G.proj_mul]
  split_ifs with h
  · subst i
    exact col.symm
  rw [mul_zero, off _ _ (by omega)]

theorem swaps_weightUnit (h₀ : n • G.highFlag = G.lowFlag) (h₁ : n • G.lowFlag = G.highFlag) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.weightUnit c t = G.weightUnit (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.ext_columns fun b => ?_)
  simp only [Units.val_mul, weightUnit_val, mul_assoc, G.diagonal_mul, mul_smul_comm, swaps_projection h₀ h₁]
  rw [← mul_assoc, G.diagonal_mul, smul_mul_assoc]
  simp
end IntegerResolution
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
