import RationalAbc.LocalEstimate.Amplification
import RationalAbc.LocalEstimate.RescaleValuedSpace
import RationalAbc.LocalEstimate.HalfFrame
import RationalAbc.LocalEstimate.JetSteps

/-!
# Doubling a valued space

Repeat the old subspace in two independent coordinates, then divide
length by two. In the doubled space the direction t consists of all
pairs (x, t • x). At infinity use (0, x). Inside two copies of an old
subspace A this just imposes x ∈ A. Projecting to the coordinate with
coefficient one recovers x, so the intersection has half the old length.

This proof uses a column map directly in the flattened coordinates.
P.M69405:73–90 identifies the archive's construction by this same
membership condition. Its more general calculation with independent
subspace systems is not needed for this particular bisection rule.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedSpace SubmoduleModel
open scoped NNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

namespace DoubleModel
variable {K : Type} [Field K] (M : ValuedSpace.{0} K)

-- Project 11 · P.M20230 · lines 112–125
def space : ValuedSpace.{0} K :=
  (M.amplification (Fin 2)).rescale (1 / 2) (by norm_num)

def repeatHom : M.toSubmoduleModel.Hom (space M).toSubmoduleModel :=
  amplificationHom M.toSubmoduleModel (Fin 2)

theorem length {ι : Type} [Fintype ι] (A : (M.toSubmoduleModel.amplification (Fin 2)).Sub ι) :
    subspaceLength (M := space M) A = subspaceLength (M := M) (flattenBlock A) / 2 := by
  refine (length_rescale (M.amplification (Fin 2)) _ _ A).trans ?_
  rw [length_amplification]
  push_cast
  ring

theorem repeat_length {ι : Type} [Fintype ι] (A : M.Sub ι) :
    subspaceLength (M := space M) ((repeatHom M).app ι A) = subspaceLength A := by
  refine (length M (repeatSubspace (Fin 2) A)).trans ?_
  rw [flattenBlock_repeatSubspace, length_stack]
  simp

-- Project 11 · P.M69405 · lines 69–90
def direction (s : OnePoint K) : Fin 2 → K :=
  ![(JetSteps.representative s).2, (JetSteps.representative s).1]

def column (s : OnePoint K) : Matrix (Unit × Fin 2) Unit K := fun j _ => direction s j.2

theorem has_one (s : OnePoint K) : ∃ k, direction s k = 1 := by
  cases s <;> simp [direction, JetSteps.representative, Fin.exists_fin_succ]

theorem action (s : OnePoint K) (x : Unit → M.W) (j : Unit × Fin 2) :
    matrixAction M.W (column s) x j = direction s j.2 • x () := by
  simp [matrixAction_apply, column]

theorem column_length (s : OnePoint K) (A : M.Sub Unit) :
    subspaceLength (M := M) (A.map (column s)) = subspaceLength A := by
  obtain ⟨k, hk⟩ := has_one s
  let r := selectionMatrix K (fun _ : Unit => ((), k))
  have back : (A.map (column s)).map r = A := by
    apply Sub.ext
    intro x
    rw [Sub.mem_map2]
    have inverse (y : Unit → M.W) :
        matrixAction M.W r (matrixAction M.W (column s) y) = y := by
      funext i
      cases i
      simp only [r, matrixAction_selection_apply, Function.comp_apply, action, hk, one_smul]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [inverse]
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, inverse x⟩
  refine le_antisymm (length_map_le _ _) ?_
  exact (congrArg (subspaceLength (M := M)) back).symm.le.trans (length_map_le r _)

def line (s : OnePoint K) : (space M).Sub Unit :=
  (flattenBlock (M := M.toSubmoduleModel) (κ := Fin 2) (ι := Unit)).symm
    ((⊤ : M.Sub Unit).map (column s))

theorem mem_line {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (line M s).1 ↔ ∃ w : M.W, x = fun _ k => direction s k • w := by
  refine (mem_flattenBlock_symm (M := M.toSubmoduleModel)
    (B := (⊤ : M.Sub Unit).map (column s)) (x := x)).trans ?_
  rw [Sub.mem_map2]
  constructor
  · rintro ⟨y, _, e⟩
    exact ⟨y (), funext fun i => funext fun k => (congrFun e (i, k)).symm.trans (action M s y _)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun _ => w, trivial, funext (action M s _)⟩

-- Project 11 · P.M69405 · lines 92–99
theorem disjoint {s t : OnePoint K} (ne : s ≠ t) : line M s ⊓ line M t = ⊥ :=
  bot_unique fun x hx => by
    obtain ⟨w, rfl⟩ := (mem_line M).1 hx.1
    obtain ⟨w', e⟩ := (mem_line M).1 hx.2
    have det : direction s 0 * direction t 1 - direction s 1 * direction t 0 ≠ 0 := by
      cases s <;> cases t <;> simp_all [direction, JetSteps.representative, sub_eq_zero, eq_comm]
    have : (direction s 0 * direction t 1 - direction s 1 * direction t 0) • w = 0 := by
      rw [sub_smul, mul_comm, mul_comm (direction s 1), mul_smul, mul_smul,
        congrFun₂ e () 0, congrFun₂ e () 1, smul_comm, sub_self]
    obtain rfl := (smul_eq_zero_iff_right det).1 this
    exact Sub.mem_bot2.2 (funext fun _ => funext fun _ => smul_zero _)

-- The specific independence identity used at P.M70192 lines 38–40.
theorem cut (A : M.Sub Unit) (s : OnePoint K) :
    (Sub.stack fun _ : Fin 2 => A) ⊓ ((⊤ : M.Sub Unit).map (column s)) = A.map (column s) := by
  apply Sub.ext
  intro x
  constructor
  · rintro ⟨hx, y, _, rfl⟩
    obtain ⟨k, hk⟩ := has_one s
    have hy := Sub.mem_pi.1 hx k
    refine ⟨y, ?_, rfl⟩
    simpa [action, hk] using hy
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.mem_pi.2 fun k => ?_, y, trivial, rfl⟩
    have h : (fun i : Unit => matrixAction M.W (column s) y (i,k)) = direction s k • y := by
      funext i
      cases i
      exact action M s y _
    exact h.symm ▸ A.1.smul_mem (direction s k) hy

theorem half (A : M.Sub Unit) (s : OnePoint K) :
    val (((repeatHom M).app Unit A : (space M).Sub Unit) ⊓ line M s) =
      val ((repeatHom M).app Unit A : (space M).Sub Unit) / 2 := by
  change subspaceLength (M := space M) (_ ⊓ _) =
    subspaceLength (M := space M) ((repeatHom M).app Unit A) / 2
  rw [repeat_length]
  let B := (flattenBlock (M := M.toSubmoduleModel) (κ := Fin 2) (ι := Unit)).symm
    ((⊤ : M.Sub Unit).map (column s))
  refine (length M (repeatSubspace (Fin 2) A ⊓ B)).trans ?_
  unfold B
  rw [OrderIso.map_inf, flattenBlock_repeatSubspace, OrderIso.apply_symm_apply, cut, column_length]

-- Project 11 · P.M69405 · lines 111–112
theorem mass (hM : M.totalValue = 1) : (space M).totalValue = 1 := by
  unfold ValuedSpace.totalValue
  rw [← (repeatHom M).app_top, repeat_length]
  exact hM

def frame {p : ℕ} [Fact p.Prime] (hM : M.totalValue = 1) (e : OnePoint (ZMod p) ↪ OnePoint K) :
    HalfFrame p M where
  N := space M
  mass := mass M hM
  φ := repeatHom M
  length := repeat_length M
  line s := line M (e s)
  disjoint _ _ ne := disjoint M (e.injective.ne ne)
  half A s := half M A (e s)

end DoubleModel
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
