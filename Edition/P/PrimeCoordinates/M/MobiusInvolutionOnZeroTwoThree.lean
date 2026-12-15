/- Reading edition
Introduces the Möbius transformation with matrix (4,−12,1,−4), which swaps 0 and 3 and
fixes 2 and 6. Uses this symmetry to show a maximizing pair evaluates 6 to either 6 or 2
for the points {0,2,3}.
-/

module
public import P.PrimeCoordinates.J.JetPairsAndDiagonalScoreRigidity
public import P.PrimeCoordinates.P.ProjectivePairScoreTransformations

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Congruence3

section ImportedGeneralCase
variable {k : Type} [Field k] [DecidableEq k]

theorem projectivePairEval_involution (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < diagonalPairScore (fun _ => a) N f g) (s : OnePoint k) : γ • projectivePairEval f g (γ • s) = projectivePairEval f g s := by
  obtain ⟨hB, hPointPairLeft, hPointPairRight⟩ := pairScore_mobius_points γ (fun _ => a) N id (γ • ·) h
  obtain ⟨hF, hLabelPairLeft, hLabelPairRight⟩ := pairScore_mobius_labels γ (fun _ => a) N id (γ • ·) hB
  have back : pairScore (fun _ => a) N (fun v => γ • id v) (γ • ·) f g = diagonalPairScore (fun _ => a) N f g := by
    unfold diagonalPairScore pairScore
    congr 1
    exact Finset.sum_nbij' (γ • ·) (γ • ·) hN hN hγ hγ fun _ _ => rfl
  have key : ∀ {F G : k[X]}, pairScore (fun _ => a) N id (fun v => γ • γ • v) F G = diagonalPairScore (fun _ => a) N F G :=
    fun {F G} => by
      unfold diagonalPairScore pairScore
      congr 1
      exact Finset.sum_congr rfl fun v hWitness => by simp only [id, hγ v hWitness]
  have pos := hpos
  rw [← back, ← hPointPairLeft, ← hLabelPairLeft, key] at pos
  rw [congrFun (projectivePairEval_eq_of_proportional h hF (proportional_of_positive_scores (fun _ => ha) h hF hpos pos)) s, hLabelPairRight, hPointPairRight]

def sigma2 (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of]
    intro h
    exact h2 (mul_self_eq_zero.1 (by linear_combination -h)))

omit [DecidableEq k] in
private theorem sigma_coe_matrix (h2 : (2 : k) ≠ 0) : (sigma2 h2 : Matrix (Fin 2) (Fin 2) k) = !![4, -12; 1, -4] :=
  rfl

theorem sigma_smul_coe_of_eq (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    sigma2 h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
  simp [OnePoint.smul_some_eq_ite, sigma_coe_matrix, hs']
  rw [div_eq_iff hs']
  linear_combination e

theorem eq_six_or_two_of_sigma_fixed (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : sigma2 h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty => simp [sigma_coe_matrix, OnePoint.smul_infty_eq_ite] at hs
  | coe x =>
    have hx : x + -4 ≠ 0 := fun hx => by simp [sigma_coe_matrix, OnePoint.smul_some_eq_ite, hx] at hs
    simp [sigma_coe_matrix, OnePoint.smul_some_eq_ite, hx] at hs
    have e := (div_eq_iff hx).1 hs
    have : (x - 6) * (x - 2) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by rw [sub_eq_zero.1 h])
    · exact .inr (by rw [sub_eq_zero.1 h])

theorem sigma_zero (h2 : (2 : k) ≠ 0) : sigma2 h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  sigma_smul_coe_of_eq h2 (fun h => h2 (mul_self_eq_zero.1 (by linear_combination -h))) (by ring)

theorem sigma_smul_three (h2 : (2 : k) ≠ 0) : sigma2 h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  sigma_smul_coe_of_eq h2 (fun h => h2 (by linear_combination -2 * h)) (by ring)

theorem sigma_smul_two (h2 : (2 : k) ≠ 0) : sigma2 h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  sigma_smul_coe_of_eq h2 (fun h => h2 (by linear_combination -h)) (by ring)

theorem sigma_smul_six (h2 : (2 : k) ≠ 0) : sigma2 h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  sigma_smul_coe_of_eq h2 (fun h => h2 (by linear_combination h)) (by ring)
end ImportedGeneralCase

variable {p : ℕ} [Fact p.Prime]

theorem mem_zeroTwoThreePoints_iff {v : OnePoint (ZMod p)} :
    v ∈ zeroTwoThreePoints p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  show v ∈ ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩ ↔ _
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩

theorem two_ne_zero_of_seven_le (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
  omega

theorem projectivePairEval_six_eq_six_or_two (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < diagonalPairScore (fun _ => a) (zeroTwoThreePoints p) f g) :
    projectivePairEval f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      projectivePairEval f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := two_ne_zero_of_seven_le hp
  have hN : ∀ v ∈ zeroTwoThreePoints p, sigma2 h2 • v ∈ zeroTwoThreePoints p ∧ sigma2 h2 • sigma2 h2 • v = v := fun v hWitness => by
    rcases mem_zeroTwoThreePoints_iff.1 hWitness with rfl | rfl | rfl <;>
      simp [mem_zeroTwoThreePoints_iff, sigma_zero, sigma_smul_two, sigma_smul_three]
  refine eq_six_or_two_of_sigma_fixed h2 ?_
  have := projectivePairEval_involution (sigma2 h2) (fun v hWitness => (hN v hWitness).1) (fun v hWitness => (hN v hWitness).2) ha h hpos (6 : ZMod p)
  rwa [sigma_smul_six] at this

end AuxiliaryTheory.PrimeCoordinates.Congruence3
