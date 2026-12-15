import RationalAbc.ProjectiveChanges
import RationalAbc.ScoreExtension

/-!
# Three coordinate rules for the total score

A source transformation acts by substitution on degree-D forms.
A target transformation acts on the pair (g,f), in that order since
the represented quotient is g/f. A field embedding acts on every
coefficient. Each rule tracks both the score and the represented map.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M58930.
-/

open Polynomial
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
-- Project 11 · P.M58930 · lines 15–26
def changeVariable (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1), C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem changeVariable_eq (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : changeVariable γ D q = Homogeneous.pullForm γ D q :=
  (Homogeneous.homEval_eq_sum D q _ _).symm
theorem precompose_score (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (changeVariable γ (pairDegree f g) f) (changeVariable γ (pairDegree f g) g) ∧
      totalScore a N b l (changeVariable γ (pairDegree f g) f) (changeVariable γ (pairDegree f g) g) = totalScore a N (fun v => γ • b v) l f g ∧
      ∀ s, projectiveMap (changeVariable γ (pairDegree f g) f) (changeVariable γ (pairDegree f g) g) s = projectiveMap f g (γ • s) := by
  simp only [changeVariable_eq]
  refine ⟨Homogeneous.isCoprime_pullForm γ h, ?_, Homogeneous.projectiveMap_pullForm γ h⟩
  simp only [totalScore, Homogeneous.localScore_pullForm γ _ _ _ h, Homogeneous.pairDegree_pullForm γ h]
-- Project 11 · P.M58930 · lines 27–34
theorem postcompose_score (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      totalScore a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) =
        totalScore a N b l f g ∧
      ∀ s, projectiveMap (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • projectiveMap f g s := by
  refine ⟨Homogeneous.isCoprime_postcompose γ h, ?_, Homogeneous.projectiveMap_postcompose γ h⟩
  simp only [totalScore, Homogeneous.localScore_postcompose γ _ _ _ h, Homogeneous.pairDegree_postcompose γ h]
-- Project 11 · P.M58930 · lines 35–40
omit [DecidableEq k] in
theorem map_score {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    (f g : k[X]) : totalScore a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) = totalScore a N b l f g ∧
      ∀ s, projectiveMap (f.map φ) (g.map φ) (s.map φ) = (projectiveMap f g s).map φ := by
  refine ⟨?_, Homogeneous.projectiveMap_map φ f g⟩
  simp only [totalScore, Homogeneous.localScore_map, Homogeneous.pairDegree_map]
end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
