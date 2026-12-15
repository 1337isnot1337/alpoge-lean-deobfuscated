/- Reading edition
Constructs an imported chain from tower constants whose final stage reproduces the profile
of a chosen rectangle window, under monotone index conditions on the tower coefficients.
-/

module
public import P.AuxiliaryBounds.I.ImportedChainOfRectangles
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_imported_chain_of_constant_steps {g : ExtendedGridPoint} {Lp : ℕ} (t : TowerConstants2 g Lp) (σ : L ≃ₐ[ℚ] L) {n iA tA : ℕ}
    (hK : g.K ≤ 2 * Lp) (hLpLeIA : Lp ≤ iA) (hLe10 : iA ≤ tA) (hUpperLeK : tA ≤ g.K)
    (hUnitOne2 : ∀ i, iA ≤ i → i < tA → t.hConstants2 i = 1) (hZeroTerm : ∀ i, tA ≤ i → t.hConstants2 i = 0)
    (hn : t.n ≤ n) (h1 : 1 ≤ n) :
    ∃ C : ImportedChain g n (t.n + 1) 1 σ (Real.exp ((Lp : ℝ) * g.η)),
      ∀ τ', (C.S (t.n + 1) τ').f = (twoConjugateRectangles σ (g.intervalRect iA tA) (t.towerRect iA) τ').f := by
  classical
  have hft : ∀ i, t.hConstants2 i ≤ t.n := fun i => t.anti (Nat.zero_le i)
  have hex : ∀ r : ℕ, ∃ i, t.hConstants2 i ≤ r := fun r => ⟨g.K, by rw [t.zero g.K le_rfl]; exact Nat.zero_le r⟩
  choose h hspec hBelowFind using fun r => (⟨Nat.find (hex r), Nat.find_spec (hex r),
    fun j hj => Nat.find_min (hex r) hj⟩ : ∃ m, t.hConstants2 m ≤ r ∧ ∀ j < m, ¬ t.hConstants2 j ≤ r)
  have hlt : ∀ r i, r < t.hConstants2 i ↔ i < h r := by
    intro r i
    constructor
    · intro hi
      by_contra hc
      have h2 := t.anti (not_lt.mp hc)
      have h3 := hspec r
      omega
    · intro hi
      have := hBelowFind r i hi
      omega
  have hPiecewiseLeLp : ∀ r, (if r < t.n then min (h r) iA - (h r - Lp) else tA - iA) ≤ Lp := by
    intro r
    split_ifs <;> first | omega | simp_all
  refine ⟨⟨fun r τ' => ⟨fun _ => 1,
      fun i => (if τ' = 1 then (if t.n < r then (if iA ≤ i ∧ i < tA then 1 else 0) else 0) else 0) +
        (if τ' = σ then (if i < iA then min (t.hConstants2 i) r - min (t.hConstants2 (i + Lp)) r else 0) else 0),
      fun _ => le_rfl, fun _ _ => rfl⟩,
    fun r => if r < t.n then h r - Lp else iA,
    fun r => if r < t.n then min (h r) iA - (h r - Lp) else tA - iA,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r τ' i
    have a1 := hft i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro τ' i
    dsimp only
    split_ifs <;> first | omega | simp_all
  · intro r _
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.eta_pos.le
    exact_mod_cast hPiecewiseLeLp r
  · intro r hr i
    have a1 := hft i
    have a2 := hft (i + Lp)
    have a3 := t.anti (Nat.le_add_right i Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have hCover18 : activeAutomorphism (t.n + 1) 1 σ r = σ := by
        rw [activeAutomorphism, if_neg (by omega)]
      rw [hCover18]
      have e1 := hlt r i
      have e2 := hlt r (i + Lp)
      dsimp only
      by_cases a : i < h r <;> by_cases b : i + Lp < h r <;>
        simp only [a, b, iff_true, iff_false, not_lt] at e1 e2 <;> split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have hCover18 : activeAutomorphism (t.n + 1) 1 σ t.n = 1 := by
        rw [activeAutomorphism, if_pos rfl]
      rw [hCover18]
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro r hr τ' hτ
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · have hCover18 : activeAutomorphism (t.n + 1) 1 σ r = σ := by
        rw [activeAutomorphism, if_neg (by omega)]
      rw [hCover18] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      have hCover18 : activeAutomorphism (t.n + 1) 1 σ t.n = 1 := by
        rw [activeAutomorphism, if_pos rfl]
      rw [hCover18] at hτ
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro τ'
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    simp only [twoConjugateRectangles, ExtendedGridPoint.intervalRect, TowerConstants2.towerRect, TowerConstants2.tensorPowBinomTerm]
    split_ifs <;> first | omega | simp_all

end ZeroEstimates.Field.Quantitative2
